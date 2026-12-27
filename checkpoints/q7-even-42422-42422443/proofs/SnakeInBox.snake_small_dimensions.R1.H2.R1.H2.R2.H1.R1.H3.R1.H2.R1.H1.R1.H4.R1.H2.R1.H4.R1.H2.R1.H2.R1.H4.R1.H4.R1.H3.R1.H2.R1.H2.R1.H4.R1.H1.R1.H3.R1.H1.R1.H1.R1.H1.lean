import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s39809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 115460130095146) (lf 57349)) (node (lf 1237135) (lf 6862945479326081286160) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 9150539929242110165056) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 909835982755938374) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 3195205) (lf 129756465823826) (lf 2885804043)) (node (lf 22542605918217) (lf 100065759117336) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271052884099088) (lf 129749620613128) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132188991568) (lf 1044928579017981960) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731948684) (lf 3252619) (lf 9731948684) (lf 9731948684)) (node (lf 25841409253391) (lf 9298275991627431346204) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278171) (lf 909832139095752740) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577650871) (lf 1062926485121597452) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598996) (lf 11543273516) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524816023577) (lf 117659287601196) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990819) (lf 14764728412) (lf 1990819) (lf 1990819)) (node (lf 974959) (lf 801730898994544676) (lf 974959) (lf 974959)))) (node (node (node (lf 1335431) (lf 3227941) (lf 120958225186866) (lf 1335431)) (node (lf 10805780625) (lf 105562780467216) (lf 10805780625) (lf 10805780625)) (node (lf 118211393151111) (lf 138552290541646) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 990907379560972370) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3178833) (lf 134148203708472) (lf 9887580933094851559428)) (node (lf 15570641060) (lf 9150539907251877609496) (lf 15570641060) (lf 15570641060)) (node (lf 8043744303020015894674) (lf 909804096918732812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 1098976173398310920) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (node (lf 11289920815357025861650) (lf 7084387486198430908456) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956382669815962) (lf 14966636582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018089) (lf 9932603412) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550627467) (lf 864793393975787578) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 117659421818926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 1004423675128807474) (lf 16443613413) (lf 16443613413)) (node (lf 1958079) (lf 1044925280483311652) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 13556596796) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 6862891440528599253016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 138555109113976) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091565) (lf 738667307118723080) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537246853) (lf 3539291) (lf 120952453627964) (lf 10537246853)) (node (lf 129205167055019) (lf 9297915703657241051164) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832804051) (lf 122605479067668) (lf 14832804051) (lf 14832804051)) (node (lf 13724936103172250681428) (lf 1044956066809085960) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537312403) (lf 10939990040) (lf 10537312403) (lf 10537312403)) (node (lf 11946721428) (lf 8855392010868080934952) (lf 11946721428) (lf 11946721428)) (node (lf 14832803997) (lf 122606955561002) (lf 14832803997) (lf 14832803997)) (node (lf 9298289549712696230074) (lf 1098959680723976212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230805) (lf 13826023502) (lf 121506572230805) (lf 121506572230805)) (node (lf 11658900736126696767516) (lf 113261912113206) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040911015) (lf 134155384815672) (lf 16040911015) (lf 16040911015)) (node (lf 1157563659344281792) (lf 97867675353126) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 120959567364166) (lf 11208417415)) (node (lf 96218610196615) (lf 6715389545532692463640) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028331806791) (lf 778248) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194319) (lf 801730896981164040) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3309929) (lf 1098999263142838340) (lf 13892706443)) (node (lf 59926403915789) (lf 7822284264148849655836) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134471) (lf 860280998322323492) (lf 14430134471) (lf 14430134471)) (node (lf 16443547861) (lf 765688906225369100) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838921751) (lf 864783498371137576) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 7084387488397454164012) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 1826876) (lf 942183) (lf 942183)) (node (lf 139105067180253) (lf 93469494558756) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221199) (lf 16644333688) (lf 221199) (lf 221199)) (node (lf 11806492703664705568800) (lf 9298023806540972556346) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016103) (lf 111057050353732) (lf 16712016103) (lf 16712016103)) (node (lf 3178765) (lf 909818389160493094) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 134151828045866) (lf 90119)) (node (lf 1826959) (lf 9297915697060171284496) (lf 1826959) (lf 1826959)) (node (lf 56630687948871) (lf 131954281152576) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 1062958370959122502) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3342661) (lf 134155183489116) (lf 11476770955)) (node (lf 57727112241161) (lf 7084387477402337886232) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222141603906) (lf 860277698176778252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 557064) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 3506553) (lf 1204243) (lf 1204243)) (node (lf 11142328850567594819598) (lf 94569274638376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 945860936114782244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 76971183210508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87971199107220) (lf 1116999921515298860) (lf 87971199107220) (lf 87971199107220)) (node (lf 11511308769138242289688) (lf 136350985551916) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7852597349) (lf 15571083368) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 90165322645540) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3162407) (lf 491576) (lf 1597579)) (node (lf 1335331) (lf 8855364976076177129488) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 136353669906516) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 1062964973599031378) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95117487743115) (lf 3227987) (lf 129749620391992) (lf 95117487743115)) (node (lf 58827026571307) (lf 131951596797976) (lf 58827026571307) (lf 58827026571307)) (node (lf 1744981) (lf 1062954524816015372) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 4563894280) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 9297996775047603634216) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 122606687125542) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 115458653700116) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 13087752250) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 138550143057966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 14965768248) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 990882084149657636) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074117765) (lf 3522863) (lf 15570108476) (lf 11074117765)) (node (lf 11342749829) (lf 9150287705672744402968) (lf 11342749829) (lf 11342749829)) (node (lf 14832722061) (lf 115461539487826) (lf 14832722061) (lf 14832722061)) (node (lf 15906676909) (lf 76969840574472) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 3318163) (lf 1062970465587003452) (lf 1171471)) (node (lf 8633859947400709554314) (lf 9150359765465805717532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330785941) (lf 122605479165972) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028083) (lf 81373255860236) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537345173) (lf 756694358065217564) (lf 10537345173) (lf 10537345173)) (node (lf 134152365310100) (lf 119858042454056) (lf 134152365310100) (lf 134152365310100)) (node (lf 1826911) (lf 990885382885965866) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 9002902902068126203924) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 14228414548) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 9298113876334496874550) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 122608834625596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 108862791794726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271623) (lf 3522875) (lf 13556645962) (lf 13745036271623)) (node (lf 127004935774343) (lf 94568200896536) (lf 127004935774343) (lf 127004935774343)) (node (lf 100949364644899552838074382) (lf 14965735432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 945846087204503560) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 3309933) (lf 9002956972751445442630) (lf 7600842263877932630150)) (node (lf 11068532865973856010252) (lf 9298023790048298139676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430036119) (lf 11006631972) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 9395798028) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429659287) (lf 11275624488) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974220161190) (lf 9297996777246626889772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925349) (lf 13288333382) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 11006312484) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 516111) (lf 1117024659922944112) (lf 516111) (lf 516111)) (node (lf 140750441922720) (lf 116560715481146) (lf 140750441922720) (lf 140750441922720)) (node (lf 16712016101) (lf 115455096930372) (lf 16712016101) (lf 16712016101)) (node (lf 3375377) (lf 1062940778772791334) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 909820588183748650) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 95667175669776) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 9298239982621621616704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 1004418179181199434) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3293511) (lf 97860561862706) (lf 11476885643)) (node (lf 57728185999369) (lf 9150422813661565763608) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 12818939916) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663525096) (lf 14093533192) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (node (lf 855780147877691534) (lf 9150368779262130241576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 990882084351082532) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 738671706507608084) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959644171) (lf 13087653934) (lf 3959644171) (lf 3959644171)) (node (lf 67623924949035) (lf 100067235512366) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 16376127604) (lf 7315693637) (lf 7315693637)) (node (lf 2056439) (lf 90164517371940) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3162411) (lf 655416) (lf 1089541)) (node (lf 417827) (lf 119856431841296) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 131955757547606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507057873069) (lf 1098993770618060882) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988683) (lf 3408215) (lf 129749620490296) (lf 11610988683)) (node (lf 90068884532266470469812234) (lf 9298275989428408090648) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158341) (lf 1004392886789505044) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 115454224400392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509573) (lf 837759150552727568) (lf 46731190509573) (lf 46731190509573)) (node (lf 133603213631667) (lf 105564391079976) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492372788973043740) (lf 12819185706) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 134150351650836) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 1135014320964337722) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 9150422830154240180278) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 122609103093816) (lf 7047274535) (lf 7047274535)) (node (lf 8658034753) (lf 8560280132286187012132) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 13556596804) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 6862945483724127797272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14765605004) (lf 122605478772744) (lf 14765605004) (lf 14765605004)) (node (lf 7584211051) (lf 9932275720) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723147) (lf 3228003) (lf 1098989367538040900) (lf 5301723147)) (node (lf 33538124898341) (lf 7822239228152575868956) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416725) (lf 122605479264276) (lf 16443416725) (lf 16443416725)) (node (lf 16443662549) (lf 738667308729532428) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 864780749122306076) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796951) (lf 9150666016837537234984) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827035) (lf 14966734898) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 9003001981259928535060) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084564) (lf 14362632278) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564855) (lf 136351656640566) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 115455096930364) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326211) (lf 127554489745446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9739988966106397196292) (lf 3375425) (lf 134153975529546) (lf 9739988966106397196292)) (node (lf 127005875298439) (lf 6862972505321892069400) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071978770998051014) (lf 14965833736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 1098968476816801800) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 3457393) (lf 1044950569250865232) (lf 44531361898505)) (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040023) (lf 105014366797860) (lf 2040023) (lf 2040023)) (node (lf 7986667575) (lf 120955675049996) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 1134999476013858856) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558569) (lf 9150449846254446313516) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 14966931530) (lf 1925351) (lf 1925351)) (node (lf 1153060609606910172) (lf 111061680865316) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319063) (lf 7084234350616960499728) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 131953878499386) (lf 581699) (lf 581699)) (node (lf 136905372803241) (lf 122610311200836) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522833) (lf 8560280133385698639910) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 11945869362) (lf 1335429)) (node (lf 4362346513) (lf 9150404794865009737744) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 117661569302606) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930667) (lf 1062960569982378058) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3244363) (lf 5369200696) (lf 1155085)) (node (lf 127554691580068) (lf 9150449835259330035736) (lf 127554691580068) (lf 127554691580068)) (node (lf 120410953375891) (lf 105012756250636) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 16375513096) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 100066832859176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 1062939679261450276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130793) (lf 91269397528596) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550643867) (lf 12215148598) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 9150449847353957941294) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 122607492366386) (lf 6778560549) (lf 6778560549)) (node (lf 2023663) (lf 990882084149493796) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 15838576696) (lf 4630585349)) (node (lf 1466531) (lf 138548129792016) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 136354072559706) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 1062972122370768988) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293082253) (lf 3391835) (lf 1098993765584617528) (lf 95118293082253)) (node (lf 102815948431499) (lf 7084306414808068325404) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995510293) (lf 12819005460) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 127550328799240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 1116982327450206224) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12013838485) (lf 113260972589096) (lf 12013838485) (lf 12013838485)) (node (lf 16980353243) (lf 122606955462698) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 990873288056438804) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127537679366701088780) (lf 1116998271643877440) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311917) (lf 105565330604086) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577798375) (lf 122610311200824) (lf 16577798375) (lf 16577798375)) (node (lf 17249050817) (lf 93469628776486) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617368583) (lf 3473719) (lf 15570108484) (lf 2617368583)) (node (lf 30239724199943) (lf 8855193843688383250456) (lf 30239724199943) (lf 30239724199943)) (node (lf 15839494284) (lf 91265840758792) (lf 15839494284) (lf 15839494284)) (node (lf 7449927759) (lf 945837291111350280) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956871) (lf 3178857) (lf 129749620490308) (lf 9731956871)) (node (lf 59927477723179) (lf 102265050841116) (lf 59927477723179) (lf 59927477723179)) (node (lf 47834326425623) (lf 1062930883168428052) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114389) (lf 747674507715854348) (lf 16712114389) (lf 16712114389))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 7084369473998944649260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876645) (lf 1826872) (lf 876645) (lf 876645)) (node (lf 114852675792889672121417788) (lf 747687702660694052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 14631329882) (lf 270363) (lf 270363)) (node (lf 11806208975238779568160) (lf 7822284280641524072506) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860044840) (lf 129757338239036) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227913) (lf 91264028966950) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098951421956) (lf 3506497) (lf 15838576720) (lf 9740061028098951421956)) (node (lf 8486322021408760414342) (lf 6863008534118911098904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 115455096930312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 990883183660941320) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035389081661512728588) (lf 3228021) (lf 1099005860212703312) (lf 10035389081661512728588)) (node (lf 129753983303820) (lf 131951865233436) (lf 129753983303820) (lf 129753983303820)) (node (lf 2039961) (lf 90166329376804) (lf 2039961) (lf 2039961)) (node (lf 16577880279) (lf 76969840934924) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 963864889196724268) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136297) (lf 116559775957036) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990891) (lf 14094426194) (lf 1990891) (lf 1990891)) (node (lf 1056879) (lf 127554355527716) (lf 1056879) (lf 1056879))) (node (node (lf 1269911) (lf 7084252365015470014480) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 9298276008120105762874) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 129749620613188) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 11408998442) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 120957688315946) (lf 90117)) (node (lf 1564823) (lf 7084306408210998558736) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 9298113881832055013440) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 1004418178912763974) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3227973) (lf 134154512400466) (lf 5033517067)) (node (lf 57727112241189) (lf 8855256894083166552088) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 134155384815624) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 11945787400) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87970662170764) (lf 3375481) (lf 87970662170764) (lf 87970662170764)) (node (lf 11142112669538808283150) (lf 6715389554328785485864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 67626072694859) (lf 909817291058266148) (lf 67626072694859) (lf 67626072694859)) (node (lf 9150697582724241866934) (lf 76970377838604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598984) (lf 13087637548) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279021593) (lf 9298122878036193493036) (lf 66524279021593) (lf 66524279021593)) (node (lf 8929278100447367282850) (lf 14967079004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 974943) (lf 8560090981101837107236) (lf 974943) (lf 974943)))) (node (node (node (lf 1597575) (lf 3260709) (lf 127555295051826) (lf 1597575)) (node (lf 12953329817) (lf 9150449830861283524624) (lf 12953329817) (lf 12953329817)) (node (lf 8486466157489704943750) (lf 117661971955796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630956) (lf 990907373118521426) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652990688889487364) (lf 3211601) (lf 5369266232) (lf 9887652990688889487364)) (node (lf 1400875) (lf 9298113859841822457880) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 945832893937762316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 4026990600) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 7822257249148155150376) (lf 12550856883) (lf 12550856883)) (node (lf 1810525) (lf 1004400584578973734) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 9932668948) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111115) (lf 927848738104918074) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078634) (lf 119858445107246) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676901) (lf 1062972119552196658) (lf 15906676901) (lf 15906676901)) (node (lf 1827007) (lf 1098968476817063972) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 655420) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 7084252369413516525592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129206509461643) (lf 9298276037806919712880) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177901) (lf 747674506507681800) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988677) (lf 3244381) (lf 134148203774012) (lf 11610988677)) (node (lf 129205167022219) (lf 7822194192156302082076) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443416787) (lf 81370236289044) (lf 16443416787) (lf 16443416787)) (node (lf 13724918087124272316500) (lf 1098999263142838280) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 117108525670547) (lf 13087473688) (lf 117108525670547) (lf 117108525670547)) (node (lf 16376021156) (lf 9150539916047970631720) (lf 16376021156) (lf 16376021156)) (node (lf 139103053717661) (lf 909820589593149482) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 945837291111743508) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 1080977167783411747) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900734477227884572) (lf 9150512902146787754038) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16577781959) (lf 12818350140) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 11140530214) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 127556637229126) (lf 13355901063)) (node (lf 127005338443943) (lf 6862963498122637312024) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197556295) (lf 1826824) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 90163980304392) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3342697) (lf 1099005860212703300) (lf 11745222791)) (node (lf 59927477723149) (lf 105563585773596) (lf 59927477723149) (lf 59927477723149)) (node (lf 16577650899) (lf 765702102982148132) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513108) (lf 97865930522636) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268893331) (lf 927848736896958504) (lf 10268893331) (lf 10268893331)) (node (lf 135801968418967) (lf 7822257251347178405932) (lf 135801968418967) (lf 135801968418967)) (node (lf 942187) (lf 1564740) (lf 942187) (lf 942187)) (node (lf 141304224719085) (lf 765702100633337892) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778267) (lf 16644595832) (lf 778267) (lf 778267)) (node (lf 12953567392) (lf 113262180548666) (lf 12953567392) (lf 12953567392)) (node (lf 136904835915945) (lf 122609103093828) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244301) (lf 91264834306086) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 801734196187250730) (lf 155655)) (node (lf 8191210140627507527822) (lf 6862963493724590800912) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 136352327729216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 1098987168514752575) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3162439) (lf 129757942218856) (lf 13624254603)) (node (lf 31338833158153) (lf 7822257240352062128152) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438002440724053245970) (lf 738667311078342668) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 13288128520) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 9150359772062875484200) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 945846088077295652) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 9002956940865608237068) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1269787) (lf 11677319203) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 138550008840236) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 15839256684) (lf 7047258181) (lf 7047258181)) (node (lf 2105583) (lf 945846087204667428) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3211559) (lf 557112) (lf 1335443)) (node (lf 303139) (lf 116557896908816) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 138552693194836) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 1062964968028889170) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731940491) (lf 3277139) (lf 134148203774008) (lf 9731940491)) (node (lf 32438747488267) (lf 136349643374616) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995625029) (lf 1062926485121916940) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 5369200648) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496403) (lf 1597475) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308986035) (lf 7822284270745919422504) (lf 16308986035) (lf 16308986035)) (node (lf 68725718556701) (lf 1004418176765280294) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255332443) (lf 120956211920916) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537051025429) (lf 1080966176089964602) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026797) (lf 7084387493895012302902) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449944167) (lf 12818350136) (lf 7449944167) (lf 7449944167)) (node (lf 8658067569) (lf 1098968476817162276) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074183301) (lf 3162419) (lf 15838576700) (lf 11074183301)) (node (lf 15369314469) (lf 9297861658262689251352) (lf 15369314469) (lf 15369314469)) (node (lf 15906463885) (lf 120959097626716) (lf 15906463885) (lf 15906463885)) (node (lf 16980484269) (lf 76970377445384) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973575) (lf 3514795) (lf 990900775847247940) (lf 1140973575)) (node (lf 8633913990596238000266) (lf 95667980976156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704470319253) (lf 1004411578487455764) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114419) (lf 8707529812508821061644) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876933) (lf 774708756574732316) (lf 10268876933) (lf 10268876933)) (node (lf 16375906452) (lf 131952670539816) (lf 16375906452) (lf 16375906452)) (node (lf 778331) (lf 1004423674591936554) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 8117513229723985657876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572181645) (lf 14227767363) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 117659958689846) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 122609103093820) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 11140726822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541129293831) (lf 3277117) (lf 115462277578826) (lf 22541129293831)) (node (lf 100617059360903) (lf 9150359763266782461976) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 14965768200) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 990882084149297160) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 3342701) (lf 9003002008747719229510) (lf 1187857)) (node (lf 95119232770189) (lf 113260167282716) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804116066455) (lf 14966620196) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 13087604776) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 7822284272944942678060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990885) (lf 14966898758) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 11006345252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778255) (lf 1135043456478969976) (lf 778255) (lf 778255)) (node (lf 140750441922720) (lf 9298113878533520130106) (lf 140750441922720) (lf 140750441922720)) (node (lf 136904835899561) (lf 122609640030276) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440913) (lf 1062940778772856870) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 990885382684377130) (lf 1106053)) (node (lf 4362346525) (lf 6863008529720864587792) (lf 4362346525) (lf 4362346525)) (node (lf 14430101703) (lf 9298276011418640646208) (lf 14430101703) (lf 14430101703)) (node (lf 15772246187) (lf 990902975072010314) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3342663) (lf 97861098733618) (lf 13624369291)) (node (lf 10920940896786378440740) (lf 9297996766251510611992) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 133605361361107) (lf 9396019212) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 14764703752) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 3391869) (lf 5570453523) (lf 5570453523)) (node (lf 1071961176664260774) (lf 6863008542915004121128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733373595) (lf 1004423674189283364) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710125199416) (lf 738671706776043540) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 9150404811357684154414) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693605) (lf 16375513183) (lf 7315693605) (lf 7315693605)) (node (lf 2056431) (lf 891802890870947876) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3244331) (lf 14093533240) (lf 872488965)) (node (lf 1351843) (lf 9150566924451595370512) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 136353804124246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 1099000918718709842) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321394720901) (lf 3424599) (lf 134148203872312) (lf 86321394720901)) (node (lf 102816082665643) (lf 6346436651858344083484) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734814781461) (lf 1004393986301149204) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 120952453627912) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 864780748316999696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 133602945163411) (lf 8855301938875533361192) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832853205) (lf 11409285162) (lf 14832853205) (lf 14832853205)) (node (lf 16980599003) (lf 81368424316948) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 981890282822516800) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 9297996782744185028662) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449927751) (lf 14965932088) (lf 7449927751) (lf 7449927751)) (node (lf 8657969217) (lf 9003001990056021557284) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1543577607) (lf 3326259) (lf 655428) (lf 1543577607)) (node (lf 1368103) (lf 7084306412609045069848) (lf 1368103) (lf 1368103)) (node (lf 15839346828) (lf 105014366601224) (lf 15839346828) (lf 15839346828)) (node (lf 7584211047) (lf 81367618715656) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301723143) (lf 3260771) (lf 115454224498756) (lf 5301723143)) (node (lf 24741897609229) (lf 9150404801462079504412) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206549) (lf 945837291984273428) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 738667309266403340) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474325) (lf 981891931620196380) (lf 14295474325) (lf 14295474325)) (node (lf 30239992635415) (lf 9298275998224501112872) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 516152) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 91270471270436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084556) (lf 14362894422) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564847) (lf 138550679928886) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 122609640030268) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 129753513033766) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 3408193) (lf 14093533264) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 7084333434206809341976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 999912930287337614) (lf 108858027065352) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946281) (lf 765703198936973320) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 3482023) (lf 1062964968028782672) (lf 44531361882121)) (node (lf 95119165653132) (lf 9298113862040845713436) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761433) (lf 90166329311268) (lf 1761433) (lf 1761433)) (node (lf 16712130803) (lf 127552744914956) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558553) (lf 9298023798844391161900) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 655423) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703836) (lf 11006509092) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319055) (lf 83572547584016) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 136351925076026) (lf 614467) (lf 614467)) (node (lf 16175145129) (lf 127556167467076) (lf 16175145129) (lf 16175145129)) (node (lf 3178773) (lf 8707854085975643488294) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 11945934898) (lf 1597573)) (node (lf 10805813401) (lf 7084387473004291375120) (lf 10805813401) (lf 10805813401)) (node (lf 14430036103) (lf 119860592590926) (lf 14430036103) (lf 14430036103)) (node (lf 62129722712109) (lf 1099000918181838922) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944059559947) (lf 3293515) (lf 115454224334904) (lf 15944059559947)) (node (lf 127554691580068) (lf 9298023787849274884120) (lf 127554691580068) (lf 127554691580068)) (node (lf 133605092909203) (lf 76972189843468) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332403) (lf 97860293378056) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 8855256902879259574312) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 1062972118612672548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 93468420816916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 13087719478) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 113261375242286) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 122607492431922) (lf 15906709733) (lf 15906709733)) (node (lf 2023647) (lf 1044925280483246116) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 16375513144) (lf 1409392645)) (node (lf 1351717) (lf 6198808653873847435288) (lf 1351717) (lf 1351717)) (node (lf 15772377291) (lf 138553095848026) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 1099000919389798492) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537279629) (lf 3440987) (lf 1098999263142838328) (lf 10537279629)) (node (lf 129205167038635) (lf 7822176177757792567324) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045589) (lf 14966489108) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329300565) (lf 129749620490248) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10182981046451145187332) (lf 1116999919636250640) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16443138213) (lf 9150512894450206359592) (lf 16443138213) (lf 16443138213)) (node (lf 14832853149) (lf 93464864194602) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 1062930883168108564) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 1135012670153392192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 8855301946572114755638) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 127556167467064) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 765703200144965670) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 15838576708) (lf 4765048839)) (node (lf 56628540203047) (lf 9150341748868272947224) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 122606686879752) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1044916484389896200) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 3211625) (lf 134148203872324) (lf 11745239183)) (node (lf 59926403964941) (lf 8855274910680699322396) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248672326) (lf 1062972117538930708) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664461525) (lf 747674507984289804) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3691192343) (lf 1135014318951071772) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 100067101294636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 516156) (lf 942181) (lf 942181)) (node (lf 114852675792886373586534460) (lf 7305658340891777351716) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 1135026965952036954) (lf 270351) (lf 270351)) (node (lf 11806492703664705601592) (lf 105565599039546) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860028456) (lf 134155384815676) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260681) (lf 91264834273318) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1138699) (lf 3522881) (lf 16375513168) (lf 1138699)) (node (lf 8486322024707295297670) (lf 7084369463003828371480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 122609640030216) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 1062940778772611080) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389081661512728584) (lf 3277173) (lf 1099008059235991632) (lf 10035389081661512728584)) (node (lf 1062944631225090188) (lf 136349911810076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136353804877976) (lf 122606552907812) (lf 136353804877976) (lf 136353804877976)) (node (lf 16577880247) (lf 76970377805836) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 981879287706239020) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 8855392013067104190508) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925315) (lf 14093639762) (lf 1925315) (lf 1925315)) (node (lf 1056863) (lf 129753378816036) (lf 1056863) (lf 1056863))) (node (node (lf 1269903) (lf 85771570872336) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 129757338239044) (lf 8255283307) (lf 8255283307)) (node (lf 3326229) (lf 11409063978) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 127554758180906) (lf 155653)) (node (lf 1826967) (lf 92368640737296) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 117660629778496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 990900776048754758) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3260741) (lf 127558113624156) (lf 9597722763)) (node (lf 31338833174537) (lf 9150404799263056248856) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618231379) (lf 666609717040283660) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 458760) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10738606222) (lf 3424633) (lf 10738606222) (lf 10738606222)) (node (lf 11142328850567594852390) (lf 7084324435803647606824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 104575551798932480008470554) (lf 1004413778584485924) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 1044912086343712780) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1080958479508570156) (lf 10268893333) (lf 10268893333)) (node (lf 11511056563710617518104) (lf 119858310889516) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1876069) (lf 15570821224) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 90163980468260) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204363) (lf 3309861) (lf 129754318340146) (lf 1204363)) (node (lf 12953329809) (lf 9298023783451228373008) (lf 12953329809) (lf 12953329809)) (node (lf 1908935) (lf 119860995244116) (lf 1908935) (lf 1908935)) (node (lf 13429734148749317144620) (lf 1004423677276291154) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997285959254020) (lf 3244369) (lf 115454224400440) (lf 9887652997285959254020)) (node (lf 32438747504683) (lf 117657945423896) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206032956583854226) (lf 990868890211549196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 5369167880) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 3473791) (lf 14161436819) (lf 14161436819)) (node (lf 12282388627) (lf 102265856147496) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605909) (lf 122606687027238) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 111060607123476) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 981891933633462330) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998078618) (lf 131953073193006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547813) (lf 1099000916571226162) (lf 16443547813) (lf 16443547813)) (node (lf 9445859000902036996286) (lf 909817290051633188) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 14093533244) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 7822122132363240767512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 14965792824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484325) (lf 9395339272) (lf 16980484325) (lf 16980484325))) (node (node (lf 11611119757) (lf 3277149) (lf 127550328799292) (lf 11611119757)) (node (lf 6862972516324592599178) (lf 7895981168451274506268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916693) (lf 122605479100436) (lf 14295916693) (lf 14295916693)) (node (lf 13724936101522781798484) (lf 1062977062656868360) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408787) (lf 1116982327987077144) (lf 14295408787) (lf 14295408787)) (node (lf 16376021140) (lf 9298113868637915480104) (lf 16376021140) (lf 16376021140)) (node (lf 16980353181) (lf 945860936517435434) (lf 16980353181) (lf 16980353181)) (node (lf 68727732019293) (lf 990873288056537108) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521223348365) (lf 1135020368882270286) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 116560447045686) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 6375899196) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 11140562982) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 129755660517446) (lf 13356032135)) (node (lf 100616656707719) (lf 7084324427007554584600) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465358) (lf 122607492284424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 90164517175304) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3178861) (lf 1098987168514834502) (lf 13892706439)) (node (lf 11068316684945203691532) (lf 8855301932278463594524) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134423) (lf 1004396186398179364) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 9395699724) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 981877088682983464) (lf 10268893319) (lf 10268893319)) (node (lf 135801968320663) (lf 102266124582956) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 778308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719069) (lf 765702101975515172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 188431) (lf 16912769148) (lf 188431) (lf 188431)) (node (lf 17181450430) (lf 7896161328929044070458) (lf 17181450430) (lf 17181450430)) (node (lf 15638257833) (lf 14965932100) (lf 15638257833) (lf 15638257833)) (node (lf 3293453) (lf 990883183661121574) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 93462515351594) (lf 155659)) (node (lf 1318945) (lf 7822194185559232315408) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 138551351017536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 1099000917913403462) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3211591) (lf 134155988795496) (lf 11476787339)) (node (lf 57728185999397) (lf 102264782405656) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020455122562727954) (lf 1004392886252634124) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541484) (lf 13556596744) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 131403384971431) (lf 9297933724652820332584) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 1004418176631062564) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 8707854071681992327180) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959660571) (lf 11678277678) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 9298276000423524368428) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 15838576735) (lf 7047258149) (lf 7047258149)) (node (lf 2105567) (lf 990882084149461028) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3326247) (lf 13288128568) (lf 1597587)) (node (lf 319523) (lf 9298113855443775946768) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 9298276022413756923988) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 1062972121699680338) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95118293049483) (lf 3391829) (lf 115454224498744) (lf 95118293049483)) (node (lf 58827831894059) (lf 138548666662936) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045651) (lf 860277698713649172) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 120952453562376) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496389) (lf 878287698908119056) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308920467) (lf 7896071247040891846696) (lf 16308920467) (lf 16308920467)) (node (lf 1567320846287716436) (lf 1004423674323501094) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8255135803) (lf 127553281785876) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477269) (lf 1116994973108994106) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026781) (lf 102266795671606) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986815079) (lf 14965833784) (lf 7986815079) (lf 7986815079)) (node (lf 8658067521) (lf 8117513238520078680100) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 90169886736517) (lf 3195187) (lf 16375513148) (lf 90169886736517)) (node (lf 11611185285) (lf 6346436649659320827928) (lf 11611185285) (lf 11611185285)) (node (lf 15906611341) (lf 76972189384712) (lf 15906611341) (lf 15906611341)) (node (lf 9298240007368016167084) (lf 76971182751752) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154255887) (lf 3162467) (lf 1098987168514752580) (lf 3154255887)) (node (lf 8633913991695749628042) (lf 6863008536317934354460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482325) (lf 909808494965243924) (lf 16443482325) (lf 16443482325)) (node (lf 139104664576213) (lf 90169349013516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295441557) (lf 819744752848519196) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 136350717116456) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 1099000916034355242) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 9002956945263654748180) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720662262378037388) (lf 14228676692) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581247) (lf 119858981978166) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 14965932092) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 115459861659686) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 3326269) (lf 127556905664586) (lf 13745036271621)) (node (lf 127005875364007) (lf 9297933715856727310360) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 12818350088) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1044925280483049480) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 3285391) (lf 1098989367538090058) (lf 9346855575561)) (node (lf 130303739125925) (lf 116558702215196) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798001593970114710) (lf 1004400584444756004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 9395896332) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 1080956280485314600) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220062870) (lf 105564659515436) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876163) (lf 13557555274) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975724) (lf 11006410788) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86441664369572614215221262) (lf 6198790635077291409424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 117660227125306) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 120959097602116) (lf 15638241449) (lf 15638241449)) (node (lf 3457297) (lf 8560199068592405823526) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 93463857627178) (lf 1138821)) (node (lf 2214797329) (lf 7084369458605781860368) (lf 2214797329) (lf 2214797329)) (node (lf 15503843527) (lf 116562057658446) (lf 15503843527) (lf 15503843527)) (node (lf 9224444023324234301610) (lf 1004423676739420234) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3162443) (lf 97861904138290) (lf 13624500363)) (node (lf 128104447402149) (lf 105563317338136) (lf 128104447402149) (lf 128104447402149)) (node (lf 133604958691475) (lf 14966423564) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986913395) (lf 15570108424) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664260750) (lf 7084369471799921393704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 1044940127917113380) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554793) (lf 7748371182666264117268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 927848737836482614) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 102266258800686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 16376389748) (lf 7852564549) (lf 7852564549)) (node (lf 2056415) (lf 909817289648865316) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3260715) (lf 14764703800) (lf 1409359877)) (node (lf 1368227) (lf 131951059927056) (lf 1368227) (lf 1368227)) (node (lf 14698537163) (lf 138552827412566) (lf 14698537163) (lf 14698537163)) (node (lf 139104127639725) (lf 1044956066809110620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743109) (lf 3490135) (lf 990907372917112888) (lf 95117487743109)) (node (lf 96218878664843) (lf 6715371533333206204444) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135158293) (lf 860280997248581652) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 134148203773960) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981046451145187346) (lf 10939924496) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 133603213598867) (lf 9150449844055423057960) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103053766869) (lf 14966669354) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 81369229623316) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 12886237248) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 7600923349557583544374) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 115461539381304) (lf 6912794663) (lf 6912794663)) (node (lf 17249050873) (lf 8707908128071660404772) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 14093533252) (lf 2617319431)) (node (lf 30239724216359) (lf 7822176175558769311768) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682572) (lf 90166329114632) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584211023) (lf 81368424022024) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3309923) (lf 120952453726276) (lf 5301985295)) (node (lf 59926403964965) (lf 7084387479601361141788) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098999269653364884) (lf 1004418175557320724) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980582645) (lf 738667310071709708) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295408773) (lf 10940022812) (lf 14295408773) (lf 14295408773)) (node (lf 65424633258023) (lf 95669054717996) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827023) (lf 1564728) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 6567788577942053109796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990878240020267148) (lf 1135024766928781398) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 9150666024534118629430) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040680) (lf 120952655151164) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178761) (lf 134151559610406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3440961) (lf 14764703824) (lf 9740061028098481635332)) (node (lf 8486322024707362447522) (lf 95667712540696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998050958) (lf 122608834625544) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695761) (lf 11140382728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44532435656713) (lf 3539313) (lf 1098993765584617552) (lf 44532435656713)) (node (lf 129753983303844) (lf 117658213859356) (lf 129753983303844) (lf 129753983303844)) (node (lf 2040021) (lf 122606552842276) (lf 2040021) (lf 2040021)) (node (lf 16712130791) (lf 129751768203276) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026202252887867526) (lf 837764099630121004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023607) (lf 7822347323339725979692) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 1564752) (lf 1892547) (lf 1892547)) (node (lf 1153060609204256988) (lf 115459727441956) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564833) (lf 9150269686876188377104) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 138550948364346) (lf 680003) (lf 680003)) (node (lf 16712016041) (lf 127550328922180) (lf 16712016041) (lf 16712016041)) (node (lf 3195157) (lf 8707908129171172032550) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 11946033202) (lf 1138823)) (node (lf 10805813393) (lf 9150422809263519252496) (lf 10805813393) (lf 10805813393)) (node (lf 15503777927) (lf 131955220676686) (lf 15503777927) (lf 15503777927)) (node (lf 62129722662957) (lf 122609640030288) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 15944059559941) (lf 3490127) (lf 120952453562424) (lf 15944059559941)) (node (lf 127554691580068) (lf 113259898847256) (lf 127554691580068) (lf 127554691580068)) (node (lf 133605361344659) (lf 122604942295052) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 945853783786012680) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 11289668611578869858322) (lf 9150404808059149271080) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029675162) (lf 1099000915631702052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018101) (lf 97866467393556) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627475) (lf 1116992774085738550) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 116559910174766) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 1004411580500721714) (lf 16443580645) (lf 16443580645)) (node (lf 2023615) (lf 945846087204765732) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 557116) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 6346382606463792283672) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698504331) (lf 136355548954736) (lf 14698504331) (lf 14698504331)) (node (lf 132507057823917) (lf 1062977062656868447) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11611021453) (lf 3473755) (lf 1099005860212703288) (lf 11611021453)) (node (lf 129204227498123) (lf 92369446043676) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327135043605) (lf 1004400583371014164) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 990907372917112840) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321931657363) (lf 774708756306296856) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443138197) (lf 8043735271623384268840) (lf 16443138197) (lf 16443138197)) (node (lf 139103053766813) (lf 122606955495466) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 1098959680723943444) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 981897981551394894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 9150449851752004452406) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257831) (lf 129749620613176) (lf 15638257831) (lf 15638257831)) (node (lf 17249018049) (lf 8560054953404329705510) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 16375513156) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 9297915701458217795608) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 105014769303560) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 1098959680723648520) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3228009) (lf 990907372917112900) (lf 13892722831)) (node (lf 33538124849165) (lf 9150422815860589019164) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248672278) (lf 1099000914557960212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549861) (lf 8560036924712169029644) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 774711505823563816) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 9150404810258172526636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 827459) (lf 1564732) (lf 827459) (lf 827459)) (node (lf 139105067245805) (lf 8117315080136474017828) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778273) (lf 16107462768) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 8855301948771138011194) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145191) (lf 108858027065412) (lf 16175145191) (lf 16175145191)) (node (lf 3293449) (lf 1062940778772758566) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 120960372670546) (lf 2885787659)) (node (lf 1384489) (lf 7600878297068635340824) (lf 1384489) (lf 1384489)) (node (lf 184725470322766) (lf 120952655151112) (lf 184725470322766) (lf 184725470322766)) (node (lf 13577380161132323242064) (lf 11408850952) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 87970662170764) (lf 3309941) (lf 9003002015344788996178) (lf 87970662170764)) (node (lf 129753983254668) (lf 138548935098396) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794139) (lf 891802892548751396) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 76971183112204) (lf 16577781975) (lf 16577781975))) (node (node (lf 84626873552489231146975240) (lf 11543085091) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953443865) (lf 9150539918246993887276) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925283) (lf 14966997074) (lf 1925283) (lf 1925283)) (node (lf 1007735) (lf 134151425392676) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 9297861653864642740240) (lf 1564827) (lf 1564827)) (node (lf 1459221260487139394) (lf 9150512907644345892928) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742795) (lf 134153237332036) (lf 7315742795) (lf 7315742795)) (node (lf 3375385) (lf 111062083518506) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 129753781469226) (lf 286725)) (node (lf 1564815) (lf 9150341744470226436112) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 119859653066816) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1004423676470984774) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3293509) (lf 129757136912476) (lf 10403029131)) (node (lf 57728185999399) (lf 9297978751853001097240) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227757764691) (lf 1004384090159480844) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011731837160) (lf 491528) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10738606220) (lf 3449251) (lf 10738606220) (lf 10738606220)) (node (lf 11142328850567594852366) (lf 7822194198753371848744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 122606553006116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393785) (lf 1062926485121630220) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10805780629) (lf 1116987276527599660) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289750265880) (lf 131952938975276) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7315726437) (lf 15570108511) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 90164517339172) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3326245) (lf 134152364916786) (lf 1335435)) (node (lf 864779649611399312) (lf 113259361976336) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1900742) (lf 131955623329876) (lf 1900742) (lf 1900742)) (node (lf 13429788193594314407980) (lf 1044950569250971730) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 86321394720907) (lf 3162451) (lf 120952453627960) (lf 86321394720907)) (node (lf 25841543503883) (lf 119856968712216) (lf 25841543503883) (lf 25841543503883)) (node (lf 8929206034056095482002) (lf 1044912086343999500) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 129749620293640) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 9150422822457658785832) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 122606687060006) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 9932767252) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 12483584058) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998013082) (lf 136351119769646) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099008067021611172) (lf 6375833656) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 2105473) (lf 945846087204864036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 14764703804) (lf 10000375941)) (node (lf 11611218085) (lf 85772107743256) (lf 11611218085) (lf 11611218085)) (node (lf 15906611403) (lf 122608834625599) (lf 15906611403) (lf 15906611403)) (node (lf 139104127590573) (lf 76969572139016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6346382602072256233604) (lf 3342685) (lf 1098993765584617532) (lf 6346382602072256233604)) (node (lf 8633913991695816810658) (lf 94568469331996) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134705007206611) (lf 105013293121556) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250566740) (lf 1099005860212703240) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86321931657349) (lf 1134996726496591896) (lf 86321931657349) (lf 86321931657349)) (node (lf 134152365310100) (lf 117659019165736) (lf 134152365310100) (lf 134152365310100)) (node (lf 1135028616763703452) (lf 1004418177033715754) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732019261) (lf 1098959680724041748) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506840682645) (lf 14227767331) (lf 121506840682645) (lf 121506840682645)) (node (lf 516155) (lf 9150539923744552026166) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 14965833788) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 11140628518) (lf 3195139) (lf 3195139)))) (node (node (node (lf 891803995751956615) (lf 3506491) (lf 134153707094086) (lf 891803995751956615)) (node (lf 127005875314855) (lf 7822194189957278826520) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 12818251784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 891802890870751240) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3244397) (lf 8117513257211776352326) (lf 13892968591)) (node (lf 11068532865973856059404) (lf 9150449837458353291292) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16577650887) (lf 12819136548) (lf 16577650887) (lf 16577650887)) (node (lf 8121147507) (lf 9395732492) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282175639) (lf 11274616867) (lf 12282175639) (lf 12282175639)) (node (lf 855784546461073558) (lf 9150422824656682041388) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892581) (lf 1826884) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 97867541135396) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778263) (lf 16913031292) (lf 778263) (lf 778263)) (node (lf 140750441922720) (lf 8043735281518988918842) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175145189) (lf 115461539381316) (lf 16175145189) (lf 16175145189)) (node (lf 3326221) (lf 1044926379994873894) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3522845) (lf 1062942977796014122) (lf 286739)) (node (lf 2214830105) (lf 94567664025616) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 9150666030031676768320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 945866978798223434) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3227975) (lf 134156257230956) (lf 13624270987)) (node (lf 57727112224777) (lf 8855274908481676066840) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222074355730) (lf 860280996711710732) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541480) (lf 655368) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971407) (lf 95668786282536) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 990896932388569124) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164280) (lf 90169885884436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107144219) (lf 11677491246) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 7084369475098456277038) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 15839518828) (lf 7852630117) (lf 7852630117)) (node (lf 2105535) (lf 1062939679261130788) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 13556596792) (lf 7158066364012550996100)) (node (lf 352291) (lf 117657408552976) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 119861129461846) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 1098993765584617535) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246859) (lf 3359063) (lf 127550328799288) (lf 10537246859)) (node (lf 90068884478223274941366282) (lf 9150666008041444212760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995624981) (lf 738671709124853780) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 127550328635400) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 774708755769425936) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816619585683) (lf 8043645199630836695080) (lf 102816619585683) (lf 102816619585683)) (node (lf 1567303803656110108) (lf 1099000915765919782) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980599027) (lf 129752305074196) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 1135009371618508858) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 8855274924974350483510) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 122608834625592) (lf 7047274567) (lf 7047274567)) (node (lf 8658034801) (lf 9002956954059747770404) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3227955) (lf 13288128580) (lf 1105927)) (node (lf 15369347237) (lf 6715371531134182948888) (lf 15369347237) (lf 15369347237)) (node (lf 15839494346) (lf 81370235961352) (lf 15839494346) (lf 15839494346)) (node (lf 1957999) (lf 1044912086343319560) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3195235) (lf 111056043720772) (lf 5301739535)) (node (lf 1417261) (lf 7084369465202851627036) (lf 1417261) (lf 1417261)) (node (lf 14832803989) (lf 1004413777510744084) (lf 14832803989) (lf 14832803989)) (node (lf 16980549875) (lf 738667308461096972) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 837759151358033948) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796967) (lf 138549740404776) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 12819251250) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 8707854076080038838292) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117288054694580748428) (lf 981902379597906006) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 131953610063926) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 115461539381308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 120957419880486) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 129755928952906) (lf 22541666230281)) (node (lf 127005338427527) (lf 6715398552731947221016) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405532684431) (lf 6375899144) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 1062939679260966920) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361898509) (lf 3375473) (lf 9002956974950468698186) (lf 44531361898509)) (node (lf 130303739125901) (lf 8855392004271011168284) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761493) (lf 105014366765092) (lf 1761493) (lf 1761493)) (node (lf 7986798679) (lf 115458116829196) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159239) (lf 1116985077504344104) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 8855301941074556616748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 13556768842) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975708) (lf 108862657576996) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319067) (lf 6715299469142098378768) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 119859250413626) (lf 565315) (lf 565315)) (node (lf 16712081641) (lf 120952655151172) (lf 16712081641) (lf 16712081641)) (node (lf 3490065) (lf 8707773021182350671910) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 11945836594) (lf 1204357)) (node (lf 4362346521) (lf 100065222246416) (lf 4362346521) (lf 4362346521)) (node (lf 13893165191) (lf 9298113889528636407886) (lf 13893165191) (lf 13893165191)) (node (lf 1941613) (lf 1044946171204460618) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3195211) (lf 4563894328) (lf 7453250302387237781643)) (node (lf 11342758052) (lf 8855301930079440338968) (lf 11342758052) (lf 11342758052)) (node (lf 133605361377491) (lf 122604942196748) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 15838576648) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176664227982) (lf 7822239234749645635624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 1062954526426628132) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130805) (lf 8117306064141126238228) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 981884785264377910) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 105564793733166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 122607492333618) (lf 7852564517) (lf 7852564517)) (node (lf 2056383) (lf 90165322678308) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 15570108472) (lf 2483101701)) (node (lf 1400995) (lf 136349106503696) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 131956025983066) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 1062970465587028060) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940485) (lf 3359067) (lf 1062964968028782648) (lf 9731940485)) (node (lf 129204361732267) (lf 6862945485923151052828) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045637) (lf 1004396185324437524) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867109) (lf 1098987168514752520) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981044251920580612) (lf 13087408144) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8929061901273685835922) (lf 9298023796645367906344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733455517) (lf 105014769418282) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315739) (lf 945837291111645204) (lf 16846315739) (lf 16846315739))) (node (node (lf 85835946946058649289785356) (lf 13087801408) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738221912093) (lf 7822284278442500816950) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040927463) (lf 122609640030264) (lf 16040927463) (lf 16040927463)) (node (lf 17249050865) (lf 9003056033251550101540) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 14764703812) (lf 4764803079)) (node (lf 56628003282983) (lf 92369177608216) (lf 56628003282983) (lf 56628003282983)) (node (lf 129757137682572) (lf 122606552645640) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584210991) (lf 81369229328392) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3342691) (lf 127550328799300) (lf 9731956875)) (node (lf 33538124898317) (lf 7822257242551085383708) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 990873288258060308) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 91268860657676) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822122132367603810436) (lf 13087506460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 6863008545114027376684) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 778296) (lf 843877) (lf 843877)) (node (lf 114852675792889672658288700) (lf 747687702123823140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990879889489035404) (lf 14631067738) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738222010401) (lf 9298276005921082507318) (lf 35738222010401) (lf 35738222010401)) (node (lf 13282196222757368004648) (lf 122610311200828) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211529) (lf 91263492096038) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098951421958) (lf 3473729) (lf 15570108496) (lf 9740061028098951421958)) (node (lf 8486285992611741450374) (lf 9150368770466037219352) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998018190) (lf 111057050353672) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186193) (lf 91263491948552) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 1098999263142838352) (lf 10035172900632860393480)) (node (lf 1062944631225090188) (lf 119857237147676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745049) (lf 105014366863396) (lf 1745049) (lf 1745049)) (node (lf 16712130743) (lf 134149814779916) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 864785697394393132) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 113261241024556) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892515) (lf 778320) (lf 1892515) (lf 1892515)) (node (lf 1056887) (lf 120957285662756) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 6862891436130552741904) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 9150666052579048063144) (lf 129755190755396) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277077) (lf 11408965674) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 115460666966066) (lf 1204359)) (node (lf 12953329821) (lf 9297996761853464100880) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 136353267253326) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 134155384815696) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740957921293) (lf 3539279) (lf 129749620326456) (lf 24740957921293)) (node (lf 15570641062) (lf 116558433779736) (lf 15570641062) (lf 15570641062)) (node (lf 8929206034056162730178) (lf 891789698409218060) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 990889780730806280) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 11289920813158002606098) (lf 9297978760649094119464) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029609626) (lf 12819152934) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114409) (lf 9932570644) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111123) (lf 1135007172595253302) (lf 14698111123) (lf 14698111123)) (node (lf 138001260044443) (lf 9298113871936450363438) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241445) (lf 1004418177570586674) (lf 15638241445) (lf 15638241445)) (node (lf 1958111) (lf 990882084149559332) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 13288128572) (lf 4630618117)) (node (lf 10773348923201055662114) (lf 6715317487938654404632) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15772246155) (lf 138554572243056) (lf 15772246155) (lf 15772246155)) (node (lf 16980517101) (lf 1099008066416705644) (lf 16980517101) (lf 16980517101))) (node (node (lf 95118293049477) (lf 3490139) (lf 5369266236) (lf 95118293049477)) (node (lf 102816082649227) (lf 9150341751067296202780) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509879316) (lf 81370236256276) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936103172250681444) (lf 1098993765584617480) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876947) (lf 864780748853870616) (lf 10268876947) (lf 10268876947)) (node (lf 16443023509) (lf 116559507521576) (lf 16443023509) (lf 16443023509)) (node (lf 16980353237) (lf 105014769516586) (lf 16980353237) (lf 16980353237)) (node (lf 16846119099) (lf 1062930883168141332) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 13825761358) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900736126696767532) (lf 9298023804341949300790) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16040911047) (lf 129757338239032) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 8707628905994274553894) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355835527) (lf 3326265) (lf 13288210502) (lf 13355835527)) (node (lf 100617059377319) (lf 6420241640352802766872) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028331806795) (lf 1564680) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194343) (lf 11006148616) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3260777) (lf 1098993765584617540) (lf 11745222795)) (node (lf 59927477723173) (lf 9297996768450533867548) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248573974) (lf 1004393987374891044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549845) (lf 93467883945996) (lf 16980549845) (lf 16980549845))) (node (node (lf 3691175955) (lf 837761900606865448) (lf 3691175955) (lf 3691175955)) (node (lf 100617327796375) (lf 9297978762848117375020) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 778300) (lf 876647) (lf 876647)) (node (lf 139105067245789) (lf 8707610890496253411364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221207) (lf 16107724912) (lf 221207) (lf 221207)) (node (lf 11806492703664705601568) (lf 9150449853951027707962) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 132506789404841) (lf 122608834625604) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326217) (lf 91264028999718) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5033271307) (lf 3178821) (lf 127557442535506) (lf 5033271307)) (node (lf 31338833174565) (lf 7822239225953552613400) (lf 31338833174565) (lf 31338833174565)) (node (lf 184723389923344) (lf 127550328922120) (lf 184723389923344) (lf 184723389923344)) (node (lf 13577380161132323209296) (lf 93463052107784) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 87970662170764) (lf 3342709) (lf 87970662170764) (lf 87970662170764)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 1004411579561197604) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 1044912086343680012) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330320810210796666888) (lf 11544059948) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524816023593) (lf 9298113870836938735660) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990851) (lf 14765514844) (lf 1990851) (lf 1990851)) (node (lf 1007711) (lf 801730897383931940) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 6715371526736136437776) (lf 1826971) (lf 1826971)) (node (lf 1459212463387459588) (lf 116561118134336) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742763) (lf 134155384815684) (lf 7315742763) (lf 7315742763)) (node (lf 3408153) (lf 11409162282) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p39809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe82929c06f1d09494606d924f84420412926c1990399492e0378e86a4931b0c2019247910e23f2922c10f1531490e10f83e8a4831fe447e523f80ba48e413b523d80ca171c211523b84721cd43978336a473038c06f802e88070fbc2015237803615b412852358aea008c13b52339e56411c0d78ef0a4630df41b88a3e89470fec251522f87a6036c8a3522d846616f48dc801304f148ae10983ad245306340dd5227896a4372407c87d101d48960c9872d090a141a911c2210311488639a83a294f7197c32e858294a70f440b38366920b241c4824a4f94f648845298375149d48861c0837b162929ee1c1837906fe29ea72dceaf1c9e06bc72d521f8b7a17da863c10710fd2d9e7a890e1096643f254cc3ef008604dc8ed840289471abc2514a5b9532296a564cb6715ce2b741d58ac8a1871edc320876c9e833d0486384b32185487682e8f310966420a251c1250945486e2938c38a4330eb45484505831e1214282520787f2184c2c14b67a40e2dc41d68b66977b01241788250874b0f3c1d24b1d83de07e40c44a9995320df41b98b1c95332cd41bb8bbc950b07dc102818894b72a1452d83711531485e904821b03f2074290ac11b0949484e2a984faa42306841d3520f8aa2154c24f520d8b8a17043d2520b85660e8a18fc231063d482610d8188a40f0ec41db8bdea40b0b8c766520387f6046c2514f178e6a0e9278ad2031e2a12ac78b5203897212cc7d6518d8f6e4632900c3fb094547fe2d780570bae01d48fec8e10fbb23243ee50d1a0ce41c422e907aa19b4334868845d21b544c611a85bd04e90f9e1e6822307cd20fe898883ea3f7033418451f7843a15148fb43a7879e0e9a8fcc3cf0e6a0e9a8fbc19903a547d6309809505950c5e1e98316a3e70f3410f83e2a3e33b7c77382d91de947be2c585d6a3db0c4c8f5c66b0cce160a1ffc3ef07fd47a6117807d0561479e2c58402a3cb3a140798ee4a3c71eac3ab483787e6180441b91dea3c300fc20251df845e020c15844058b221012443c8c9110d1fe646487f8a3bb0fbc0d8915b2316476e44487fb90de1fea761cebd1d8612c475947418ae215cc3a051198b8e44628ecc59b0b7a469a8ebc7970f2609bc18c51d58cae0f2c0668306a3a71ee41f451d18cae187c33e51cf8f5a0f728e6c22507d1472e1f78591080145fe2c7803722fd472603e9174a253163c89451c7a25e20728e2c1070fe5470e8d387b50f4947061fb85550aa6108a425c083055d041e486884a8203041c0f981009fb3037407f4f599fb20a2c1428f589fb33f641408f86a37f0494253435b87920d6a8dec039080201c48ddc7d7110146e62cf8250a36f00e420051b587ee017c0738422866700bc890833306d546ce2cf91b185d646be0248250a35b21c48d5c91f107d46a60fa820701fd201e48a8806a34f1cc43978582a34b08948d1c0db02094686305866e84a308cc1284277846a09da88cc23522310fae1e687bd07d5467e399853d0ee146761fb8225020a017c06e8422a337063c28451998cae19fa23ac55501ce11d28cbc737092614728cac0db0201464e0239135005d464639681930729463e1e7873d231b19743d241d78aa20f3c39f87a483ab07540f781d6a2df15948b78628a31712f40878138a313163412151878b6a016c2085185848201cc8c1c81f0faf243c3eb51818cc61a328bfc22b22fb0b7c122517b91ce20828bcc28f048145de3a58628a2eb00cc07980a2a2e71f1443f51718aca45be472890d1199457e115803d22bd45b62fe8624a2d704640175169818e06fc0e2820aa2cf10048b2c62922c7220c473c90111cd45863a686c48f9b1f3447d86c4a2bf0b84122515d8e0205cc1b54895912a243443f515b8b2a010c25e8404a2b31a1434187a4a2af12d40888138a2ab165c122515390461fde47687f6a2a31c5438d87a4a29f200c4658908a29b1984346514b83e607c418b879906d94526304858300520b2a8a3c663062d45161e4815b0dda0d743888855123e240a8a1c7330a3945062c182cb0e720cac1d246918112031a315c7190e421e92313c62b0ab2189a345c68b0f161a4289fc5fd0c5144f636185610bad44ee798833b1e3944e639e83a2a26f160c33786a10f4944ce0038005226544d608b8115041511d63368474862b0f4c18a47758aaa19b423c47738ee61e1c3ba51338d320c7a44dc167031120b62aa84748fa71f4c416489191922242418c89b106144c648f88ee9117243444a47c58f8a222a897c90d106144b64468896a257001c00185ff055d44a63a68628a24f05a4105485f8fa6217a455c7cd1155236e2eb87c98f92236a428c7cd10a122363e4888c9153226448088a8906f10bc3e7883691372434472482b921e20aa188c3d306211f3e3e7889a905324344145125909e20ce48088328fdb23cc3f6512382da05c4017512182de05ac017511f82ca058c01743e9879a0fa288ec0cd01f5446e346859b0d1d44660328278a22f154421a847483d307a40f08729072e1d64430891f12210f7e1e283dea22b3b7c1709006a2273b347bd82db1ec144460f881f903a5443e0f981fb03a5443625b84ab217109061158240a21708d42b9833104f544263c7878703320e92883d04b0cea4122882c78f0f1a440e02e80610415440617182d91dbd43fe16c82df1ec1) (q (ReplayFast.packedGroup 6 0x449a980c7ad25f94bfe3df868ea5fb0f7c3ac814791f621ca09ec147027a00ba97dc89d11ad4be605d8100a5ef1ccc97ac19b254105460608151039d4bce2148464a5e30c4418b866705954bbe31f92c2a5db1664975c04525d30ff412192e7904e2222972d1ab0fd14b8e1008188a5c349ec0c152dfa2420db296ec73f0a414b6e0978180816b18f42c140a9816a02a401752d98de2058426f52d78c861a2a96ac16706d54a0e32a9282a5a70334968c3df251a03e2966c73925994b3e06c8104a59b067419a83a8a597036c964c2b306294b1e0d2851ea58b201c40952c38be61a2a960c759257f203c48d52bd81ba041295dc1930e5a0e5a95cc1930a114ade0b3836ca56b10542c152b3a2e6103a958c64f0d194abe2de8276a55b4a341ef52ab82ba060a954c19b0a3d4a9e0fd80fea54b063c29492a38e4e1422950c4350a3d4a7e8bd8628a53b02ec7ecc21d1fb14a6e21c8096a4f310d423a51898e52462432b82a511de46ac4309279060d07a6394875903d224448d58306a53310d494bc1a50e7e147a94ac41308e54a4e09781ba8d030a8c18a467b8d021de433d529184264a3e3d983dea51b1fbc43c528b81b60c52174c3df05d220f443b52898c8a1b6c3b55287831e06f2942c0db24e54a0e0678464a50323c433f527fa48e1b1a47ac87b11e949f640387fea4f7200c43c527983c20e5a93bc18f0e4e49d62428506a4e7198c18a52718cda0c52937c65b06111fc607d87f10cfd49b64558884a4d71c9c283525591f6247291fc2891ef148964438818a417166c2fb520583da235a8fdc0f90cfa1fc63f888f4a3db198423b51e78b2a49222b2c8ed0ac947762cd921ea3b3198434349018e4e24028e8c0cf01f5473e7b685951ef947262588f22a37b198c189475b91f61d6a8dbc7570b1e1d628a0c237228145a6023916886670f44199516787de459a8cdc3d323d946361f791bca31708d491f45058a9614128c4c7ab23a1452611b9148a2ef165c8b051558b1e45da8a2c37b2289452e1e79254a23b152c9124a5b8072479a494c731231920de0418836924f0b7c9024925879647ea491c3d32415247e5278a5a922b08d48ec4913878a473a202c3ef0809243e1f791b6921b010c8ee484b8c02212a483c2db239124062a5919a91e707d48a548cb80824552464c22b231122fe021918a863b08c418e423d845608f21f0c3c507c10c1e1e58306856308bc15842af845e0aba219c3f3086521f610c911c88170fc4205441187e210421aec3c906b90976116825c86130f2c184430387960c0a217c3f3085d0d661e48358860b0f2c18242438456090a11fc22b047d09161158244864308c419043dd878a0f721edc3c507b50f661e283d888030fbc20043fd87de0ff2245c3f5091510361f8840c881f0fc4207448987ea1222247c3f5091d14262a5850888cb153c232481590fa205243dc87d10f521a643e8868909321f442447f190fa1fc20f6c8cb03d92036465880c913b232c44e486f919622fa3f7c8cb0fdd200e4658802802321bc008486d90de21b2413c86f104d1f9e43787e68fbf21bc3ef485390de214a3f2c8c90fc923c647988f0908b23cc422483d91e620f2459c907116523ee48a89129173245445c48ad922a22b2431c91510c520ee48a883a91a7247c46947d1923e1f4245bc91f116d22be48f88ae90c3247c4304855923e2152476c8ed11f5231647688c490d723b4435485d91da2172461c9011185229648088a49133240444c47e392021f8a451c90f1145233648688cc8f8724343e148a7921a229a3c2c9250f0924864948784923b24843c248d7924e1e1246ac9230f09234e48e87848acb234c2b248d191a21592467c8cf0ac9233646685649037235c2b2481991aa15920f6c81903d9205e40b81ec902b206c0f64811902a07b23e8c81103d900463e880108f971f2c00847c78f8e00423e1c7c3002145f6115858f22f90e4e1e38392872b0f1c1ca4397878e0e5a283c54b0a0d136e2a684da89bb153426e44df8a9a137a234c54f08d1119e2a78466885b0fcc216443187e610c2215c3f3085512361fa848ca45b0a549165221879e48828a1c5512285481e11b92069e2f0f3c78b51f7817647da90ac3fb2429477e30091dea3af038c8eb51bf8d5e46fa8adc3ef22b5457e2c9915ea3230f1c8c8518787e2461a8cbc551232d451e1e99146a2730f3c89c431387a60c4a18cc3d3063111e62aa8478858b08dc16242c9846e0b22163c237058d14662a88518888b0fe422244738aaa11ca238c55508e111de2aa847686d30f441b4436d87a20db21b7c3d106dd127e1fd849e87530f3c1d443a3879e0e8a1d0c3cf074109e611a827884eb08d413a427b846a09ea165c2370595129e1fd84a689430fec2504273846a09ca276c55309d90d9e1e8836686d70f441b5433784720cda166c2370599108e1fb8422894b0fec25243e5879a0f921f1c3cd07c549a633091168a431544290451d8aa2147228dc5510a35147e2a8851ea47b0fdc91e4bbd8b462ef2907c3fb241d47d611b91f4a4cf087c8e9515d87a24572932cf7d097a3db2931c6630d1d4986082805d04ed200648388009027204c0f6525f827249768ed8402905f241c41748b5919622d242bc90710ad496e02e820aa4b340e43a6903aa4af198c34452558566) (ReplayFast.packedGroup 6 0xf3c1e983cd151229cc1528a64a8930f3c1e99434a3ff05ec8ff544796e20dcc5ae5445879e0f4c981544386ea0dcc920c13724821b0aa20c38d17662ca41b88be0a87f01f4052543d871a17fc8f4543ba86e090aa1cc8c9286f20944438400a86b02241625153826e454c46454338b5e50c602b8410a85f04442cb942d808204dc8a98242a85716bc8f7542989c2480aa13c2450d8650964768822a8471a6436154218d464852a0fc3c70e52234aa0ec85510e1506e3d992d184324b42a0cc04507fa4b9c1205417846e08d41895415893613b2a09c7bf07cd4cae356932aa8231ca43ac540f8d460d1a9c3c02f24724e1aa06c0410479502e18a8317056e098c2c1540983e620b2a03c7890f321a22a02c08f010a114aa01c0bb043a074a111c22307c5500601b828b0b2e4ffe03a93fda306090a9fdc055007201d48dd83fea7f3069439f851ca7ef035c06c802ea51b4a341f053f5831a4fce3948394a20b1e2c8828316a7e31bc40b0835c87d708941f553ef82ba1bac26e434986361acc1a453ed85163de2960c3b525814fae7429037051e3da29f0c22507c54f46890802f064a0daa9d7c3290749464e044823723254d6e294852718554bde1bd815b0dda0d72977cee505c23da295dc17309d94ad6375870ca53b048c08f820aa2d7054c0e65141879e0664105511b81ca19849ad4a3383320e9a50ec19b0876147a0a8c7870e721cf488d8582828715040a88143005d24ee49d92ef253a4f542a2914113c6278450e873503323c5c3b887730d4a1e2c23b882d082a10dc36e8582943b4f4494e93e1146e4ebc977929d27aa4bdc9e88b8927c228dc93392b492774f84977929d27aa4bdc9e88b8903e6038407280e7174e195c49d89e113c628748e992b4943b07ec2a2916a927707cc0fd80c90a8a24e449d8a33257628748b5d16b1e2d4aee15283071082218c95d91d314454f869778c3ca53b4a749f05365859219949b25141a2824f8697792f927ab30f451b847b183d450697793d124ce4a748a0854525ee2e249ea93e7187a4f8495a8a36a7c34f849f3c66d01ce11da9f0d33b221e20f404a8472a7ab185c04c844b015e11d441e933b27a945068a092ef0c8a18cc1fb92670c2e4f4420a93e1058e27842c193e727a94ad66058bf318720eac0c992b4a7cf026420b854507ee16049f353e98b2a100492386bca537038494d53e7a7ca443c9f3802f032e4a6a9f3c14103a94f96060814f03a94f8e7b58ee705a63fe28b5c1f3221e0744060916aa7c31054322863307ee1cd40cc8f17267608e441e93e10b054ea60b093a8a5770eac15292baa7c315140708439105a1b3c9efc78b0edd4506322863307ee4f441e993a70cda039c23a927103320c5c21c826322814f761cb93d907bd4f6e1cb93d990c621ca9ebc08910794dce9b98400a7ab302c61e8b89174e20e45f9483d8c120b2241cc65707560a941738839107a46ac43b830703b64a3a95cc72d25714bde29c92f68ef30a941d582e7107220f48d58877060e1de41ef53d38a8a1dc29e8c64b018a4f3e12382fca79b066478b53cb843247543d991ab279321c41f053ada74a069496383a6a56b2fcc5c48ba70e5a4eb2944c53f0e6610d495092890a32113c0fd84930c664ad423953c781c609ac18b533da67a03e29e2c05504b94ec633693b0a7870c449e0c20106dd4efe3938758a77b4e540dd53bb82d60d9a0a1c1950286073a9dcc4a709a907a615281e8a76f0a8c93853b5a4720c5a9d9c3fb07f2146a9d8c0e7062d4ebe23d93a7183d4eb615291d527260e5a9d5c2a523a94ea6378835aa74f11d48fa9270a74b10f40d1851ea74710d49cf489f902a227a9d0c1610de248129cfc7870f164e7628f939b83f620b29ccc3e90f121e2c9bf5397a57e06f29cac80d10cd4e4e4318840a583063439492c103794e464008810a71f162c200538d808e1a429c5d2bf0ead4e2602380c6a70f0ad418a5385878e21843e8839502b20c6c1b55383831e141a9c0c1fb0a3d4df612f831306221e649be47cf88ce11942d787cf08614dfe12f831726fb08041b6537b856649c60739270a6f3028c9bbc7e711114dd64448400a6e7175c9b8c7c911014dbe12985cb053d4db639e82bb074d4cb61e7932ca6d7104c2384ead9d5a3f941408f98a6d310d4228536783f604129b2c61310594a8639992a0a6c719043465361882e11ca9afc80703794d760d283a4a58f0b241628613258d4d6e20b8476a6b31cc41655357a3ea113a9aac12f03714d4e03780faa6a30f7c0de934f901a21e29a6c0cf01f1142641b8508a6974b9c20153498f6e19048c053478b96109a986c68d01121974164530ba61a0acc1f481ef03e64c2a9a2c26b065e00ba9a1c7bf23994c160c69304a68306540cb802ea60b0ed4982533f844a474a99ec7ed102d4cee0cc91f8a6731e243c88770a66f1f9c47553358c7e1dc2999c2a51ff14cc637c87a4a65f196c232532d8e720e94995c6a90f494ca610f93278f7e0fa2992c65b060d4c8e2eb93218f92207a98fc78b062d1f3e3e78818a63b00fc052531b818a0be298cc73d074d4c5e151861705f14c560c683ad03794c4e1dd87ad07bd4c4606680f8a61f1ee41f3530d85661e1c3c583a703f64b22985d2c926131e4c1d35307831a4c163948396a607182416351278aa6))) (q (ReplayFast.packedGroup 6 0x12a41ff52bb80b616d4207520f8a8a074247cc4a1241e007c2b991c08f971f2c44c92ba917717fca2788f880231a643fd859507de22fc08786c50d86083c0c7869b06420c7c2948507076a056c45d88c110ae21a440a92f700224c1aa7dc8b3102153e626294d2a9ef1f543ec87c511ce103c2ab86288f9b1f3444254f5a9d204daa79c09908a1455616d9154a9e316448b354ef867e1db2a76c5510aaa53ae04a8613088953a63fb888507fd034e00e80c681a3034406987c2a9cf154c2a891bea9cb0dac1b6832729c7099c2c154e1948e2a9c2948aaca9bf165454c4e319c622222992c0d52649537631f8688a9b7306423d8a2ea9b301c405087e30fb14a0694083e0a9af1ecc1ed5281a50221daa6ac1470ead534e2a98551299d5346351920ea99f046c25054cd8ff604e28dfc3fb237d532e32694c98c0e1142a62c73f034a0e9aa61c3bb076a2a22899c59511ee23f408388872266100a97ec7ad0e4e4bf2a5ec59129991a6e34d8729064152ee11a8233053152e69b885d4a9674a742619200a54f07bc95354a185c2232aa21d17128b550e616e8244a81b1ccc28c5351859215c413b534b80fe028a974c19b0a414aee03f85fd085d455e8b081af11fa1fe48ab51e98bfe0b6c8f4529f8e6a1db28e2c5b12789392e2d785d69c631fec09b4e298f221e246fec6dd0ed937de38092ba9be700f401b8e4a9bdb0ae40d083a09bcf142c90a4dcf8f620f74684870c9b874c4c6dac7d110e136ae94f82429a6f084c9a84d178b32011468b4809837a1c444828808891b044c2464ca98b3201141224c998b32323e022934a891b1a742464b8f9aba339c69b8c99008a16645c782cf05a20b7c6479445195134de6738d371ac5351600683209a6f01142cc8d37104a221c69fc599008a100269bc245059e0b44a248d309a2f0b3c9a54d0f8bfe18a2684c87b1215206e19088531035340610b83e099ef1ec4678c70d121621ec1f04b698f620f82040c3bb16d1016630b82f4802308b40408059002133862b48cc78af21b8a65ac4ff091932b60878043026e471418f47d38fa62222636c561063d1576636855d19cd29bea6288e90c5115766568a6f06721574a298d63197235e46ae9161298a23f2656c33b1b2129be19d8d911ac629bc6c54c8985d65122537c55d14de324262ec7230e122b22537d49328a60ce45378cb51a8a34dc02184bd0222322409b817b18b932263fb888522b529be6aa82f107de32e46bc8043097a1a5c0888cb91a3e08b410181f507a20f4c0c48c5f00aa05ec09b944b0fe6510c3e18a61054e29ba629c17b153115762ae85951ac515766369453079e0f446638d910d4a0cdc19d833d0212342465684b30086162c2c885850aba347c11686a5067633c468a8c891a2e52cc6708cf70fe6112c68080830f8601546294cf7827206cca618d0e998f33dc19d8dfc98db514c68f823b1b6a16146f985990b2e164c64c8de71bfa37dc19e86a5296636ac6e18cc71a7e09fc02094a105a2503441287f918da12a42578ded0ed25322636c13702f631b26dacd63297650e46488cb91b0a36d438294531b9e12f48ad888511da532c3614dcf808a514c6e792e89c4317fc3124dcf89661c7c7184db5808a514c68f94b9095212cc25c84bd1c6238842ce86a50dc636d43a1876904fe090c6e78e2910420b7c47386290bf217fca5e8d44a99b100c8b18624a9971a5c6bc53ff80aa0a049ff543b808a50eaa64c71f0dc5528608494a0a98f0ed45d554c5910e456aa61c7690e3e133437154c18bfe18a41da91dea2c312d434b9160a97752ec6b154bf86ea0e0453754bd879e0f4ca3a54bb867a514ca5c8d91096235e2a5cc04525d34ba4633cd1f04fe0a0463354b789621b0aa5ac7090d8550e66b180451a3e0a0ca1c54b3879e0f4c3049474a2ab17fc8aa54b1804a0cdaa57d17b0c4952b633a85d4a95701cc8fe85d4a94b16bc2ea512da25a10baa34c91f1aa9347e68f94a528d2109aa54c6a32401529e1e783d3293552966b194a70b320f4468f83d322620a54a52827d2875529e1e88d1f07a644c414a8ce6a94b011401c8c52a94715e416654a182220f3c1e89453066e1a94718549fa376100aa4ec039080646ec039549b85fa0bcc30482cca86f50dc120549991222062a4bc2910072222444087df0f9201d41bd91eea92b0dec1c08b58a8c70f3c1e883d3058e518c162549385da51126f9cdf30b1a162c67b4df39be6166468a549190ae2042a47c111036604e2a46c34b06860f3c1e8948b82320cdaa44d14f0301521e1b88bc6a90b16843b486e2a90723b436154818a16127a922c4bd248951fe02b8074a8fb01040bd828b27fd51ee351811b09964802a3cd377287d51de02b817b00e951d604482cca8e701f40515471879e0f4ca37c613012a0b32464c037119151b6300842ea647163499188c8a8d7460c03a488d8a9e03540f647c7911a1f1a4f7c9ef06ea27c28a9c10f22a551a61e883d328cf171c032827aa8cb01040bd9152a8c715c400e827aa8c3164c122917b227d517e2cc8045171d4d2e9a58244a8bb16bc205545b8cea1892a2cc0830c0210c2a2bc07f01492e3ea1b824490b7216c401818094e72e3c1bd8a72a8ab1a8c3715453879e0f44a28c1250d5e0cdaa27c8e70c51188e4738622a89b303c1bd8bbaa897) (q (ReplayFast.packedGroup 6 0x36d41ef4cbda382013c03a4c8d8aa6155463a923d18b5270e2d885af11a2172c0948c5d10560a344e1803718c5270e2ab8243104a221ca848557080123462a985551b5e48f469248cfa47a0c5a464c28f119120ae2a9855519fd1af665d80070d7a3624468882b1a1a3234225844d1a0a33ec689858b095653fc1fe489381120b22428c7df112521362a88555183520ae4e18cbd119e32ec6c4858d11a254246f58d291b5a0cf46cd869d02260d3c18f884d10a220ac411825d0002090a65ec5550aa632ce91e84269387233c6c4858d2875234626594d2919f36241468d58800f3624003848d18ba5434467874519aa33242c5844d19b6112466785fd07ea0cec65e82310d3a2064443890f18a1233e62e8cdd18ba33946c485892a1a1234003879f0f1a11242268ccf1992336c3438cd107e617f433a89c3119e2344a8049c38aa6155411689c319661174a8548d191a2206447388870c421ae41fe4ce58aa6154434b869919aa46fc65e4c5d891a001c226833f18b9325691e829e98bb123400381cb0f2a1e342a884cf2a41123635e8c94800f1e543c680070ee232ec003848d067e317465bce3f1c761d446ed4c5d98ba321e3a5874f1bb1317671c874d1bad123665d878d1b121e6c19f87231b2a35643848c40800f1af40038c8705e2123465b8cdd1b121e543c681f703fe1e6c0e88cc5074e33041f48c5c996f1af4643844b199e123465b8601045e0fcc6c4950d067632f4662838d196a335440d858b199132d626194d09037044c34e881a97cf13fc5f3448d85e20124044883d03ee07fc0e891a30d21001e2d1879f0f2a1e34003860905da0cfc3b7868f0c99001e6838d8907de162c64a8ce508962ef40038005067e0ce42468e151a9634b46eb8e3b1b42180434c838d103512362c58d1b29f2544c25583fd10fe229c24687090d2e32d46d84d1b84fa36542c584b707fa221444088ed0f9244f2683c1ff0f2a0e9c6c4878d0f3635046f88dc7067e0ce46ff87230ede366c6d6874f071a1c245fc4ce59b124e3c64a887f110a22042258bbd114e23b43e4833f067209f46728d2d1b7238ec38491ee99cb162c67294f9091a544c25b87090d2e1b143a78da8891b386c7198da509fe12ac2464ce58b1647bca1585610b62381c25b92488d7b354435e8d8f0aa21554303844500f6111ca768d891ace4e3c44487e72a4e02946b081b51b051af635e8cba8e8b131ca6846bd9a3634d46a886bd1b1253b467285ff05b6161c683945b11d21f944838c568d7b36246a88d1b0e8a543ca7686bd1a72353469e8d469a9b53b434b833f1a7a353269cd50f229237aa35ed50f0b0e53b435e8d412a1237ac11782db0bfe0fd4a218de48d7b53b469e86bd1a721c248aa4d3d807e161c26784010bfe0b6c03e803f2a2d1af62c386bd22a91d269b891ee8d7b543c6a383ef0962478444288ed0d7a1d3469e47459b12161ca7687450e92352c6a083ef29f2351c25591e1110a23b491286971c494896a769155867e3532712c74b0d791d266b38d8929f21d248aa85872a46389419f8e330d3a459e19c8da4a2ab547c6c44e25807e0fbc2ff82db045e2344466916f0fc621fca1f852b23c11d262ff822f0b0e1d241f791551a5a38942588697244a47823a4c5ff05b608bc2c38deb2a121d246f847459b12161ca7694f9067e1d146a08deb2a1237c46ff822f05b617fc3a4c3f50e961a5c8b74745a9da10a43a28d4d0e1234e23a2d5252a4617fc16d807d007e161c2a485510aaa459ca8d84010e921d14373887f1112220c89787e711ce47a4157943f28e6516c31283c70a5203343398c1b25f64cbaa92c2db007e53e48aa8e250d2e546a8aac3ef096e45548b191e0aa470cfc71d551b8bfe08bc2c383ef080221fc44188cd11ce17343124d1b9a6a362466d8d1b2a361624a92551baa3600fc6fd551b9b1234d466d8d1b1bf653e4716833f1c7e1a5c25892490e1236faa81c4851829452634e86971b360cf46ff4d359aa253b48a482d31a69452601e8d890b1a452444484011acd45266c488272a0535466a8803d1b1216346b384011112209c6b082dd2a0535466a88d8f8066318a6a8d51b1b1e548c35994f31976543c6a88ceb059e1e540ff879b0096168c1288339074a1ac48a495279ac20b5c69a51498f3e082430482c72292098c18b4d51a9e632eca918d672a1e36242c48d509ae3117495d4d519ae235f4675807f0962100c43f8889110a041c3f388ed014a358434b83391aa21b1408983b50641548ea918cbaaa4b0cfc71f551b9976546ca91cceb067e3652a8fc5b10b5e0cfc703551ba9e6546ca8f8d710d6617f4a9187e711d644a46b0552380fe1e3430b87950aa202940d495218eda151aa8bc5511112220c3f39516aa3f0b8c6b0551daa022202a8dd4f32a33133c65d551791ce029431481a92a2b1d0c2a351798b1a45e2a89ce330e1236daa88c6090595543e26494d299ff16c42d78cdf247a33faa86c5530aaa16c42d78cb32a1748f4665489f913e1192a84c5530aaa16c42d795079a5248f46ef4e078aa61554697923d1c1934b62a985550b6216bc696923d1c0d4dd601f80a50fce4dd2a82c6090c99540e2c6803d048954063e485d2a9ff13fc43f88a7091a0cf467654cd87fe533444454fd85b650fc9bb8404a89f1c2c48288d4a60f) (ReplayFast.packedGroup 6 0x15040ea55bd846a08e41b455bb8c1a224aadcc7930f1614fc3b75547aa8e0602adbc7930f161db2adad41f0e520ed44888756a4ef153493b8727123b22e448e55b38b6e17daad8c52b265e0ed40c693bcab5f1e2c8e64d3d8cd234f2ad6c32b074956ae3d486b90e192d7e1b98b5ea29f453c6a655a984c2019aad2c25f2b49569e0238156ab4b0c9c1b455a387ee13b2a4ac78b0f321b2c3915447a92a511aad0c44d0201567e11c83fb0d5e160a9ccd39904be23ca4c4c9871312160a4c1c97f1306160aacec32706d553e61ba94f8a95b0c9c96a477786620e92389c237046a52b2387c7130eee1c3aacdc3af0e52566635c8756ab2f03a410555958a72147aac9c065084d564604682c8ab1f14840fc84eca57f4afc0dd475b8f520ee410b875b07720e04489558d8a821162ac5c3bb158d56262f3957eab0f179c3455585890a43d2ac1c19b0a76147a29ec53d255149f693e817cab035224386557f8c761a2aabec32322b955ee0b9836eaaf354d4213557782c21372a8bd51725e155d65c4837b16b555ce10a8a04aae31e2c3cc8722aadf121426e4bd587020dcc5ea556d84be0a62ab5c3231e2d55a60fc836eaacf056c1ad55658a3e14640cf920089bf1bac26f45658aca1b12a52c42709e248f28fec05723fa5292ab1d13502e9558605b9120aabf0e64105555d8dda0dec388555b882619ba9c8d3910301556637085a68eb71d6c4394d218ade15b46905557834a0674252555582e60db2aa9c045048550de02294369cff00dc0228e7e8c47188c410512b91ca23ac897882722560902aa8c1492711553e10983bb1225553645c887282070874081554b831e4e5c9df5549806e01549fed3fd00e5551e0ef81baaa8b12f464c5543a47a46d41884bbb86f22eea58dcb3306ea2c6aaa0c24b054154fe1c18a96aa7b018413c553b94b22ccc1b98b1aaa7314e43b555378e861b12a9ac06504ed54ce8dd8078aa630154a5c551781be545aa97c2172a5b0f74a95cd090e2154a63ea8072a57b088495e55278dda056c90240d38026034aa92d1630809548e01c94f0aa430dd4530551f8f161e6436b85eb0e45546e2ff94f0aa2f0224188551396062c2c1bd8a4caa1b080407e51fda3fa01caa85c05729714af695e866eaa13009406355078a7e1daaa80c539034d53fe0a6834aa9f31bb438854b9807201cca5ad1bb121d52ce0cc83a4a95b036c18854a1861a19baa3bc21d0209519610e81cca8b7041c1905443a97210023e9c7d308011ad635a88cca87f2cdc1de8ab89bfb043c683481b8f261e2c6fe43f587ea206a9b9c58b26e5314e2c58c52996b32d4a595387a82e4e1aa05d1eb281505463c98150a68b08e49a243338afe0ccaa1ec589296950a62c394aca84300fc20051578b1e455aa0cc5992831454e0209152a75b1cfc9d6518987664622969c21925a5375e2db8dd6a82b010412153f5845652829f6c03f080544fe2c8913e911b0f2c44653d785b250f2882c0e322094c4610c9310a4ef149c93b45058a4e14126dcc16f1b714e3e1db9290a2f300dc8bc51c5851247126f9c0451be54dc637c9414a65f0ed49fa5315898a50a250ec53b14394c4e1099312a54314e495052f58a764bd28f0c3ef23c1296e1f78a5a909708bc42548cb8456232a97dc2ef27ad31760948c5ca493132ca10522581ba47b28e0d1c1244a26bc1d68958a44b0ebc1dd894ea38326844dd83b512a145562c5890e991f166425c8c8ea29317fc157513d8b2a100a71fd2f1058938ee21c80e108e538e62db85b90f49381e29b8e0686b71bb41ad4e258566531270ac089010a0c52703c4911be3066c28e4ddb8e6e066c24b853b0a39376630584449baf180c2cd85829b77150429d84a480bf017c1054db984ca0db26dac29127d9368606a865b08d1363e10e80d9041535ae68f828304fe36ea6a8c55501ba082a6a6c2170301352e2a68c329a7b19942c14467819e11ec32a84669a731a943714d3581120b2a696c78b0f261daa694c7bd07cd348e39a8323074a07e41b34d21a23e062268dc2132629344e1ba83731555341e34c831e9a0b1d242014cff8222043c6cf4ce58aa6154435184a699bb117460d4cdb83662bb2668c377063d333e4e185cb197b101c2134c8d9a2606cc67a4c4787d2247a448c89110492a2e01a947691f3154c2a888f894cf154c2aa9506938735ac2aa8553247a3482468c87f080520aea1282428c43010409b43899106239c31043518b6216bc468855706a2539c64683891056542408884b318a520ae2a985551a5648f47014389938632ea1a8c5b10b5e23444e1950d07120d4401a8c7486a3270ca8685af0b6223441c48d9d021e32341a885570952314ca8443518b6216bc46889c32a1a32340bd829106a220ac54283890f2a1e340ff879b0b96484c3918c4714aa1b5412383a51b922a8c53383b31515311e2d794d11c0612cca8443898b62155c2d485530aa2155491e91c11a46316c00f810f02f6542454c84b3095212846954351938654342d885af11a2155c2d485530aaa0a3412188250fba0d4491e8c5b02f632f21a8c5b10b5e234414685570486207c3e4882310ba20943ee87f9103a041c4e18a852a1a15842a48c471b3a043c190831f06a23234a32817b095204cc909818d0e0a176c1c4807928fa1ecc1d682130196)))) (q (q (ReplayFast.packedGroup 6 0x10c16c94f094fb3f24b0d8a7d20a5401e8259039200e3a5c797902515920e340bd964894fb41448278f23203640ac53e8fc69f93015c02a8fc8a4b702dc05592bd0f320a7c34595cd2c62564a73fd2bd1cfe1c4c92d85f5257a39fc38980db24b61094a8387992b9e493c27d85ed09da0fecb40525bad3a5a4273fd2bd0f261e2cadd8e7f24b6542e36a876ca4b708d405580b7257a0a84b19961f0176541c3c9878b0f3217cc2f695cd26ce573cb18961124b6007c110815709f613b4a85876b089e1b3cb32550b8a723d6e1a086af094939fe95e82a12c3e09f43a180eb2d2a11242f984252a1658dc33785f91eb6164c73f4f5b9eda3d6c72f4e7fad425a7c11f82d51cfd5a864128821110e239c69f862905aa3feaa85d05b20ca3a5c7bd85992a15564eac99610acb71abcb2d542f896a50bab4fc593048553be3c9878b29dd29f60bd834f08ba29f2b49d69315c53d6e2c88039121e586c444805700aa209c1218f5aaa0f1e4c3c586df2a0d5a667b982e11dd959ae3c9878b0eda206cb3550ffa1fe5a62b4ec24b2d371b742d350ffa1fe401c1688f7aace73fe416d904aa2030b5c8809006ac4f59ccb1356999ff2412c16a8f6aad2f511c53256958f261e2c3b8569397b60ec45b6566f831a34dab34c233049200ba5dac37b17695486a23952114d528fe51f966e8e1f1ec438783e0ab731e843cf929d094128fe1c08a3e9e97085c4a04d139a2659a41c08a809e8b3d2c2588f44a57b4af406d87130c8a1e6492781012b9e5a442fa968107f60fdc27695b909f55a4621383f72d0357bc8f552bd8c7e180cb40960f25795a0631f86032b9a5a44aa396411bae5a04adc955aad23040422587990c0618fcae686452b9e539406e8473082e5844212829ead1f1664a98568d8f660f82b0ec6eb2c395a2e77987091ded0d663768358ad131ecc33e5687899e0d2a8e4d1c91e512f3e5e7837315515a1608c8156ab731b7cadc5679acf22b641d58ac6ad071ecc33c56818f161e64b3fc6d50e4559f621a8472acf71ecc33c88f5251d59e61db83ad16c933c63d887050dda344c678555b884e556c27d556181565582a72d5bd29c9538eade81732aaa5674a7155d5a442575478b5677876e0eb453156758a3e129a26dc6eb09b559ce10b8213148d59c6b3883af07762b62b38cbf5075a2bf295fc0bd08a51d66394818d0eb1141e393818f0a52141a3acd2bf0eb159be5698373149159b608d86b0acd71b3c8f556699a262f42548ca9106e62ec2580cb01075e0eec56e4b0196020eb45fc555b8b7e556ab33c9f71449590e3d0879f0c1a0b34b21808d0415599630585828e1f342438742f78c860bdab31c23704660bca02dc05b04b959860a981d4ab7f054cadf52938a564a4ab2fc54d0dd648124fcc129030127de4fb89f9076a286ab2ec41309d92166422885893ef0ebc1dd89f6a56b342495a563586820d0c36881568c8f191c2c1525b8f421e7cb1a925b04f5430e3c990c30c82206c53d565b824a1292b2cc1492411595e2a3844eacab04a41a3565382920d2ab03c3232c0e0e92b28c6ed06ea5132a1bc599286d27beb2889ef07020dec50a5651944627d41b98a1888431084033564f882e019ab26c3e903e20db2b25c3270d61563e3c987992b1d28fe5218375147d5926544837514f126764dc83731339591e1918decac8b1b3c1938342ac870244b1756418aee15f433755cd87ee5732b1fcae317b60ed4606563d8236055ab1dc4e1084d58e62df8422ab9b0fe4ae6963781ba11caa96c7b1181151363d8952ca30b03640334a97806e4612541ca8306ea2a5a5eacbd5289954be3d8952eac6b0184b08563387ee1e6414b963100ca5842b18cdb927a158be30682ccac5b149c603562b81b205bc0334c118042007400982652242019a5eecc1115ca0ed45ee50c38d9e430ab14cdb90665573e0f895ceac4f2a541078ae285ef08dc11982f6ac4b091c1505623817a0402b10c2f9074a0b32b0fc5b70b820a6ab0ec6ed1795586e2c894b8ab9b15d4ae656118f421e4c3cf878b2c21586604380850415585e30682c8ac2b109c2798422ac2702441055611a41a09eaaf2d11f2bca00bab07c5b70b820a7ab06c6eb2b69582e0a49216ac130c8c78b960783f20daab02c0470201580e00a82c8ac0300940ab55ff82ae046c29055fd82a602ec10e92a7039d4d9e0f79366abbb0decaee550d83e254321eec38107b9577e1c095deabc357843fe55f3834a57ca4edc3fb27f2276aafdc60d058d57e645a887887bb0edc097852707b957de00e80e325e15226a448710abbb1ea4107812f0d725772afac20f25b549563939254abe714cc8cb55f180921a42af7c6cf2bdb1e4c3c5876d089a1dbaaf5c32b296557a636786b0a78708dc11a82392785579eacf84ecabcb04fc0c455e3846a08cc14b491384260eec4898d092b5557860c787d0aa8f15cc2bc866e87bb083caa383dcabbf04bc10b83bb0a56244caa3c87510f220044069546abbb056c3769580abb71a9478b4d2d8a8a34b29aec32b26b957668d781009a5b18fc69655d786d60da40b78276abab068416455d387f613b2ae8c63f0d15573e1008104ab9b15ec337423184620fd29e9c7930f164f4aae5c493086a1462ae4c12f2b01571e301864cab8b16fc21355c38332570619183a4ab7f) (q (ReplayFast.packedGroup 6 0x127a937c0d524dd5bce37a86f30b05191e123834a8c6b18d432356f18bea5892b77c7bd248519f632a847b0cf95bb63758710a51b0864037928d01f55bae0ae86eb0f620f8443a8801116624146a693ef096a1c3226fc15d09bd49ee93d968cadd317842f491a6adcf1ed43b556e588264f9a24ec7810cfd01e624e852080ef01e40008076918712ec8ad88c30a615b8e3038444adc3170c3d256df81e63bdab6ed03520721d2c81d56db846a0c62b6cc21907bd5b5e292848521f94ab610c870e81ef086495680f6998f1684663864cadab0fe42bd856d0c9a113ab69c6a3093d5b46829907509723c9ab51d6a320ae422425e8f2aad9f12e482a56cd8ace15c432656cb88f6506ab64d07f20b212cc796552baa560f82b63d05720fa12cc79556c58c961dcab61c211077a027caa556c18c0a1932b5fc7930f0e1a22b5ec5dd0bce469ab5dc6df0a7e1dcab5cc78707c94f7606281d490c7441c82141db8f261e1c34641d987560a943d9865703b20c1c0ed81e127b9076642091ab10c621c41cb81d9251d5ade6678d888be317c409dc7bb0d1d04d609d800502695ad606280bb22d15ace1d78ab6ad6306c40da8f20a75f0254a3793af005d59c655c8b37076a2c8257fc3af15fd58feb38963ead5f30dc61f852915f15ab636f94fead571644a1051618b1e45828abc03b22ad484615c92109d031834740568183965a02a96c7af2a595aa63dc83e4ab3b1becace55a58df65692ab3c37b2acd4d7639f935ca95b1beca5655eb8e7257aa29ec7330a7955563809554aa6b171ca9a537182da4dc250ec73b1439227e2a7889ea9830b64a6056a78ed20d2a973c37d06fe2a8288ac3f9257d3b3e81c902b1dca3da42c88ecf25ce457a767c4011a7e00fc7675113a2c60ff27dad1131f6a44541698ef48b6f16dc33756919ee63264829543ba3ea1142461c8c3110548762cc943a9f63165402184bd1f614726b4891c924395a962d18250a7bf1e4c9ef56a3ad463cc425b8f22ad4712ec25c905cad27149c5a4558786fe2aaa7f8c375162d3cf6ac3837106fe2f4207ec0db01f939e673c8f3d051e0a047f845c18b8209d2b3ccbb906ee2a52a50cb13075a2ad293fd27f2d193fd619192209d031704a504e739d0a40dc1448fc29c9f3a041438e729c87393c1438e429fbb0df41b88a809f1f2c14585837516053a9e5828a4d07022c2a73dc59f2b6539be73d8f8f1fea39ba73dcea71fea09fc73d4ea79d4e0a047ee4ff585160a147af4fb5a2260b5488a4ec5a1163a5c1478f7a94fb29f47fa8fb505023b1253eca7d1cde0a0c73d4a7d851e29f2b35d6792d25590693f928eab0f302c1bc8bb8a8db2cc458c837516994bc625b8402a4ff23d4b445235810651b285ccb6b15860eb45b14ec1896e12ac75f4e799cf239ac1418ec09037206c0804fb7896e479a7d8d27f08013cf67d882891eb93cde11b823305e93cce2f795d0847b460c11e4e7f8b2a3eda40dc0bd103529f67af82891f6926267998f3d09623cda40dc81b0cc656ec85c868b0bde29f4ac391af2b9e4cfc32f865d01d61e6491a8e7f06da247c0bb842525e21b3c87f8989161255e61bf837916b14bc68e792f12af234fc0228889104e090c13f95ef851639d2abcce5f1f924632978d2f11d1148d653e881b2172198c11a92352a0d42e631f881b817a206a54cc11109662a626a8c34b2d0a0d0a40dc0ab1aa2206c53e91af2bda1b54ad990b92af256ec87f923f161155e621383f70e2659aa85cd4ef0b82109c85c9578abd3170413b55cda11e12f479752f19eda55247e34d51a5e23542ad1c5952319556e01c91e69aa31e849b395cf020a354406d95cd2b454bc6af4881b089a112c301822125e25734ad19637084a57b436f86d52ab55716262963cab47180caa3866f2c82375cae252f1844207cc0f881ef01561e4c3c587990cd61c4c9788f170ede57bcacf86df0daa160cad184faabd302aca7785c1103629f4af49535217319b485c55e98b82109c2fb86d52bd9473e8e785970b32417285cc5c1046a1e4c3cc83f72a8644648f584e11cbb0c9caf44e599cb212f425990b89cb342ac25a90a49cab5a8c72a8e5909623972b51d6a3097a12cc75f56a39d6a12d4758554985025522b50c6751d2d206e322881aad03011c264963ca47f48fc74a96811cbd48feb50923f1ea55a8614782811fa15a7e74a828d1cbd5a7643f888b08615a4690e84b5097a4152b40c28f050639d2b37c8ed2ccb1a5c3624f9b9f363abc73182831ced3e6eb328f9b05123d5ab32c281051e3f9ab19c895085d39fe81c8fc31d0a3da41408e7eac3f3f0c74282811ed1574e83c82d51ffd564e2e8870eaa670a3c92d550ba00a41241688f78a7fb1b749fe55078f261e2c3b6881b27fb1b3c53d52bd875a59ba857cb1b16a13f6e5988abd075a2c92752d0af1fb60a247524e7f80aa4ff253ed2bd1cfe29f2a77c30d2c2d4ff62c9925b806e4ff2803c90f007254ca73fc0bd279d29f608092bd0f261e2ca858a7d1cfe4af4a7795cf2446092c11995070f3213ecb489681084a574a53ece7f0466496c2fa8799257a39fcb4a95cf0466496c14a836d0f264d9cadd83a70892583ca7780ab01761e2c8e6950704fa1d0c07585f3084a488cae691852c6e13ecb34866f09da04942fc900714fa394473e8e891d0e) (ReplayFast.packedGroup 6 0x1be46c9854b19a612f4447c4ef18491be66c986f90a16153c2238539086a14cc60a8c21096238ac3a68dd08df3364c2a784470a7210d46fc8c210e9a3712296c0190056055a23ec0152c0110b62dc86f90b0510ae21d854f0a9610dc60d40039b26000c6b286750b1232fc66688a31102472c487803f189a31dc1fe84b7121e112463e40039b2616240018df9085612dc25e84b11c6e3364715847d09c23824a2e87c5085a21fc70c8401007e35ea23ec11b09521534250850b0a72114c61a968109f21ae4619442b8b1237e42a683fd10fe1f14453945d0912382471584e119fa322c6274003800610ac6b244338092031a215c44b089a35bc2a78d930b12223c1fe8881114611f43388885118a21fc445806b0a9633a421584330bf238f43268d490e8614b2447c589096e12f42588e1319ae388c674842d28ba381498a85791c7a31f46a4890f112a10ca216c54f0a963202001cd930b12153c2a58c6108a2324c44b8d81194a517444787c5113221fc2008003007e10b46504d819b2616242588d810a9e101c2708e010ce211f445188810802243c01f8c4c9c03364c2c484b11b0212f4254806b1ade33a46b48c852e52046c2bc84a10a7219326c0cca31ad2383a649cc611926225e64d8de11012225c4518d8118dd324e6308d930b12324c1fe8881114621fc44593f4994b327c6b48e0098c3364c6528d651b26324c2c4972b01e63182652c4471aca162425b8ca5007e100444088a3194a360463e53f59b02202463b4d818a9e360271ec54f0a9634d4449929708ea306a70bc6070b052296452888e9b0303cc23f4d7b88525cb2674c5891af60bc41778ce9080221fc44584331a6533a60228ce89af716246498d69807e20246a1c895080110ce2a7854b010618042194d0b8a9e152c2a68c2f0826306a681c0a7020533362a7972308fa315645188969197007c0ab48a185be44a2035cd651b26161403588cb18aa340c02188a1096e0ff443f8ccd114e1222450c56b0b0a38dc66b8cbf1142228c3e2888128ba0ff470284b1262a388a681cc550b0a49b42008ccd90fe22043e288a328ba32fc7158e0909c233f4627c44f086a313a65fc54f2e3931562d185850a9e152c65f887f111222043e2888b104e228ca2e847d18aa10a4216842b000601ec0418563199a342c6818d689a170b3c6544d038b0a49b46bd856909c233f494b82cb1a9212dc90e85d123cd33f62a5854d185d33362d18ce8997f34fc1fe84b71a2131566b485850b4635bc65f8ccd2e0e31546854ccd808a49b46bd4cbf8a9615342708cab989e10d46174c4f8a9e153460c48cb80d6364c2b585850a9e313c465803f24da100443f88810f8a222c451945d101211f433a8cbf0b46342c67e8cab1a0532fe7158e091c3232ae28584e10982127a465cd930b0a232c2588c55891222ac44283fc9197364c0358c4f18aa11344654c81911e1f1444c887f085a000c20048cb9b2601ac6278c550a46153c2a68c8128ba232c25e915b1102228c23e86751c5638242708c8b8982308a640c5850a9e152c44787c5114a226443f847d080219d4001842d2e59232e2b5854f119611f433a8e2b19b24c5470448cb8ad616142a7854b1142228c44588810802000c21688cb0892383c98a8e0098ab15ac2c2854f1916168c655867508fa228445187c5110251748ad83fd09625ca2627c06b0b9608ec2d38c4f089a324a627c585008a100443f888b1012111c6b748098a9e152cb8f406b9b2615ac6c3859b0b3e385c43f88891b02222c413806b19023154b9180452e4e31dc63c850b08925ccc62693f5189d01ae44088a310fe222c2a78d8d2e4611fc23e80f300d6322c2248d0280d72024035921c91971124666480980722224413917d0a461fec2c2878303c607743bd8cbf119651f490e861f00de3ec44048e3c997f21fc075888b2e46161401c926d1112209c2b5973728025c6465f8ca9059e5cd4b98808b0112350ab9bc06f24395cd66518de719415cc60e59388ae53328c6429315193d5c6644488272e6138f625e81349c2f16144878c8118aa01148e54d81910a23146c08c8118fa12dcb944d8190fe1f142b585850a9e153401c926d1b0212dc25e8e2319ae4c54b8c8e049b0322144628d8d2e523602653c54f0a96142c70b890f10fe222cb91842d1c7a01fc2268ca6ae67132490a4de78992379ab94c54b2e515cc616a8ca8ae5f09f490e526d8962100c9368488ae5b38dc65584491c3112262a5854d0d2e1222b95c54f08fe5c0c1fe57278a96153425886972e4e1012b94c74b0a595c9e9368488ae1f03ccb875725810a022c41657238a9e152c2fe842aa8bb153c2a6945cae430a34a0a571f80fe10b2b8ec67508f95c6e3e29432ae33015c20648dd914a2372b8bc69d063d5c562a296c4ae270bb441e57118bfa10c2b87c03300e5525e2d8805510fe525c41493c4abf757eca37882cae1b0f4437b87a4816b18c405a45f18cc617c2881d10304f55c2e8e38244a84f165ca1353bd831a4ef49825709803a037c13c91468d4f1aac35387a49f3b12b47ce5707896e3eb62588facae0b16f413c5703914a220ab80c6a10d3e1e9295ac2190f624ad41f055cb8e6e572ab7fc7270a4a1d4ab7ec5ef0d0d5bee0a0814f24715be63dd9180adef08641d583deadeb0e94093873f0e72))) (q (ReplayFast.packedGroup 6 0x225c0fd8bed24d20ed49608759265e30c424784b30e16383c2e78d6898e71a842a5854d18e531de237854d112a30d42a58c2f0952000c359877f03c6077463b859d23b230c429184350a76114c57a809918f20ed45f68bcd834a225c2518bcc98f34e5c8f14c778a462a9438284a900062254237854d186a152c61786b30efe1b8c35086a3086a14ec290889715ea07ec5f69269076a30c48f1891b10f64c4c1f28c04912b152c2a6846f185e000c29c854b0a9a30bc39984a9086a5594351889498b306945e6c73f07492a962a6846f18b22bd45e68aa51a96000c36a8c3518ee0eec1f38c0498ef11bc6a5854d18b22bd400186d5186a14ac4e986cb13a21b5c69e854b185e1acc3bf877b0eae246c43d8435105a07cc06e83e9145e5b646024c5988de15346a589d113a6152c6178c59000531ce97a8c2e979b11bc6a58bcd000531be33a8d86979b15345e68af513a2274c2a58c2f18b31b5c3658d3d13a2274c21a92f508e2105439d4bcd8a9a27444e9854b185e1acc3bf81e303ba1dec36b86d50d9630d469e8c59076a0ef45f68b81298a0aecb7981d688df11bc5e6854b09e230e25e6c46f082613cc25480030d661e0c2a581dd03ce1dec55388a9179a0decac0812f19e2202457b48a99bee596c8ae46878b421674343446f88de10d49b5446f89e21e64454820108de13b400186a303f612a49508c4f0dc522a645484132cf92f3e5e78c0898c315bc2c086e298b314ac9c5929291534a5445480030a960fe420989d708ee34f4627c59d084d31262ce86e297df07040ab48a980061acc3c1854b03ba079c3bd86a309e613c42098aa7187247b46fb8c37179a0decac0870d025e242c57b887b2d1a20269218c06891f152c2a68de11bd2326c089848f11522022034c3f900d12f2e1fc85a11c2d1aee3c584708a6b067c0174489887614e4319844e80d707ec236852080d310dc2c140038006153c2a5854d00d201ac6178c1b0a6a138423884730f1619840f98c3709e613c45538c3909120fa4603453580d2153c2a5806b183615346178d0b092711c4239879908570804276406b80d2000c6c9853500d610ac23884730f2607ec290406b8a6a01a4249847100d214d42498c330a7201aa249c4930006364c2128df518fe165425b8ca71c6901ae1fd8535092601a4001806b1b26153462489d1186a34f435c86bb1a962f2c2128df517de12dc71a4bcb8a9a11d4b1b8473145e08040728d870a9a13e45528ba10bea56745a395e9179601bc12a8c5898930fec24b84f11a7a278435c89e4986711c423987932701225628c851b0f264e6a29ac4931b26153c2a68c190a6a308435c8894912f069496e4535892601a400185390a9e14f457587330a9a306428f81ef09e615342a78c19153a04bc2788c1f112e0e048e98bfa892701a42a7854d092631246198c19182a30842488535281930ce624849300d2153461989d313a2308c61a8535273e4a22626c5390a3130ce035806918653126034806b0a9615346198c2e892701a403584931867153c2a584ef182a272461289cd0826107cac784971a79124e034800300d6364c2a7854b0a9a274c6178c1913a2308c27a8c330d6e31243c98d3d092610ac29081fb08e531262a68c2313a2153c60c854b185e274c034800300d6364c416847103f610542158bef189e124c28f86050b052fbe0018d93084a10ac6fa8ca718fd107e238882d09c2107c0fd873b0a4122aeac784708e771cdc39d8582914b1984416446b8b2e12b43a7966480d3153c2a6846b086a3064034846b086a153c44ac4f1183d01a6235843500d2000c6c988a51c6a153c2778895182922962358435087601a41fc800300d6364c2a789bf085a13bc2798c15153a229444b838306f62ce4a718bc0914b12f425d8dee912f1e0c0ee81e70ef65222235c069000611ac71a854b19fa364c2778c25112b12dc6fa446b8a9633f4235888e8df3112c080446b8a9e152c60d843908d630e44eb806919fa0fe40018d930d7230ec2798425154e1be431f87b72d7a1daa37cc54b0a9e306c9f38ba3186e122460387b90ee61dbc325883d0e6a2e145f782a51a6512263c181dd0ef60e043888d092d1911fe06e847688d713c467e40698a9615340348caa8857109463f8df51c4e00e42ca926c80d301a4001854f0a9a11246fa8c9b084a377463780f300ae11fc452840c80d313cc37c8897091211246c985950a9e152c2a68aa70856243c953887f1462342c3e28069081a2252215c54b0df22a9c44b848903f2000c6c981dd03ce1dec21584c10246309425284bd02fe200c48484f118725574ace8bcc88571be421588970912024c22281fb03f211aa44bc6f90a9e152c0f881f31836225c235c46b1a1611da235c79908d613b244bc6f90a9e152c60d81f309c211dc6c984c1088e13c43c9878b0a96309461c86b90eda30ea244c6f909121304b2d85231b26152c0ee81e7184a12f427984f1154e30e435c8c3b0a8a3c5c57b8bef112e060444cc37b22ba2f3244bc54b0ffe201c91591d3180d225664f80f318e5122624486f908560fe4001806b1b26153c2a58549089222542588e271892328c4eb8c1b085a225c276950d18f203cc518489789d211b41054895899e152c61244899b261654224889509621224455888522b6100c01f8c84912b) (q (ReplayFast.packedGroup 6 0x477a6d3c18d076a06f26c9c5292a95363616280e12bf5361e25b93ec99030e046404d81a7ae44bc40e915e9af715e42524d6f90f2227423d8655019e4bcc067847b10f221dc3f788f101f219f404c861708a935a62a993309acb18fc8c04d4b81b651da6a4d32b066d34ee23d9640872706341c94d338b460a82690c69702224902275c4eb084534662cb94389a233fdc80b838d20512abe5ea8aae893b1ebc43a8877120a23c424e87109a170f240ad88149a13309c60a847b145533f60fc83a499f31eb40c785291a6d33ce06796ca99e31bec193836e99d30eb4948818d27b51ef63de83e499c71efc1f24cd98e7256b266bd6cd2415334e2c5949c999b1704898868e998715143b94cbf858a0234b094caf84fe0a047424cababde3f0a653c50d093d329679d84b32151262672c89889947596c6fb4ca182265c5a64fc2172dd5326e2f185eb0b05324eab1820a99174ddc0504c8588a25b8c22c4c8186f62edc63fc6b9177d31f6b2d924906852a96552969698f3162c73f4c7786fe54fa607caaf06fa303a639c5710ad217da637c5750ada17da627c5770ade17da625c2372db530be37b836a983f0c941b34c1d8f260e925e0c7b102ba453cb764af5807606bc0524aa78af252c2552c3d52a41274610b821913e5272631a876c92270dc412a8fc291b35ac476481b31dcd0c7e1fe9247287909762d8834f050e175c46c8829020e0974005831e9173012c8dc48b185da5a92455c22f00fa1f0a44cd379121d223eb198d3e905712c49f692472cc91e0e2cb882b2cc91dee2c6828f22f24c8472547598a4a44722a4c527270512460f883e888df22e445841ebabc206020f3c3d30cd61e920f1ca7b0d1d077611281048007078c2a7854d183213c42a6854f03c630640f58aeb08de000c3c181dd03ce1dec60f8759182a152435986a509e62a7424895c88eff14e49d24535834614d23acc54d0a9e078c2778c188a9315342a78c190d661e0c0ee81e70ef613bc27884f3182a1b8c60f8a9d025e56041c096a917f512461bd915d178107ae0f1854f0a96306c29d81eb0006078c2a7854b183611642488be303aa1cfc0cd833d074912462a6854f03c630644df80030a96306c3ac846f138228742c186fd0c2e066c3bf854903a607d410f8bfb092230843b187330c7e192c3d28c1d16ee47ac0ec8b9a8923000c359877f03ba1dec1d7840b828e1d520f5c00303c6153c23780c516ee07ac30b844f08160b5416f849123ea34ea248c54d0a9e30644e089bf015e0304891854b183628742a4873f27f2381c24c8c15092237546e284b91985102e2a6854f183226fc2a58c1b0eb2270450e85830dfa02bc0609123018a066c2a4840b0e7e4fe47038499182a1244447889586760e92447cd1119f212e46574491879e030406280af2d6a48e4ac88a328817153c5bb8be323ea102c67182d919e5102e2a78b770a96306c0cd833f067607441b5960b043e2f0454e8bfb06e60eac6d341eb8a9a153c0f18c19137e000c2a58c1b0eb211bc4e0819b143a160c37e80af0182448c0628b7703d6102c19f833b03a20dacb05821f17822a745fd83731b7a369c22583ab252e2f8a205c54f018a2ddc06080af0a96306c50e819b138226fc2a68c191a32112c954851b252e12645f182cb005e338c8eb82a5173507ae04c800303c6153c2a58c1b0eb2066c23789c1137e153460c81dd03d6287405780c50182160c5bb840b089614f4954851b252e124424c8be305961b8c01796ef23ae2fec3bc8b9a8817078c6fc85a90a9a153c60c8d3f083221fc70487c5081511be00185a11b1a000c2ce8c6f03c6000c2d0859d0a9e1a2c60e442ba72e1d5a20fc7bb0f6e1b8a0f1c41f0856078c3c5878700061c749d184350eca1334238882d00d61b8c0f980e109c24c5427d9201002e3482220c44109f5107e0f1846f111e152c2a68c2f0f161e2420984ef09e6107c553965b1131223e23787050856078c00186b30f06152c0ee877b0a9a30bc20984ef0e1a313c48586e310f60f843dc8c0688df078c001854b0e3a30e2215c42b00061a8c0f1878b0f12152c2a68c2f0883104c20f442b80061a8c0f1878b0f0e10d40354147828e0f7a035c47100d620b220fc42b08ed078e001844103c61a8c20f84130925107e00181e308de152c21a86d11849078e447844108de000c44a88ab099a27240f18d3d086a107a0f1c46f0006223c26688950b4216748ec8c27086a000c2d085230d661dfc0f181dd0a7614e42298aed1856026463c83bb07ca2ffa455c3fb07f20fdc4554895911e11bc001854b099a3092447c441112a152c237888e912b1104343c435082630ca220c68708de153461189d113a6152c6178003112a572c21a844f0b4234f49cd8440912b152c2a68c2f086a152c2a68c2f082a30ca220c73b0b06110428f46878a9a11bc611854b0a6630ba247c375122511be552870508de12a4001854b0a9a30bc44a848f0d0e2bd43ac86e30b422fb621a844e8eb31a843518df08d0f153461a84a90a9214ac62587590cc25c0434386e28eb315342a58c2f0efe078c0ee8c31186a1acc21a929917da0ed4a798c78891f11bc2a68895186a152c6178aa50e0a12a400186b30f061dfc0ee877b0a4631dc30b94850ea61a4c35086a3122e2444482886118e62bd421a844d0a42) (ReplayFast.packedGroup 6 0x5c7a280cff71ed20b4c77240d189ee03421f6c2472ca50346068895707da276429b954a87db250c4f180d112ae0fb44ef89010a961fa40a989e70f525904b9183f907f6150426a86b308a21d4c05d89372e32085427789d30e1a242445a81ed0a024fba480c3810eb74ca44db47538e4e152c3d496412e4615fc2b6857b0aea0fe4228844f0176031430b893713061d4cb8c82150eb6246c40a89b7031651f21f6c0d112ae19c42a083ec8fd30fdc1fd86eb0dda58e21f6c0d112ae054c4ef971b13ce278c3d4972312860fecaa584d509de276435989d3025a1c9c37588d5120a1fa4386412d8a9a152c4e740d193ce250c4f19347126e03444c892cb1382035432d952681a34d1c49b87a9041e590449583ed07ee0fe41fd9581004627041dd83812c26153c43a887910e221cc400880d10de218447d8d4d025604b494389df2e36549c0f080d10fc224044ec88970a6614644d493b30f22507c0fc84ed0dd6274a480c52912024efc0de861f26954a1e01183bb03520fe41fd92850546040498280991352225c4ca928713b14d1e1fb97192a4e1e04b8d89df1b4e270432d899100460eec1c093472a5d584e1c0954eaa4f1ea410796412e460fdc1fc83fb2a4e276429993b30a32062c0fc87910e4a13b4b2f89d2aa4f1ea410796412e460fdc1fd854b0e4e063c0f6952711ae266c3759612ae33033c0669718ae670c8c1a2526383de498a914c3b524515cb644b89b08fd30e043f4572b993239aaafdc3a12bf60e8a69dc6551a755ca61dd8cf89a37255c68d89a8ae4f3da4a1b902aa24b1a748925723878a0f2c0118990ae3f2764b8ec89713515c6e32a86572e332704ac08990ae2f15144ab570792ae26a410d814924991aee35d83e8ae070edc4c156fd8426063c0dd55538e4e1eb43ab54b7813e34da47fc5992aa5214e2ca86991942214c47f94b6add71bdc1b456db9052016a892c113071a0c8489291deadab06641d054af806e164ca578240ad97206c94556b5852a09e267ec32306d20d9c3c88cfcad635c6c43f56378b22243ab19c599048152d6a5a807480b716d402d55ef8f221db2aaecc4d0052151405d8c84a5970fdc1fc963683d30ecc0f44da787ee0fe4aae402380464f844db4995abde279a4b1d33f136d219e19183408fe3206c9654023936e008c8f989568fdb1ebc067847b0caa17443f847e9a3e626da011c9b70fda24dc9aa96b12c66008c4f3958110ce0ed43f489952732492c4b147e990ce06341e382110a9e033c4cd96412732338c3e8896b13be1fa4037847b01f5219e98589a8804758ccb58930b126e279c4d485232b0227041da818d02b60f241a68211004615d42a780cf1a161f440f6891b100a219c6d3930501320a8c17982f9048e185c13c9411237a1eac4ef56b1ad6215fc2b6857b0aea260ab58c1a90052006c0638937013e279c1de8ee6ad2f0ef46c95355ad5226da962c211138226a44a189cd0a9e033c1e3818d2c824b149aa564187ee0fec0ad815d2c73266cb09cdf713a558060f783e88fdb24dc4db91f30fd952464f187af13bd4d3606282fc8fdb26dcac080290036524404c80c72616255cb0996010fda5aa44f3480b8dbe1dca3f6d5ef04221fb46d389a88fdb084440587ed269a2702b19c2231285584e1fc844f0c86277c23d89c0ac030fe41fd93b30a3257ee0f7878707d157be4ab852913b157864ab852b1399572e3e195c98faa01d2ad6c15309a9565e1918342ab1f1eecb7e4c4d87f20fec3998c4cab0319b41fb83f901ce11e2abdc1f903e20742ab1c5ef084d557e0628456aabb1984238554b83364ecaa9fc0c52da954f678b8735067a1dba3bac0e70ee9548610d814903a153ce30b844ea9630c8c617482b8b2a20aaa48c3f908a14f669ec9190a91306540a081d0a8fb087c0e8545da2324ec2a1cc21b22814fd629f84d4a7db1d9c3b087a4a7b71684990539fae0612029cdc6a709494e5e191949aa7170ebca0853838126111228ac51509a94e0619b8340a6f3180c30287a4a6ef5864acb536b8c9218dc2c153318a8e3212990d1eb0b06182418a52f386be557a96ec6a3083d4b063c386b0a53f0c940934bf78a16151a5eec6030c124a2a2d3c6d70b4d2bfe5ee8aff15b60eec5fb4aff875a2bfa94cc1f30f160c528a1c53922854a4615b82f4a4db1a8c252444381c2110a364c6c90da6160a934c78907c9498e3c383a6a4bb151c22c52578f724a7a923c2c9058a18441d252418dee0dba8ecc7bb03c5388e3048e22a3af165492251799a720d028a7c043080142f62ca858b2179440601f90a98b1616c4a214f3b815a11f24ffca0306ea27fa73fcb3106ea2c6271ec2fd01120bd271bc2ff2a6938d60d5810d027138ae3c487990d1d389e32082f49a8b0e346a282b09c475444163808d062d386622681d08887110c41645598c120bbc32642af807e01f405187e10fce44bc44482af0ab2100270bd535223249c48ae923c9c27010c25c925e9c1f1efc9314e098cc258e2703c0db062d381630482ef1a6938063dd85ef24c537e631f87b724ad37d60b3953c84bb1a6412e4df1a4ba04d26f7d10123e1249e4938f7b05ba3bd26f4c7012af51d263a491549bc3142cb2d4ddd867645726eac5a504a1374613c913100ba0c526e2c15b2922559a6dec3ad252120c616c86291062))))) (q (q (q (ReplayFast.packedGroup 6 0x255c4ec971908c6063c108854b090a12fc4cd8d0102c253ea25fc45f025a26a498789b713c60fec7fa82a3097e25ac1bf9032897f0fdc22f812d135255ac0fd83f92c121e6423c89c11a4614dc12f8b1d0d6626440949325097e22b44204537805215ec1918d231fea0d0c12f895288c726544a14461807252d20f5c12f03d5117e4f3865b268e278c35c87a908c2153c22f857f0ada0344371812d07ee0fe41fd89a92e461fa444b89d92dfe4394488853708c643b232dc3f90cb6148ca79465b92b64d1c4f186b90f5211842a7812d07f20fec4d497230fd2225c4ec87270eae245c48889050a6e56ac32d899100460dd41c0837f1336250c4b5832304be294a4add34713c61ae43d484610a9e117c2bf856d01a21b8c1fb83f90e8e256cb9187e91336268c4a1837b2b56240c87690e508c614da4d1c12d0afe15b42bd8575134626dc1dd83b912ae260c062970693470fec1fc812d1352225c4ec89e30fd25c8c3d484610a9e4d1c1ea80231322196c46b88b51a02265627989d292b70fdc1fd8df7268e278c35c845f0afe15b406886e3025a0fe44d489d3112e56144ec4953848e0b22281c48509ba077c9354461a68e117c2bf856d01a21b8c1fd846121b643d425590f7138203441fb83f907f611cc238849303f608043c984fb0a4259642a34461a6c64d1a22fc0d1139a118422f93b288c3254c92a857f0ada0344371812d13c60fdc1fc846108ba140c35c89b1138a11442278da708e611c42ac81fb2611140e22f857f0ada0344371895b07f6140c87e495b825a03441fc83fb132a5784b96450392a615fc2b680d10dc612ac7a0446187ee0fec23084b70962439a230c3f707f643a425590ea88bf11844f393632a9649542bf856d01a21b8c4f183f707f20fecb9189d9089e1494b6b861721fa274c22f8493138111864f193550afe15b406886e308c204a41fd91c888c3254c1fb857f0ada034437183fb0a0643a471781a90a7649541fc8f4d03963c2c229807f007e185c23081771d7e03cc02b94d88a0714ec4a992550afe15b406886e313c612cc4d183f707f211747058f490396114c30b89d908bf117c28189e700061ea4b7f89110fd2234a4a9c95312b614ec4f193550afe15b406886e307f6437c1fc83f7219a268e4ec848513820fdc1fc83fb0926274a4adc95324aa15fc2b680d10dc60fdc1fc83fb2a964d8c87090cd21be13fc4de84511b4e54fa4a9d2550afe15b406886e313c60fdc1fc83fb2766268c4d289530d72256c4ed852721ba432c242845d13aa124c4e2495387f6438486f84ff12a614ac4ed49a58afe15b406886e3025a278c4d889a50d72149487049a38afe15b406886e3025a278c1fb83f907f6225c61989b113461ae486653b381a204b41fc83fb2e3a151a92ac57f0ada034437183f926c641c2230c00313c603441fb83f907f613ec24989e70f521fa44ec89c108c24954b7f536393c64d5635c89e6a6971bb41ba870ca5470b2499d50efa07640cc258902a9e830fec844907d0962415a46ac7910edd1d6e1bf95928cfb206c346412d825a3d044ab412da696034433e954b139a2764292812c8cfb03444e685230a7604b69a589e30d7243bc09687290afe15b4068867d0dc60f1c1fb87e913b2266c2a5819326aa4a8c46a89df1b4e27043ad846308be43923adc7a90e520f1c46989112b361d6a46ac7e90f525c6c46a890509e656ac1bd8942a6ab1fa43d48729078e22dc437891111ae566cb8d89b719c6277a877c12d2696278c9a389d30fd227644cd8d0108de1d62096c0d1139a0fdc1fd8df7025a278c9a587a90e5215fc2b680d10cfa1b8c1e383f90d72274c3f489d90eb2121443790ef21d2235c231971b1382369c4ef534b8cfa279a7a0c67d13ce06a406895e11e824d1e06889cc9e8306a42bf856d01a219f4371802d00360fec7a0815723913d06068857f0ada19f437189e3268e0ed435c83fb1e814d1e39489e30f520ed435c875712322034094922b044626da962c54d2c194ac62e8944c8cfb313433e491d8dd6247488e528787f2192caaf4d1b8702273e10b968c8cfb276433e89e30fd218fc396854b0f6e0e2c1e383f9089e114c29185450132273c3d88d1b100a4ac446949cf87f218fc227854508a60344014801b136e273c9a180c6939f0fe431f84530132113cb8b85231b4e02f4a0992c5126d19f64ef89d929220f1c4f180d107ee0fec2a5872d0fd22734b8d88d311ae1e14477886f108a273c943899b1bee274c24285490cf94a1e2a594912e36278c3f488d7116a234c47787fd01a2273468089d30cfa13cc4a1837b02b657d233ed71712ae27041fc955d089e24dc30b867c9a031214abb49cf8afe15b42bd857507ee0fe41fd95812596264449b91d5054a260c3258493089e274c291911c925b0fdc21340d181a2278a495c53f0c96202a48dc81b1c0d24063db93628a874c3c4db40d181a213bc4e9435b926e5c642a5972310aa1f442a1835b03260c6c9e689a881a313dc06889428a87255cb918937031e5c643e840d18a860344496880110ea240448d892b0f623402480c90126aa1ec41c083e0925b03440ae93550dbe0fec1c08d4d02524fd2495c96301a1246e1c089628a8703442a183fb0dbe56b2480c20f042a24b23a9cff71ed20b5481c453787f20fec469941f0e4e) (q (ReplayFast.packedGroup 6 0x8dc0149221045327047fc4059846e3fe2014c0c900b200a4152823707ea3fe2014c9a7047208dc1d08199005208a429689d312a914b611c8237074206644a180990a5a08a43d6818b07ea34dc4aa452d8a5a26d24a1c3f5134601621fac22900b20b3c2968239046e0ee41de89bd2daa2542114c0590a5a08e411b89bb04520eac1db89af2daa2562114c059019208dc1148971128609544cf89bf266626ba114c239019201644a382a5055208cc11a834304521c7c14e4229846608e41a18341135e00a492489bf133e14b44dd80c9045208d44f5837521223e147eb909b212e096c2cc83f4928f14b44dd8239046a08dc7dd900b201a0d3c4cf89c514a627ac1c08946929f21dc47888790fde032411982372d122664988494d8a4e5bf202cd5e300b125261198f6a90fb17d4a5d47559e9626d202cc97f00b2598c062895487b703144a740598a5a0f6c0d491c113ca26d44bf89a7262621cc47d87290f5a21f402c875487b70f6c4b889bf133e032429689bb046a244a1edc239046e0e840cc89bf0a5a032411a83db129225344b0891312a12586064852d047208dc1d0819907b625244df894d04aa00a411983bb12ee26cc294896105e608d44b2844d1f9d25961c58233046a08dc7af8fbf1fe611247f791df225e20746548fea92c314b41dd897700b308dc1198058929b264c1dd894c929325841dd894887b714b4064899707b609544b2895c932f08e411b83a103320e8c39289bf005208cc4c98973132e2534109852913a9259611c823707420664014896112ca25243d682131335275667c899926010f6e11c8237074206644aa823504663d5c11b8fbb07160f6c7f489d51fca111c7f08fdf23be471c65449d58052274e29489d687b708d4119852d071600a411c823707461c941d081991f763d5c02c897712ba25ec4a583710a52084c67c83db25fa00f42cb970b23d1271611c82352dd526fe11c8235046e0e8c1d087912ad1269605d89a28a5b08cc11c8343068214b42688c609333185c04c82fa931b08e411a8a5292a7253c04f8930926b0a04743454f846608dc4a9452dadde08e41198d2906820d0c36c852c86ab40741c68ffe819326344d289bf13a6277432a854f047208d411b8713282e0c4449a89c50f321e2c3c980c903f607cc9e183a91332269c1aa83e913690d561e48239046a08dc3d98219203a3ffc7e5838f06a70e441a983552409274e11a823723792736372836e938b24d44c689a508f626fa47ad68311ea535a4e0c9c112960eb44ba49c187560edc4a749bd92ee26ec1d989a0936f086469d49b1875e5b624d4c37d25192696073866d189511be237911c85a73bb41698f72934708cc11b93e2933708cc11b82f505e6185c04c8d9285ef031417b4995818a598a4c8c5292aa5260e32582fa817302e4b31496b846608dc32582f492af08e480c4943846a3f1249bc7ab0c3e1d5246cc1490681223636f9267261e14b243ec23904661acc1a147e9841e49f49144029834a00a23e9c239046e48822bfc7910f1258041d243498dda056c4008857120a0604ab3870d02520d222bdc59500720d3c3e9805a8aeb0e941d08611112515b638b871d0f490e262af838887f712e425990b487ef1bd42e443db8f5a53541ed412d8a4e14ac61d40d191b248ca016c21304222882014c239046e1cfc1d440238f664a0200dc029136e006c01184f509f20fdc068857f0ada15ec2ba8983128659044e68217005a24dc96589c12d1a21d443c88011a9a04a409789570172087407e8991111a062ca32402d805226dc00d802309f2250c10b964107ee15d42bd856d0afe260c068968d10ea20040c1806f0fd1006e01184f5139a21f4b20817707ee0344016801b07f604b438f89891cb2055cb7789b7042e49ec6a6412d825a25ac167923701a24faa4b1c33f2075256e96481fb22950fde1fb89de92a7190c17a492d8de23402456c2eb05410346068887d928613e401143f780460fdcab148418f6a59fa3f8c5f5053d1fa6b78896a8a87027c1528ede8a6f0cec231c3392391117e6578caa87f3222c91a43dd90fa0d6e972892483d7091c14b40d181a20df44b5812d825a008a0b0c3c5031e370a096c5f51259035637b836c81a326dc014c7bd0047058422f812d13c603444e689a92e46590462689d901aa24dc10a971906b626dc3dc802303d60dec1f4899b03de55aa011c35b004604b44d4845f005215ec4ab9717250e4a8a1adc0d5126e5c640b0821508be31344ec812d13521cd4b2089e32e4603444e687b1070207ac4ab95c313360d6c9e441eb8a9607aa06ac45f189a27642a581612c825c8c09689a901a227344f1857f0ada15ec2ba92cb23ee27044ab820f025e063c1fc8381272203544c887b107ba1fc44c143f992c6117a0b0c45f13c603442bf856d0af615d41fb8c4d02c24b2caae89cd1286255c4ec84630a86063c10984270f62172c29b85f313be5c6c1fc86170c96260c32dc3b72cf50fe62bf856d0af615d41fc92bf08a6260c04c83b71a6d14de0b083f71286109c2e5845f0a864b2caae89570426278c3f4857f0ada15ec2ba896b18de0dfc31f91152e06513225fd3672ad5058609689a902c2117c2a281992a42250a0b0c45f189a03440b089cd08c7255c29389d882c3117c62689e3268e5c8c3f48943126e) (ReplayFast.packedGroup 6 0x1e7c2a8855508961114ac78ce1196d30d62a98551186a30ec2428c2a99f3148c0fb81ff03a21e543c6876f0ee233e42a9871f029213ea68ac47b1829340610481f7020933e63ca878d02521af43b74cef8366374a4e1c05500ae270a65ac6b10b0532be2c4858d1a3932aea738d9a8a2b144428a48f586fe174447a494b9ad6252a48cd4c314820ebc5214917aada097cad282490496117c4bd89c88a07246443789171166140a2bfc6f12aed12462bf960706d61e1c2484ca78c5e18ec2c14c9b8c6619144dc4c7988f6309a4d0c6d70d96160a320c7b70c8226843464c6f8d32163c3a685ff0d8a23dc89781071a89319e0bd8d20989b165425b874b0f9a10123e8c3f50fa1312e399953892e708e411a897314a624f260fc43508a930462cd864c80bf018c02f4a7b8bd217842c14a3f8a525b0a4f5c1a50e7e57024f4c1a50e7e4fe425183a493cf025430982c893cb086c58e81cc93c7094c90685bd2d6d2786072802e92f34e8c4bc46358c6a0aec714858293bf555c78b49dd88f62812000c001001604da4edc045051651ac47f49d9a932103a2bbc5770b7a16ec033802e8bb74fe422488968bb3132490145578bb6155c2ec45bf8b7e5b82237c46f1259006e00d91d893af006c9d749d580364c824e9c01b27b51b2600d86c8939b006c9b54635803618d24e4c01b2769270600d8c9a937f006c4e4473b80361cea216c01b085914d600d853483c7006c0f149bd80364d024ddc01b2dd126e600d96f2936b006cb7d49b380364b7a4d8c01b2d7902d600d80b4935f006c9fe49ad8036541a4d5c01b2ac1269e00d94e4934b006ca7149a3803659a24d0c01b2185267e00d8c10933b006cb18499b803657924ccc01b1a79265e00d8dd6932b006c9c3499380364fda4c8c01b2815261600d93d0827b006c09e41438036050a4c1c01b232525ee00d91ea82a3006c0a8497980364a224bac01b268902a600d80a892e3006c8c5496f803629ea4b6c01b2335245600d891492d7006c8e149658036469a4b0c01b226d257e00d912092b3006c88f49578036448a017c01b005d160e00d8582907f20fc8cc449d8ba212724aac5912319254e2a095fc92a337a427d405980b2114a4a7c51d1909252e68f8d15050e33ba4a4c7930d1d251e11c82352481251610c83e092871eb44d849418776264249fc7ad271524ee01f83fe8b030a14a4b43538b020d4a199c2d506650b4e2c082d292730114b1944eb8b8613aa499c6ab194d24c66338ce6925f1cccaca48d9807a3462446c5951b0d21f62cc8c788eab1efc8c0454f8b1a5c82296c2192d19117e0b58c1e80f3067c03c44438cca110a1fac0031aed0f6e00d82ff019248e2008c54b00210e461ea8a3e871f083c94943538df658a2199c59322550bde3518cb485a71bec19942a981ca593a0acc7b129f102e6938954280b3116429d84448057117c7a98f69050a397a014d5d31ee5009e1698ffe8033032411b8059004e4ccc4468019005202e44bf80590052269400c4029803200a49338233046e00ac0ac42a7a08e4114255903c82b301644ab82a7004e03241e58239046a08dc497898512ee033432b82190f664a3c7fc8fc51abe21c41c783910fa20d4c4698159139a25ca153c02700b2032411b9332804f016411c823700524884064823305ee24c41fa897507b626ac01389a1129243fc4d18ff90432185c22582a9054e34ec81e888f20810f6e11c8237005248841ed42f7803208e411b8029244208cc05d82f7130625d217bc0190176268c02cc01900b202ec02c801900521514953940284530374416405980b214b43aa88d912660eac17b854b0326153c10c80c9019a0f2c11c823512ba08a443e893d130e1ec41c083e110f207b40ad815d12e637a44bc42f78a5a24cc1d5805900521edc00c82f70c7e467c4bd4933804e26d246cc027126623642968239046e344246cc019047208cc49c88d9127d24e611c823506ee0e0c4c996eb137124ce02c852d0756223600c82f712fd1d56013852d00520164119823712660eac713892e8a5b08e411b8029244201641edc23307b625d431f90fe87cf3b7c1688ecc87b700640d48239046e00a491082330c820f6c17d4059803200a493389b5003208e411b802924420324119823507ce0164114887d128a24ec49c89e9135a085432b83ab130e253cb46899d068637a436f84fa80b30f9c02c8019047208dc01492210a5a257c4b783ab0daa5c544ae43e780b208e411b8029244252ec296896d07ce257a296c233046a48fa1f3c01907560f9c2e8899512b90f9e11c823720460e348024059847200a411980590daa0d0a02cc23904660d0c4da86b304521d542e580588453006411c823311b101664f0870f07022502015c2f50c9600a200cc0190052192c79b8019803225fa013c029047208cc1a1888d0681006600c8239046e00a491080c9054a269a00cc029004e006402c82290f724cfc1f383f5018e252c014802b046e00647fc8edf036a06bc8018f1b0a7e055a114c059047208dc014922107ea08a44bb43f592d600a202cc239046e00a491080590a5a0fd44d0452d859e08e411b80292442009c00c852d018e254c76f4059846e01641d88ff88a5b4cfc01440598a5a00a402c83ab267e2542296c2cf004e006406389550762268a1fac2cf0472))) (q (ReplayFast.packedGroup 6 0x359c10480430022001c6754209802236242c586bd095233ac62e80070f0608246f881a90d7a154427b86df29c108260088d890b16082435e852309aa539c3cfc0111b1231a46418c650e1209723c1c0112d6d08260088d892d6e0a2435e84a904124fec6d642098022321c6b340118d7a004426882091bfe13146f58dad095231c43c18cfb0ed61d3c6e347838d7a00440a984d10412148c3ca878d03ee07fc19c83e90ede371c1d2963e8ed700dc145878284131af427b876b04fa1fcc6ac86bd002208143c681f70f3613d4675820906da311a3b5c7f31ab21af400884d118ea12a43b58d1d1906082401c8d2f07fe21fc414805b069e459a3b5c7f30d7a004426284a90b2a1dac1048d0d18ae243c44288ed2cca1d3c67a42098b7a08d435e84c509a21e7c3ca8209040a1e6c2cf804b052a0ce48dc836b0d6244c42c182b706291dae2ca86bd00221314254876b18b634ac487888511da59943a78d268ed716543f98d5918ea1af42548c450ed6315c01c890f27f63edc43f837b2db531166ac86bd0022131463a8c450e9e165435e84a9067231ac63d8c652cca0d3c47b8c8d820e3282635c5950d7a12a4487857b110a59bc6cf4c459ab2004463a83391b3215ec63547f38d7a12a42cc92eb1ab20a2c63140119ace081435e8523191a135463a81f7031231440088cba8aab0dec1bc947e8023539c24186bd095215442aa87f3188a37046cb859522b61a64486924510fe22244428c4d192e041c4768dbf089636cc0088cdd1b611fcea7386bd0952154c2a887f30212043c2538c651b4a1a4c0bd859522b637c444281a911da54dca7047f39a42331435e84a90fe621fc09b915b02f6320a690c6bd095231946d28cef82f6537a662c1070d7a12a46778699198a37f2677c6bd0952320c0bd94f4998b16548ad94df110a0deca414c8d991a3146662804300723142662ccc9006a31c2646c6bd0a4607dc0ff8c8d1b5a33240e88dc7036613dc638817b148d32366628c8c99830b546874c8d8a4607dc0ff81d10f1a0fa438f86bd098612a42a886df068233bca708c8d1a7e4bb464c8889059e1fec6608d211b6e523c6d44d2184fa247c0bd838306462b246354cc199820a2c6284cef89ee1af2310c6bd0952188409a811119dd331635e84a907fe1af43ca81ff0dbe225419d852303ee07fc0e8878d07d222243fd86bd09863484692963f1989349635e84c3095233fc09b813902f606cc6354d218d7a12a46608da919fe332e0d98cf898eb109435e84a91b5e377c69084d10986332c7018043022231d471884251996010c98386bc98eb10940bd8c749a4310946ef8daf0d7a12a42918e0d0b2a348426a8ccb29ce456c6ce887f110a043c34c810711da537c6fe837b0d8534862ca84250d7a12a42628e031a42100c44288ed2cca1d3c6e44d21884a00e463a4d198b7a5ad2654c2df1951340606291ae9963010c6f84c8d8d7a12a42918cb119f63434646811119f3010ca664ced807a509a66fc0f3113132de2cb92ea950b0514017476b8d2e1a643b58d0c91f31af429184d48ed7539c67646bd8d7a5adc1298d891ab20a1c67c876b18ba0a723b5ca850ed623e42a986d509f51af635e876b186a0cfc6b3921d19d520262f285828f470dfca4346bd8d7a094c3cd820506da20243b588f90f1a07dc1f48bff1ab20dfc1b886d5178d1af635e8c5b04fa1dac2ce88f90a461e543c68cb7266a487a35ec76b11f21b5413e876b0b3a1e8c3ca82050f1a1e6c68c833f067a0dac66f89e3243e09e413a801d11f218fc35e85231a024d249c4845899bf34941458cde9a3330d43b54cf990122cfa66ac6cf0b0532de3b586d511f120263ca88f90f1a148c4048770990f3624b5b884d8b024552404c76b29a221346f588f90ed653444268dd30c961af4291878d03ee07fc25c880919a9213625784ab11f2192c35e85230f1a07dc0ff8dc7199220261f4953d2cd51dae47c85230f2a1e342a985510aaa1dac42696e3004a128465b88091a6e38ca404c4ad101123e635e88f9190e30aa47cc551025a23e42928afc91f315440968af6909b1af465b8cf91a3223e469085271099346670d84ad1a3123e622e88f9095a34de2558dfe9a333844a698d1891f323e425b8d1929a637aa47cce3311f23832690c55515d533e667c8e1d29a6387c68cc4bb197533e62568e1e996f148c3ca878d190e1dbc6154c878d7a2bb42a88529184931e602995ca9877033c32a861f23f530d610281f70e3e30660c49212901312dc6f546bd8d7a07fc29181f703a6031460c8c351012373261ac5530aa22e045c2848516f1202667c8c19186a1e541dc83b3101213fc2928d3b17d253b451948098f1a15444044c198d7a148c0fb81ff03a2534c70e46bd99f2148c0fb81ff03a2534c09481d3018a1e3460c8dd318761af45bc8d37185530ee3c68551170a30ec1dc88088d7b15542928c21171631e4708845d1c0634646f584b70d7a38ca63cd4ed0896351c16c8e2c9833154c2a8855518f2306ca818c1898f333e40ff8523280630d40fb81d3015e07442a88d21184a28ac27f8c791a76112c6438cb69a7707fc29181f703a603145bc878d1b9634de1dc924317fd348661a81290aa2149425684ab146211ec61b8cb71bc6117468c8dff1bbe1af621286bc9a33148c2274cb78a46) (q (ReplayFast.packedGroup 6 0x2dc4ba8d87a232109a6c1c9b90e89360619583429afb1d8c52d4d5f8032357a6bbc58b288535aea3384269acf01542d894aa9ac3551c4cb4d4d8d0635326afc151074d35664d095709a9b00642ef859b0d0a1e942c14d49823200ba6a3d5d90b3e55fa6a0c74b0ea24132215c18f0e4e10aa69ec62b1a771cec6824d37879e0ca4533802e9a5f0cbc161802e9a575a6483c4d278a6a1472692c01f094d2ff604b802e8a331cec28c4bd58f121e643464aaf823a05d2541cbd515062aba5e1cbfd06e62f0a690cf7720060b548434d1d83f6451a686d2ef207123e632e88f8915751cc45587e09a0b183c2224d018ea2189a418c5ff106133fe39d851e99f717f41f9858f0d2e45c48b64cf5887a146a675c5ff046133960d08cdf833a00ba66ec16b024d333e0f992e299975314b2d4cc9827e052c1ed4cc58442036c1054cbf80de08541be92e10a59124619184909977481c304845297770afc0d0930906290826295820896372c6c1bf8bba995f018402e820a99570a3c97644c98992533a64ec4c72da5325e01c8cde99270a44545425d8b120972643c4bd25d922fe25e88bf23b644f2641c1bf041531ee63d8c831e9a12dc7a14c83895612b47a34c7b9e8a3d4263ac7350edd274e36889d2843f087c9264c71861a58ba635c59b122a5b0202fc593047d001e003805e8b7f001c2df456d800e15b2634c00726ed3196003937898c7001c9cd4c5d800e50e262dc00727d9315e00392f298a3001c649462b800e18aa623c007197d30660038d4883cf001c0f34a67800e5862353c0070d4d296e00397009387001c88149bf800e5c324c1c0071b1d25ae0038e3892c3001c9954929800e450240fc00713051fce003929c8f4b001c996479b800e45a23cac00712511d16003896a8d7b001c8a84553800e45622a8c007231d134e0038960891b001c89a442f800e1e92105c00704150d466da969e84131ea4acc4005801a00140514205800e08d43ae87630c6648342c141f78abe10ba008c03f23cd001e6318d59000e0a2c90e8de5000e3564145921d03ee37fc2cb82090022360c0798205089a3272104d25b2a92015c53342059ab2001c145921d006e07dc6ff85970486208447388250fca37ec10286bd1bc617f44508dc6840b37ec64e874508a507de0fb80111b06134c09482090022360c10285530aa212343b4871f0a8e596427d4209800e356414581f70022360c269855104121af40e585470e861e546c48c8706a237923cac0370aa6109438f84fb02ee48746e38dfb1bc6377c6f285fd05be117402b94f728fd08260038d59051607dc19e845329da48746a08dc71bf632746c08d9a83ef3564003828b243a001c6ac8cc9041205ec0fb478d81e646323a2d4ed1a82241c6f246bd802211246c14007800e33aa1a8c3510022360c638828f1192207c3e49429089a37ea310c69d0641175e2b585f68b0300dc99141ff806e4ffa0fbcd892d6e1af446440079ab2318c0fb80111b06546400381f7095200446c184c11afa359c0888cee800f001c6ca41f7840a07dc0ff8c1903fe001c0088d832a1e1e6c3ca83390d6231742cf804b04661e342a892130292151c3b686330c96160c2f291b883ff07fc19c878d0022360ca87879b000e1e543588723009608cc2a885f50bc246e44df85470396273422994ed05f107fe003879b0f1a1c8c2cf870504661e542fa8c510b0207fc3b6863314f647243f941ff8022360c0fb81ff0aa2151c68081cc8b03539c1a24007800e362419f820887d30dfc58040078b02172c0038c5d0c4236b40fb82050b9631740c48007199e296c14489c3006a00446c1874502f601d43ea8829238a0d3c1f4833b1b3d0fa666782890b96001c0bd89c3006a01d43ea8829238a0d3c3ed87f70022360c2a8811102660fa40d485870a8e1da419d8da287d305ec6678289138600d41a8878d03ee01d43ea87df1052238c8e285d706ea0fa454a4a5b8b96001c62e8c710c4307dc1028189199e0d440088d830e8a154c021858b0b02296c6348c7b050e12cc31084fa94b7010c0fb820503120d442a989c3051213ec38291ef11c21f74443807514b605ec2598db6988b33642c14c35821e33e247cc62f0d191fce34987f291bf06bc67c47f39ace479c6ca479f8a8213ea3c1c2e1286d1af68c183fc891b00446c1844d091918863828d048b0300442668d8287fb00dc02a828100e9082600882091b050a362c08a5a8413133461a40118022082426886bc802308240088c5d1b121af42548caf098a35641468cfb1a1a347434b831e851b356410486bd098a004462e8d89195e0d44254828d25d637fc6f587090d2e175c008820918ba362465786bd0952238446f888711da0ff4a1e8dfe84131fcc10480110c4223e4a738cbb1ab205ec6c4858b0f3e1e0a3f9c209197635640bd8c708c4335641048cbb02f631c43108d5900223624b5b8287041232ec0bd86bd0952162c9758c568c431af42618cbb067633fc35e84a91ace332c6b04209841232ec3f986bd0aa21b7c0a6815329c1082600887f32d6e362410482830b1a1af42549415285a209408487f919ca18823f9c0111b1208242c686bd0952148c6ac828d0fe604a48a984d525d632aa3f9ccbb002236241048d59051a1e6c3c687230b1a1af425492eb1bfe1c240a68aaa8413) (ReplayFast.packedGroup 6 0x47642c680372a6a359c7e248a3889640fc45190409f2b0c8c7c9c91f233d3d8e7b18f971f26228c7ca4e0b829e382a28dc5350a354a260fc809712bd322e01f8c8b12752cde1918574873b0e7409083368a3f1cfc28f4983966e0ddc5df4143935652c207fc0bb043a46a4a8692a701fe260c0a1401b8f7638ac00d85a10e454a1e52b8b3106e62c6258bcb2b06e62c5a940c32325a949f63d892bca4f70d449f5526b8b8e109a4d5c9ab2a19327e1c08c9ea4ab0074211451f8a3e14842609200a48b3f0c81b8f69050640aa921cff720623f0c81786012059125e24b868aa4730064364876ca44b2afc55a8375157144b601a8d66a0df08cc8fb4ee18ace15c4b018250850701142d882831aed359e1448d669d1b3b8416c8ef898cf159c2b986e298ab1114289845895d3024c29a8444892f17bc24b49e9806a319a24bc425092d228e22e848118aa48d224bcae920ca489457482cf1b8604048918f7b20f2179c2ee867101d6416c69f88811146120422e906f1d1a4a148fa92071b3a53ac224849713d13a361678dc30202448c4f390fe95d310945748e8c9d170e0c1be8ae695d30b3c08092250bce177474582cf02022ba46e191231ee619c4075912d1cbd2ba65748e8ca3d7431c6504e8d9b860b3c080912321fd3316662926095d30b3c08092250bce17745748e8b93ce3674a7591f5240e036caf98497249e13ea574c0eb0ce20b7c5748e8b207e410491c903c9d173a3474591eb1d1144b67b68f6f24723dc2574c101059e370c8918ae88c031804041845d225a35c28f5c45d273e34fa574cf7320860b7c83c4adf8b2a401a56ad1eb15be2b541d98ae8a4830f442c18f4512c2575a91cc45d1b61403eac38a94a01b40a47b482df20710b6e16d82e305ae403a16dd09f05b6403291bcb1f166e0dd45a95233a0923a1c1448fc4a4273fdc81c82d9205147c6772903905c640a26f7cdef2ce647c2906c013255d47667b590491d0e0a3c8ec51fd9ed641241478e86a3f716e438151f78442440c9114dc3a38a04049b392c30c5e17cc4a48dc3074e311497d8263245d370e08092c30be6471402482331c0a4a146e1829e95bf0eac1dc8adea3df246452551eb876e0ef41d88be0a3d31edc3b651df9a620b646c551db9de60b8c84551d99ed64124743903f0b1a00dc8fe51c79ed63f14743968f207947162f982a0a38734c41688ce6a3833da41688ff687cf3dcc1688ffe85bb4f8c1f382dd05ae3d828d3c6ad0685467e8148ee505ba3da28cdc62d0c7225948664927924e3dac77382e12095465e7b49193a43a40aa33ec7b70cf9078e3db863903c5463e2c5858720b546360218f0ea31708544fd51838c0e20b28b8cf4506d545a67a292d490b7056c42d92f6a2cf4f048a35159842e59428a9c4bd29bd454630a8582a29707d41018188a283024416551378b3643d289acb250e522d3a895d24f01b2035c8818ccea247167c8d7512192c20d1a88fc7af0e210ea61d487391ebd44562de89c2a207052c4cd50fd861a0a5a0a1c0d7028543de380899c866b0cd40174d698e721cf44e04551879e10bc2a88d68a1db1e4487650f598ca1932876c6151e8943aea2884d48d131edc344457d8c8a18cc7a2456f8afa15bc32650e98d4e4802873c439105925263c38948a1cb32bc13950e193c6270a247c6ed091d4376a3181f32b2215c44e150cd9e8a10ba865c9a10e45430e1e98313062a01747f7509180ba09e2805c0b31b653fd637b88409e13198c17f80c907a61eec4dc842e9dab3b549768f089fe70dcc58f4fef93c609e27f5d59d04f13fa61088a049fcb0bfc064826d295a329a7f0c4b918f53f3e63d84bd16cd35a639c85828dfb35a437e85829bc7378c6094e31977238c46054fbf8d62125624a849b09f53eee36495709ebf1cf42c14f518af232ea7a6c50b29d51fce3f992009e9758ec27d4f49a40e113a7a3d3e729d52fde5fb84529e8b1bfc37d85829e871cec7a0c5350a3d3cde273923c8c1f183c2174f119c460c4a785c6090b0539667c38f8d09723c4271cc12707b538ce04895109c630dec54a4e2f877a2a6a664c1f3040233240c44e2d8cce25ec713d5eb05952e4e0fa8207020903a604680e894ef2e4c1b98a769c3f00e42c591fc9c3b1eec4d08e1b93721c8a708c185030e082a706c3e307ca07cc98f4e0b8282264a50dca1b0766289212ec70904b9380e27484269bff4a9ca324dfd874e1cf46224dfb9b7e1e444204df1811237ae2ba82c49bd3021c063415182a254426f2c0190f6e26c43b64de3977e0dec54d4ddf97be0ecc6094dd783f607cc4da81cc9ba7168ca824dcd897233e26e5d107150537261298d1f12c20d8463285829b8f01246e1c0ab0896109ca33899d0f321c046e0c229247936fe36a8db78f6a1db26dac2c1188b00641258c449b6709e44de895f041536c62c8939f121d36be0fd8dad83e607426d4c7910f0e1c8a0e1c1c90386082a6d2c01901b636944ea4da789de4ee26d1cda307720edc5794da58cc64a149b387a51c09368e60183bd15c1367e225847526ce573c05580b7084e019491e802f09c20ca40934d95811236549c44d9d8112184c8fa85db0889366e0f994889b3350fc1db83b9158127a60d2919713d1365e25992ec9b2b02243cd81c500c2207a6c7c6d10695362619a858292eb)))) (q (q (ReplayFast.packedGroup 6 0x642c1497584a625d22a6c54d27410c7e2ca831e913300e444c41618a9605826e2c3c91b893f3e0ce96f49f7f0edca5b4c5787a2315a7d2c3b527792616ade8984935b00644d64f81898651527b2cf1f20563da4aa2903a9ec711d4a9a4f33888e34ec4a74ea7864e0d02718c3831445382e8ae826d2b3d29ae5358ea6900706744014e01808653d26ffcf6f1ee23d4c7b986011ec119f600c867c8f471e8c5db83791801315662a84529bf3114c2228dc78a66116259bc6a5166d35961b595bd12bd351e6b28d4691a345c411a83668f871f0c4684d89895e3f8486f4b438546185255cc38115712cae5a18b2b070229526b2d00f06fa0e0c6054d4796622d341c08a569a273e24a0c90a299bb0cc4a3749b3ab7a26ca662cd131c612d9e1b98bc496532d0c7f88b2a9007006440183a682430484105418386fa24640c14b279a3e0a1462f4b1786560e8a560cb1714a922ae08988aa94ff0df41b88a7e94c71eec391498795ce0de45674977930e25da526cb2116260dd4593498393062a6a0c1c37d03062a4a51ecff314b9261eb3883bb075a2ca24bbcac12d662ae24aec329074124f66158be9075e2ffa401c2bb1b120e92389d46f19b2481a33ec96f22a1024604882cc8bbf2d9c7e7922718f5125e4ab84e100cd060e1d691ee8167588c53180b302b3578c110912a81674d0c059849703061c4c6628159154a3a9c2ef881b147a24f44c3838112ed056666285f30166125c0ac8b0312ba331433e818282b3125c0598a4d0e262c2c9a18b05042e33142e5818302b605644848903100621540c0956702520c6c1a283410dbe448c5838dff25b62aca662d5d103051c4e79981838166125c58485f3092e02cc0c18cc516121a2c917826301b61c4cabf89d51c5625241308663250a040415093671c2a381444a89a306563efa662ce0103052f0618d932e8307060c2f98a62971b25bc2174b8394d22e241c08b6c83071a2c0c1823514c60a846e3810094c7125c0598b0883070a7c53193430166125c5828a4d161a2c2c5c68497268602cc5828381042e38ac33880eb1f860f8481b887510022414ae7836d16060e0410b815b2696060c0c086b72259298e05984970bde1eec3478d592976257237ec6fd085d28f61e887b723361a3233ec3d110361edc2ee919b0cf925ce5318a6492a7364c5c247779f023e9c7d28f65224a3e5a059c27d016628f43bb85bd1bea2e0a3bbc27d016628f43bb89312686254c0bb84972c3e2d741a68973044204049278ccf2b9e4b3c53380471a920d9a5c1c2531a3e08849b38cc48ee31edc3b8436f87a21a143178ca71e8a25841b749359ed624d47e24b378d46049a562cb8316d928f60599251259209f494e48598cc617023bbd123237254340259222816721643bb95af0eee198c08095cf26ce125c4a980b304fa28f411a95e9017654d4009801f1a8e56244b78327158a13bc6fb8157281d2b163c986632b760e9c5e04a3d8f320db24bfc5e70b051dde9a18a3d03b602cc4a98df904fa351c08080ab016e125c4bf8ac50bba179c05d9367166e4a14135802f0eee113c2128cdd19e31334b434cdd89f6151c24c8df6999b13042678cdc966f28f405989531bf209f46a38101016e125c4bf8ac50bce02ec9b392af003e09f4a9a868d199a2cdc5e04ccd89de37dc0ab92dd06952f0627d84a92c7e333251ec0b312a637e413e8d470202125c4bf85dd0bce02ec2e583d10ce203ac3428ca708961bec52d86a7084a15446fb8e0509f60d2c254812914d62db451e8d64958b177408080b70156573c67884252c56329c0178bd5064a0dba3bbd1f50eee481a51ecac9147a2f045624ccd999a3daa6fcc27d0d1604045de895325fe125c53593ea9acb3d8c666cc99207932ce7f38a6492a71eec2f7868f0cc21a2c13e84f102022ef4659923e81674d0c059849716d902ce059849714c2254c3db827d0bce5764b0f8d651999254e3db827d1bf2333496448598c7e19f2059c0b3092e2e0c5309028816709f442c92bf12a609f496485e72bb2006410e84fb084a040408280b313264dc43718e0aa59309f4345923f0b46576295fc21d259e352c1394e0b8032382c1a548598f76125c53085ef1c021a3c278866110b129861be837114c14a8e10983e096c30ed45b0529daa6a109a040c3ad01014a4e39a91e8a4df1ccc217485996aa2e045ad8b7704aa21649f84a6394da0ebc5314b83ab162e2a562cac507762e0a8e3c141029e00ba5c6c7b10f5a2e3251ed67714793f9e53683bb147939de731945f1d5109fe13f828b050a3d5a13fce6304fe39da757d1c71d5e0a147f351c785220a1c73b4dc3829604fc0174b5daaf22dc41b88b5c9b4b1644889862494d736945b8837d14d536961bf838314c9188e31182449abf2c1452683731605216642c926e9ab3197432f8d5893c7094c13a89759a3e278a24bc2cf1b86351c24b48a397b20ec45704497892e18fc24b897526ce1a142cd8101268617746d292fb1abe4a3424b810112ea166c34285dd1b4a4bec6e1867101d63fe482188a31d0e3daca9a91c705023f128e0c91f238147667fc90431f8a40fc300904092eb040424b8dc3059e25249b391d90c124bec69a8089245e25d41d251d9a6ce252408093431b8619c407592852a160e9c8ec928d81762b528eccf6b1d0e) (q (ReplayFast.packedGroup 6 0x42de10889f2987314a461c4ca5994a42da782d0a3243a3e2276dd0a7243a3e32724cf85243a425a455d02b1aaa3a147e190311dca3fdc1f786a712c200e402a91e5206622ac80b428d9e063c1476d828d1c912a6ea3e8a9b07662a22718d25f20552cae59592e7153e0e0c600449f8d4e127a4faca5b189127c64f8837d1c6127c64f8837f13e9539e33192daa9cb504c5ea94e3a56e51b2a45c34329160d2aa6fce89050a3f1a15ec08b057a1852a6cc51928d1535e03289b2a9ab030c02654d38cc62722a68c37f17fd533621a8546a3df2b2c5ca83ad172d304e1b083409527425ca1b8f84923324648f78a9b075a2a4a580cb0118254d8e02596a496bb007ca344a3d96ba3e3a0ffc59303fd260e4c193631479530e4b7868ca97719840599725271127fe4ff8a06a96f0a448ed54b588ee039495754ab9ee63a3c1459030a94719d42ab5499846e5172a4bc96b0b0552467a2836c9dbb19b476e45519e8a154276ec0e7063127b64f68a070702280a746ce8d1c87390c14882851db9523e9768e5ea90f47948184dd18b7a374263dcc7b2055520e671891ea8fb0ee41d58a92a8d710bc2df8702a8d300740d38caea8cb3d141b45463a0b640f41718ee8a8bb1c6c365945d0d7a25ac30689a0a8bb08dc3088a7aa89b575c89854439d2e397c1708e449ebb0a2c1428f5ca87f00e403854398b4a46ba729c0390086394aa16c59d0e2a1c6c36a90f4a85316742fb542794f63c0630686110d793a3677f8e4705123b6216dc2db1d1a3c02a0fc1fb0631505e08e8336950301bc10a87ec8d8f0de4540448d891a569a360c4c90a7658f22adc6c70ab61b027b1cf63247950565de834a947f187c3d58a3ea81f012c1284a8582aa2a12a05c5b10e91500e4cc8228a7ff14a451853fd81b656425f7c4cf17dd4fde4cc8470a7d70e8c1d282bf19bd2bfe4bb8aff27d6174460953f595da2ffc1d68be8a7df5a341f093d1aa5a30f2609d3d117be0ed460953e3ac8e337c1d05307a3ea11d2288c45908a614446824bd98af24c1a579d3e315e6300c1da8bd8a7db14fc22c53eb92ee2bfc2e88b00a7c72bcc1dd83ad17d54f6e86a945f1f51308661f8a3908f6308295ccbe925723092237cbb9180e30142378bda9f572b1c0c68b649f4f0c9c4bd4da3a8be3e9c2588faa96ff368c5bf8b6b07762b0a9e8cb0115cd4f263b1875d21994f1e3e08c6480d31054034512b83f244aa9e1c47524794ed69da9036a783247c91153bf8a6a14829deca612a76187c51e53b98cea3cba2accf170ab143b63cc90ec9a0319d46804ca3994613ea92fd4191ed10486021925e823b047409053b58cea40e29d9c37717ad4b7e97592de9c43113c23b93829b130f44a344c7ba5da3da22efce211fed12ee2ef8c7b097636229d7d49b07320bca9d0c5a118ca1d7432643f784da0fda9cfcf2309563ca2807d00f1fed4e6e7b5941920794e463da8722a2e740ac7b4902d1f8645cc69f526f8f7249ba9c5d54714b5183e305860e9af735ec222450b8a165a8a995c2cf2655142e28591c8a70f142c25052e1a5c2010c01f8ec89fdf472453f49bf937e3fba3a2c0190e894de6239847127ce07cc1009642a6ef1ed470d536b8f6a1dba866c3d121992ff64de8bfca6c70df41b88a86912322448c35355a8ba4f9a86dd0d3095a436a96ec81b18b549a693489b2947b28f44c1524f8732528c19b4f51856e493a6afc6110ad931de37b898494c329846af4c0f8ae215a47a84b3389f645746f08df694b3303c52c92dd1665303e63b8c0ea6972aac1bb8bd08e27093c3895347a0724d1681893438cea40da9a0d20705f1299619c933305f129865308b5906ee2992695cd2b25bd4cce999946ea66b1e4c3588998a577413479084bd207945ce8b992baa6673164a75532d8af215c465d532b93ce3ed27a6c4531e9a11622ebc5730bad2b061d78b2494ff29fc5605323a0764c8678f84bd20554c7ea1186c30d2e407a7e6cf191f8e12cc7e65311a0563c7c259903294ff2a7c53f8377176d33b6017832d139900466768ecd1efa00447b64ceda8be3ba4676905c95e72b5c57983af15c14c260fa81cca60f15ac32652f39b322c2245fc8bf20852f8e23d8be2a5df13343688bcb97961142975d2eb1695322e0d78c8aa5d7277459c52e5933211da971c97b062d4b86774803b1e454b7e7b9945f20a522fe7768f27035e22fa96ec38116a14b6e9e38994a5973dac90e903ca59312c47ba52bf9ed6517c81e52858e8225d245fd053203a41ec45f8f26a50737fca2f904f20a23f1c82986011ff5494625191c8a49f09b42c1522f94d6488a913cf451365488e815945f1ed1466e1bf93d495bb174456e40b9aa6a171c05c51718b1654742014d598f761a3c00c8d58a2a30c8c1d1512d8f7e5932895c1f103993656a318d949a5f08dc69742058c8a08122c0c28f0b0127a625a89e88a0714942814161842605824eac01913a9437618590dc9ac31a0c6b048bf808622fa660c5931981437e3d8934a9393505c4e4500f807e53f24d2c7011349264600c899092db00644b64b27964e355258bc739162d374e17595f099eb0bb46e941a3834633d25ddc0df17753fce0b3965898eb1ee463a4ca78032329a275c47b25050e76356839c80c7018c27540798e6e01e27f8c019005d3f9e31c862d1fc3) (ReplayFast.packedGroup 6 0x226c29d844709422294b0a8c67053e47245944a25a2420dbc2268a24930f261c9124b298f462ca2721c01d2a21147e0d28c590652147a51ed0a3096242b22a8c52b15790a0e1b792d706de078c00c868b0c7618bc4f8836f053e078ca098551144a28f414193632d4a333c00a9147107a390c8b5428386de0a7c0f194130aa202cc338923f237a3b5c7748ef305063b324c3c98706fe0dc456951a783f60e82562d1a7158946f651e89ff013e48928d3d1a7181a0ef457151a787720edc57e516ba82638aca714551a2420dbc14f8bbd03c6504c7238e2b256e51b42a8516797fe2f141ba8c28959b0dd456650118bfe17f4808512186de1a2a827d41303c5376e50e8ddb0b053f1e81c902b1ed21e0c7724eff9dfe2efa7c7d4510e7e596a2bbc1270aed35c67e3805b209d26b65b68b8906ea2d6a1b7c5f306dd1f6626784588e27001c105808d005d19063db89ad0d19184e773904307d303cc743436f8c82190c0f183e90c822efc1b7824d0e26053409f94d30c251c4e0f183e90c82114c0ed801906de2c7466791470e260be2320c36f0b3e078ca0783e90c821f64342868322964b9c3f1c5dd194d1f660f19413199e451c5ea92b708a6279c6f78a3c8c830fa41b787d90c860fa40f18bbf0c8233248a3464186de0fa43ec81e30fc60534309c2f90672006432081db08a6116404a861328de58840d285468fc7076c0f18ccf163a006417c84530e270934389809513ae16ec4ac80668fb3521c2cf81e302ee0944a0780150062333c8a3902b1d0a3f0c772805512aa50fc81c87d92e261f8c7fb902905ae51ca1f4c36f03c6504c00c9123177a0bac16786411f1e076c8908eff1ae251b41f482bc9dff052477f5121874e0e8c19c8b1c9f1f006495b86fb0b7202d45ea49f19e8a4ada1b7c1e3052e0dbc32182cf00565394911436f852e00ac0f19413016600642ee85e713e2061c0c28149027e052ca6991971c462edc7c7868306de51b27c7d41317aa114c95b932b1f1d27c62ee829703c613dc8a589f10056459a4f8c6830d0a329c4f89120a2cf53948cb4c7f92ee2bcc580837f06f231fa8a6c0910a4144b61e790e9112d446e6f683a103f615da5dfc14913c90fa658083e906f2261ca638bbea20354943134eff817e02b4717c9592411388e6b1921d19cd32ee00b950898031164a66845297d703040578958978f06145dbca672711280e5db8a0314852ede1db8e2e93d31c242c489e897570dec5d54b9f89ce51aa5afcb9f054a2faa544c44324a927c63418a5b1fce27d24f6c9f113d929b65e383731801292e1bd8381176d16c68158f690ea650da2a8c6712489078e0f185511ab116062d88580941329b45af8b7288171eb420546ad8d5a29a2501c3b914952806500837d06ee2eaa500ca8906e229e23d2ca0914060ebc50046ad96da0dcc5ad45518bde078a210d04d20961d2c82342bd9f8a0a14743417182e21082146d1a72915078e0f186430d16078c3d2801919c617cc48f828d0bba179c34186850c6202d49208f45219a1ab48b3428d99c6078c3d28019123e17742f381db17aa0da4193896f0b06247c1b48327051a32ec17c428d923e0db40b782bd018626120f1c5511c46338c77f829f0f4a247c53580b3003238ac1b6836904020c9c191914703c64c0c14f891f2aaa13ec254916b1c8636644f690431d0e03cc1464eff8aa20a7c3d28ce3123e555427d8e23053e391c5de8a6b123e0064715836d06d20c9c0f18efe99573a3c7b990771956414a77fccf11dfe054cabd4eff9b324b2a711c68b0aa317cc2a84acf9d9203cc7934551959e1a142cd86830f4a17746718019123e3bfc00c86090aa2388a77fd1bd0c5e4902567c7a50be6179c5ea8acf22363bfc8968251002a44046f74d89879a3622896cbd51dfe114c99587551a8d446e5ea87a50056094400a91011bde338c5355101a9060db41b48201064638fa567c7a517aa46bc0158eff159e43fa77fca6b225a544a757d0531a3b48747b94acf9a8e1efc3aa930c92033b947fb82d720511e9648086710f4a0a7c7398a25177a40ac7428fc3206e3da401b90a8944b39cc3388acf14492b9e90e8f688f4b240434186850bba329c21287a49157112c92147a58c862b9c3d28ee520523fdc16b88aa8f4b388c3d281fb0342451c41e4ae78c86112c9218e2325f634743d249018d163abc57382fd0b3e0be42ee842517aa076c22c8453012a184c90389011dfe13ec6fc84cd09824ec4358832b05993bfe9b88efe92031edc4808539229a376277fc4ef08a6184c04a845900323bfc88d96e523da10d401782cd03e6151c025924c9dff114c04a80191e9a13b41268956884303942104eaf95ce0b3c6b8c671084a40ac7428fc3207240a4818902d0072472c43f88830f8a239c6b88627205e1d44224903495cf2b9c059948723e2283a573c5f32246587c8cb4acfa0563f0c880903687230e445678a4306f62b9a721ce431d5e0b5c7274a25944a3bfa944c5ff2979458e8b184009f7b08049444efb877a0edc6f14e4f9c9e0a441428fbc9db305ec9fd4e4784fa2ef491f4a259c8e3bec01c8ed90b622892973c96114b60d12512ceff1aee3bea50dca1b077228928b5c36d03f255541b684fb03e245aa08ec345023a268a512ca250756287a1c4c401071235da92fc0c52b19))) (q (ReplayFast.packedGroup 6 0x18dc32582cf032a13ec0d480190f821e7467693dd1bae0bb419c915d123e22326ebc19509f60a3431b86490032192c3e0879d19da4f740a080c52222443c9f282f308a20254017841b00ce47742134ced818a0b3c00c84470a76375c176824d19da0ce48ae891f1f5933b6062929b22560d140cb965b09da106c20c8cec9baf031432482cf00320d2c1798f8f07a6375a7c7d1512446555448f428d832a006431b864909f6269412380c50c960d0c8f987c1051a1e7488890ab09da514c7c7959f2c1e1bf2146c647048e07040e38141029e13ec062864b0f820a5c31b8649134a091c1298d1f195e00bc17994ed05720a34870419589de56fc06281530896150426a8019032a14f48df8344a8333cc467c905c832b054cb668bd9032a07bc85fc34b068a168c67f91be9f2f42fc90e8f96a65750649cd81b5265555e62289577a3ea02544f393f92dc600bc20b93e6aadb1144ab4c6071821558e415907283a3112c65d9674832b07440ca819b094d1aee94a841303e61aeaab0c11509d942ae21282a0a14744348554f899f12517c851555f9ad60a7a7d6d02b1dca3fdc742903b1f5a40c272dd02b1dca40ec8148f1f035e12f467c4b7d9f7a0daa5bdd15d1b9255525bacb4d16320dec52b4ac38c1257549814a0d953e2c1c5618b7b141a2df403785d11cb52dae5068b7516d62dec85c89b6a37700d454584bd237644f2aaec7091f61555e09291c8861f0c3cac8554b84be5552aa2c5730df6575a689c3db12f60c5251ecd13147a42ca1aac3552085449681990291fee40bc8929016a12b1e243ce488da06a3fdc772903b205642544465543a53a48fa2bdc2850af554fe93d921f00553b0e7c28c99212d2b865688af106ea2b82758ceb11d8554f60b3953b9e8a269aa76c2b529d94df61bf83791429287e12383430696046423e95a7294e0bcc0f582a10bca160c1958c7112c127f69be825f05da0a5a4fbd66713ee287c1d689fc8cd310543348470832f065c04b446f88de2ffa3bac30d255d09ce88c877504e54f8e58b93e304e2160aa39c4752a6a51caa9cc9e12a6f2664416552fa0f61d3c83a552788e211cc02e96109dbf39f476f80f31ffd418674980f31de11dee8428e931eee1dec8304995932a09eaa92d07b20ea12b48394faf9d323e8eb6f907a9f43409c8419009224a41c243ecfaf10fa3e8c2c48fa0aa43005c19b551d86260c5c177929aaa33278423b55139e1e4874791550f9e4e41cca86c4b320a550667bb941920ad14d629a81e2a1cf00bc4f090e6aa17417464c8f7caa133c3c64c8f22a59b25b496694f2aa0f131ca2a5503879e24c44bb54fd81322e3aa7dce89286e397aa7cc1f91e65469e743903d0c2641347e495a2840f4fdc97291a7040e25aaa7bd46f26f1375e15a8dd715d553d6a1b8ce695d7053c4ab914a9503291c4fd8af915022baaa79c3db062130e661c8c40a9db098401754e5882e104c21c8a8509f53aceb958eb2a61b3a1c8248fc505124c32a71c977257d534e7609437299b415482e84ad20ad4f0e9e18426a98f5b1c257c4af2d9d4b7696e87670f3952f6af5935d0a8d520ea2f905ca8fb02b405f802e9b833704213547989624112a39c47308e20394af4541f89c2128aa05c4e124794f6e53a806f161d4dc68e48d089133184c44c532b9d9a5064774530da0923a1c81e940b1f8922661678ee720923a1c7fc903d00fa162c44c4e39862207ec1008e38a53707ec0f981cca50b0c4c4b683110f321e4c1ed81192cd949567b99077051e3a3a926c3db062949167bb943720ad49067bb9085051e3a4a860c2a9218109cea9a82730b82017423c522589de48f2904d4c51bda32128d3c019086a4b948d38740a3db11ec5fd51bd93e62a7423d8aa8a2370e840fc911aa343195c46b4fad8b2a3eb25d8cbb1085d278607089e0a333017423b516ba1aa50647d45163866248828a8d21f253923563c488d499ef1bb467b4f8389921ac27aacf831eaa0a24730514b838e07041054bb192ea19ba569cad317ae0ed45d850e38382053c871820aa28f104c27d50e3812e255a860d29b005d3ece4b5920a9f3b25943b741d383aa0064a679203033615cc2b586ab03a633fc97a81f523423e727d7c87d0b2e16348714fad80fa325a7cfcf97193242fa7ccd28504ed3b067608faf1f313b4676880f31f2d3e76353920289bf57e426f4f999f3a3e8a760cfb31f5a3e7a75acf9928be4302758cec11d6212b475a50cf8f12433a560cb4f15822cc2893d4c52cb60e8c1d086ab2aad436e2e8919895ef2bf42928af6a1a7006458b83a112f6507a465c0131195368e9ed8da321b5433e3c887990df93a861c68ea09f5f12dc2558faea12b00fca3c5015a02a4254867912521a5448657c89fb08f62baa3cec7910f321e7437e4edda7ce446476e504f9dba44643ba4ccb99965142789c5bf0b05328e7cc8f1303623b42524c37f1491289619192810f220e8a4f2c73d22a118e68ae84ef19450dbe8b1862485072bb404f8a2a83c71cec290416582ca13e40f1416583c600641418eff02c9073e5f5920882cb0594141836f03c6052490b89e5224218e4b53829f235d059614181e3029200640f182832412086c0b28b1d17d6073a0b2c28303c60524890904f144a0dbc0f184f7050648240b281632296086c58e8ccf224e) (q (ReplayFast.packedGroup 6 0x3ee41408e7c86c7112c167864905de109c90f9282832b021c013819506c60d2c23e8343245e0b747ca951086c706541a584cf098a05540a281d7810e0064917957905b9065604380270032192c31b86490f820d2c1a18119032a13ec23e879d06c6109c2eb95b3291a522c0eb8c6308824cc21b1d57d2aaa37dc705949a832b0d2c1a181190c961f043248637010e009c113801909de33c40aa819508a2109c2fb85d72b6616e4a46948b2a32075c6429383003a023c62841d1a3fa39220cac64b0f82192431b801907a20c8c19389cd08a2109c90f8fb3244e10f43a04087804e089c00c8195089a021c0e882470b4610cc12480d319760a34873839d09f6569c27084e909760d8c533439d884a13bc64a41d1a156021a0e3c3ab15ad021e0ca844b089a009c00c839d048e168c2198249010e11f40e381d086c734246ba41d1832a0e7412380270866113404384fb08fa37dc66284bb20523c7c66d9034810f06541ce8247004e10cc043844d0b460a3465d80d30492089c00c84ef09260d8c0ba8a670f1e1e5c3b78bd903a10d8e26284ef010e112c22683d114ce0d1485f871306c617942e4449389de06541ce8247004e10cc042808701a6113411384d50672124c6408c50892706541ce8247004e374c226844b084e0a541b491d911aa2b121cec195004e0e7450f8cbb2b4e0d2a1cec39d098a0d2a1cec4ef032a113401384d502aa0e749c480851bd2034c04c8227068615745db8c5106be0a5a1cec44b044e00643258637016253f43e08343150a109c0f585e5195e098413289cd073a549c3548bb0885b0344890428da7be571a0e3c4fb068a596c94b9451051a55520cac1950492168c12381c709f6009c21684510c0e193446a849309ca1384ae2842703820d12249c42d032a168c12384510c0e193446a93df0492071c27d8027044e00642208493083610642748ae912ca3ccc3b7808f0f1e082a249c5a3048e1144303864d11aa26941248617003213b40fc816d02ae55e425d91f916d6216c480442d832a09242d181c709f6009c21684e12b8a109c2f28295068a555465a442d804e071c0ca84470492168c27d80190926106c209841909ce14d42a3863316f6269419c93710859124e0e3844709f637dc249842d198a43bc684442d998a40c20cac027038e065427d801908a2181c1a58343119611f415082970b361794212842d134a09ec65a84ed2dca53e2701c3171e2207ec78b4cb599961824acf4a1584fa3aba0cac027038e287c27d827d2c4e0d2c09488cb05420a5c2e5859b0bca10941298d1f196a09ec66296e51c923c14a4393d5032a27ec4f9952d228a0edc50a4cb58e0218e44d28539278d287e00c864b0c6e19243e08a1e96f718cc32287611969216e0688390851b1c0431c8db9051914568738422838f216c12485a3048e13bc013822700322dec22886070c9a4f7c46a8515098a0ce40a29577249a380c2f281c69c07168c12386070c9a2354aaf82490032267421c8dd7992a109a28ac8d504920d1426a8125237e567c28a8517087a17943b789a3133a4414aaf4b7b8b46091c27780270032111c267853f068a5b343e08cf52b8e375c1918dc916f61094b1f91d89baf1f045ec96cd0e0643d4640ccc51aa92deeae396cd0032372414f485b895209f40139627044e00641a5834319e204a42628155028a11443038b7b2aee0b74150859b0bca10946088583052e4f7c19382532a32216c662819496f705140aa82f328e20254542829729da09949278cae90b73b547cf8f0522d606d41c8471389de0d1426a8125237e1abc28f833704ca0a361338f42838f259465a4027a3e6009a0cacb5b27aa216c8de4027851a065427d8019004e4f940e396a51b120d2c0a08b7b089602bc0df81c512ae00bc389883d083632bcaaa891f24852dee0e3828d004e4f94b52819509f648bc7c993e52d4a48bc16e957d2875071e01393e5051a065427d8019038e112c057895716f6168c6408713068a375c31988d50a7a596c276841b083200bc19685829baf168c5ec8cf515d6366c6894c818032065427d802727ca071c05790f712ae2dec22592fb19020d140a089a32abe106c6eb4c81838e4bec00c819509f6009c9f280af21ee255c1468b7b0b46112c04c855d190218cc46a81c12abd3206b668bd90f825b0487a8a3309ce0cdc00f8cc504f6490a5bdc09906960d0c0df81c502821574105802f00ba0a5a389c3d3003226d43cd41c7804e07540e383390b46443c146871315d64f7c9e6943b06292baeb668bd913a91c4e0ca84fb004e075419c915d051a06a45758ac30e2633144804aeb851a009c2d194ca8e272a9444641c7804e4444146819509f60d0c2288607038e191446a81c10541071e60882a08383179421295e6804f0a340ca84fb003211342a287c115d6335c6c484271c06104c27390f50b460d2c93d814f0282071c0e092df25d61c4c0134aeb8a8a1f041468bd92d9a1134223819509f6006457585a3049233d4ae38b7b19020504689955f084a375e14a8ced998a490a640ccf50b465b04519801909f61f04b6695c716f62f640d4834519960cdc08491c92832396c6148c81153d2bae00c834b068652340e381c115d60a5c15089c30b36265c5bd4aeb838e0504aa589b5066e438c15f8aea851b47cc14680c50c92) (ReplayFast.packedGroup 6 0x260c00c8dd123b24a1c59386a703c611ba467c01914f60bcc2fa87bd059e13c427c8721084a0d0c251832b064e4de431e89611d0200ac51e463d964e388a035c019088e11343de82cf09e213e4035863d084e0d2c17680b91f5a0d1412684a3176e3fba31ec64700d713e427895711b52111c22684270c7a11f42a3806b00962ebcaff406b86860b44290806b03f6233c9d7463d803213e4b78842709e236a4223844d0a461ef4167853b0c7a012c1768a3301722edc44c8fad130611bc943463d803218c4b789571059e49ec0a7814110b64b7a074c30b01d118c631e86310bde26e45314c51923201bc4fb4c3b85524baa61cd17906951496292846f94020ebc2374a3da5d64a1c51e4a8f92ee392473b8f97151e27b25fecfdd2cf114964c18a010a4a0ebc6034bef888e078c2a34a93a3fa2a4a5f1c41525c92f0e213953502c92ed60338bb4976f3ef406a4bb583aa443c0a08bfc976326f40934a8f9da203cca2f8f028eef1ddc7cb945f202927164e28a8e950308dc54041d783ae2f0a3e9c7ab0fa52ebe08b8bee87ef19ac1fb4b9980324b8a48bc019122d2dee16c8c6e96ef03949b04b6b879a49ba306c1fb21b90c3e306830e95fb08e46a44af9846e3c2a57bc21d20152b5e11a8db286930dec1a444978026125a4ecc3f113b1275e11b89d68037006c3454a8f8dee432a540ce2d2c2d10ae294842a94f308e469b4a779b6a37f250fc2391b91274e00c89d28fa711ec61d46358fa618d22a6c3c90a991d063da923887db3cf4a364079804e192c11187c109ee00641f6854700f227f47128741139a091c50ac3d305e60a5c15a8c7112c20d0a03cc02709ee192c1f68547088e088c3e086490c6e13cc00c824705e60a8485582970e262234129873b00f2347c50a8d6121d244b48a64a15a6f2549c1988c5887db0fb40134a1395ee2bb2329c32b27d519463288653119928365c58b850a522b1a505d3f708e60cb44f0479d8f3a124a4cac0d115d9254e1de9120911b166c404485b812e439a3d3cc3915f51e7689083bd18411d062f2829f04c6557a389c5e5084e171c14d46bb818a569a354cefb07211106a3c903c810f477421385c7010e44620ebc3811769055653b8b98812f105ca8c4087864e2732013c0872d5205542d18087004e33d404b8441177a075cb60864d0c0e0f941f1853503821e240f781f122424f5461092eb092645441d3890106da17220ebc019010e055467a8027012e11042d18bbd03ae1c4c35d82cf07ca1aa41f14713859e111c1f283e30a6a1aa60e0878903e244849ea8c2125d645441b68fad0b930af41c18379076a29e2220ccf50b46091c354864d092644849ea8c210c0e0ef4814904d0e124124212829523b107061f2929907c5025e0aa81c1177a025c2e4802706c711048218eed036a41d20ebc3e524c60f8a0e0c09702aa33d42d18087004e091c1f196cd03de07cc6fe8aeb208654bc5fa8b8b07620d8a04bc5c902aa33d42d18087004e11340eb8713012e5b349b1825119ae004c213842309de13848e48a0c812f111c226871319ea168c00c83e507c61e243c581ef03e207cc04b81c1062a45448188e8f1f960a145ba444188822af2389ccf503ae091c1f196cd03de37f438941d783ae410a389cac720862d941da8b8a8b93055467a85a3010e00642e486a9177a532c35dcbbd0b460934938915108a210e41f283e30f1607bc0f881f321820aa423b841300d213ec1968a8506891aa62d182470a6a181c32645c9888e14d61f283e30f165022249cb8707cf283c23d8b7686c72bf457c8acb23122b620e0c24d24d22614ace82711399065604f8a1682ab06540aa80872d52070466b927b25d63aba0e0c19502aa0b3c324953f25bd0656043801907ca0f8c1a5878b03e620b4a72847682ab021c013827d2d520f941f1878b03e642ac23b8a15224230840aa83bd2595055604396a906960d0c1f287a70f121e2c1f1820d03de07c40f990ab08ee2854013912118420554b66831b0c2e00645c384270b36304457595050c0e4c641f3845119fe02641b183b512a505569ea90ab02320c6c09480190c6e19244d384270b9617940e089cd052e13ec66c825302aa265400e8261293602640ca818d076a4cbc9ca81b6832b124c8a2819489272ebc5f18a1288832a0457d443da1aa48747d443e7958e04a42238cf109f6151c23e86bb107a2e1c8de8c21298a2de410795b106c72f8c50542d1898a507a0cac9f317c62a3a043c08705a206545de93631a8e40ac8148ee52076521c72d8f1f097a003464541d79dda0b5c7ff4195810e0b440ca8425004e0064917834b068649ec08c8eaf25d6104c20b84fb19e21314542815503ae5c949ef8d471b3240a2168c087059e0d8c5de82ed05a10d8e1678195084a021c00c834b0686046493d8363018602c4017841725bd0d8e0ca8425010e1924325834324f60b3c013836308a2006495f92df12ee0cac0344363832a1094043927b059e33c427d841325bd06560438027032a168c5de836326c6109c2fb8e7b19ae16e46c48c5b08a20344563839d27ce279c6a38900873b44846a3903086c7021c0ca82ed059e2ef4168cd471f590a068148ee5206a06d44464195810e009c00c819508960d8c213859b243e175c9fb8281271a0d2a140cdff250647641f382d125d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3c04880c301620d4c6629222812300644d087c10d4a0d04350869f05e612ecaf5949b012251bc00e81d3003226840f5827b215618e427d44bb88fa232ca53949b13ea581cb0881ea873b0a9c15080d485db035400882072de2319a0e8d245142604b4995411981aa0a9c10380110b421ef48f9822307c61b8c6338d3903e256741a088cb04f60a5a06ac0190022168406a81d10d9625ec32182070c6e0bb43de82a7059e49ec08c833d12b60e745cc89b529c504661ce82a70032004432182070c6e0bb493d81d10b420354365897b0f7a25b4a8e82ef056604621cec0190022190c103863705da074493589a083a3035400c80110c86081c31b82ed054e168416786e318ce34e4350834112460e740e894ad0292361c91f94e283a3081c00885a11a720744237d15d09f5074600885a10c860a9ca9f820701aa1b8c6338d3906820e743508923003218dc176891f03a225dc3d280c5290d0e768f9822307c6383446581f11fd5035600c80110c86081c31b80d505db0bb41b1c6cb14f50bb6633920a81ab0a9c31b8011059e006417687bd1342035419e836324d65baa06ac2a705da0e741538867059e4afc00c8637002226843de927b12ee0314895926b01a90e7616787bd06c7488c27c927b250d0bb615382070c8600442d086b3059e185c3718c671a7255141a08275247e0bb495f92231652247c91b90af029213cc3d58977130e31641dd8b2f166a2c5459696ff0dda140a176c2cf23e6088c1f1847d03de3364a4d844b0a6a4b7a153c011054e1b2c00c863714f6091c19d82ed073a0d8a216d03d1e4212e4823439d87325baa1b1c2a709f2091c15387bd003218dc00889a10b521b2c53d8705067e0cec176820706c610b4943839d2466393c8938a01071a3a0c1428fc0885b40ac81b8e730e923a121ceca7f1f9a5b24143928686c70a9c00882470d96006431b8a7b06760bb41cc42a7854e0bb400885a1040e190c1238c672416515419f824d05e20cec1b18e390733385c21343638b421b8c58b8c6724165154aa2827506c62ca448f8fcd2d922efc143811886c739cc688931116450a9e00885a1040e1b8c34f8643048e319c905945505e20cec176801923e6088c1f181c109f607bc0f8954504ea59745f78398840f004436884a90c861684167801909861344266820704fa091c1a090ab06c64f74061844b14160a9ca84939b248a06cc8904363848e1684179871315f1081e00886d10db2190c2d082cf0032081c178953f139a112c33492de840f13dc00884cd09a2130c36c86430b420b3c00c966108a24bbc23795b30b720d8c3e0820719ea51c41a0953f085e0e6c54742078db21f042dd96610da20064179833b040e03441ce436380221b6432184cd09ee598400c92ef09a21b442d083e303e62f8c216836288df114400882cf084e171c20a839908de0bcc93d94eb27f22a3a237c2ed067648246a38e7302310e6631b86430022168400c83e507c61e1c0f781f1129e5244908836325d64f548908c210b9239ca157c10f0d3509c61388984854f543cb484281aa0e049a0e9cc6728aa078a008c64b0c860042043c3a11bda337a035d15d22d213ea008c011004e13dc035407d9f424132035c07d19ea0d2c03e82ef19ea0044013822300d619241678019030e0614a9f8eff0686021c08c82b922060aa496f4119940a25dc309407d80fa004401384f3044601ac3248637059e00641a58345177a021c25189f123922ca47d6407d8022009c111806b0c9218dc16780190232074c5de833922d201f20e9c011004e01ac279814b003204640c28649059e54fc1798343167e02c404384a315fa30ec6d141198022009c279822300d605dc3248637059e0064223844d05e62efc19c854722d2531408c91dd0bae10942ec8fad234e31fc7d04119859e22647d68aff18fe423203ec3ed050101e683e84b1211101ae12386470022009c11182a1003218dc44685e509e601ac177807908a21f0414b82531a3e061c0c2807d023251bc88a8399068504661598a1480fb192431b89fd1e8a33741b5406b852e1924179844d01860314058844b0c8e094c68f8019030e0d0c58b899b027e128ca6c401189ea192c008864706962ef41a2806b09e2128c25d81d51329004600c863100d65bc438284f109f201f42f087190e4210944e6801105da2c5c5de804b0f7a0b3c7d6811908fa232cb1e82d314fe58fc1534119859e0bb45de8fad162e0ce402587bd0282444461789830232074c17f928714020d542378ff91dce40f430982ae88df0ebc5108a9520c23b7c037874f1d41046653f898300321ac4a9287930e6e54646e892eb0a4a0af2008c693084a0b3c1a1863d0232128c4b0832b0d760bcc2288011012a51bc7608da31d6231c49f3945f1eb24baa03ec0190c6201acb7884f909e211bc02582ed177a0ce46d483a32ae21ef41678019084e02e4b7588991f5a260ca97963f0352050442d92eb1402393ca6f8e8d00fa0e349ba90270b12408a237c4f10686128c03596f124f60b3ca698b3e80d7006416786370c92113403585e114f611bc1a582ed068a567c19385f50f7a13e47f78fac88df0064318863700d629ec32489b9088e113416788cf00960bb419c8447003211345be8b170bc217d429187bd09e213e43908425175e1b0435887931f5a) (q (ReplayFast.packedGroup 6 0x90a240c8dd09012f1e0c38bc69bff1bdc9c84bc782b22f1a6fec7e522e921ae119824f049a0ad41698f5086df16441b74835a7ae0e3441a886b078537b603f913f266e4c726eed27b2e4d37264bd962e8d1356dc3444db78f1257ba69bc0191a6d36d600882fc9b6707f49844da38eca1d7c36a896b0bed36666cc80c52e2a0cfc66f4d9b8eca1d7c52d94969b33192c9a64d9591a209e40b24d7587a2278c0b24d4d848e247a2c4c7f3041501e6a66858900f131ae81c8ee5201e40aa199c333198103be0f080ef03792f8e0a7804c8c5b1edc2ce875d0c5a1a0c6be949697bb19d41b74aeb89de22a24eac0af12bd25b60c79274921b0e6c2d18019281e0944009890d084e171c88c896d13aa38ac4a49607274e108ca058ddd2c96329a4ead1190b4600644ea833b1c2e18249e48cf493ab44642e38345064e2be44ea80b9199e13c4013496d8f321e4c336897b1b2a502c72e490d8b46503c1cd801907a648b42de890d18d6482ca16862b1f4e0d12486c39b0b4616f4a0783d30cc61a149738ca687370e6c78886630b46365400c897b0d9e1e4c3c5876f0a8a14fc301879927620f6c1e9890d00960ce494286b122820c3c708963c921b1d0c36783450d5e472468485f1a0a641ecab18eec892f40d478f8ee52056405c486903a8737125c02585a3003205941cd90d3068a5414367897b1c050e6e24b81650096168c2f88aeb06760cac4b6950507364dac0134aeb80320f4c575832b12f625b4304950518b614fc64d90cf09f52bae86983450ed254122f8cccf163a33645cc44978b46006496682bf0be21e643c5879312f6365418786cf06561dbc35893eb18b214fc1a28497299d17c62d192cd2d4a27245f185a3259a18244e4819d1e2e33d400f801927d635344a443db8b4600645de804907b635d4702860901121cd424a891b086611345408aea892b098413186530b050f6e0248bbd0b4600646ca8e1507b602cc219844d0be22bac1308263137a00bc6538141065a57ac70283150402332424a812695d727246cd831687b7168c6ca8e15009219345758bdd089a07cc1ed94890865365633195c69aeb5b2c22685a3003235d44bd86cf27bd362627793c29aeb012470a8315249a366c2194d699ad227126b0c37d07c103860f9820101c2440c0c44d4994b6386a69bc9bb1b6d0ac62ff82b0987702f461d4bcf82b202cc5e74d25aaea29a2153c2a7167d090614a8164807b00f41204cf18616365262ec23712b20b2c16483db18b9337e2a281d499bb519c8cc827a99b7487482c4cd3a43a4172467c1fb119d32d62b09170851f3b34722828f1de5322eae6905a990b2a14212918499031e249604c7185920b1430894b298df18441644c63a9e23dea61dc0dd2762318a43ec87d187631bc90e8f5700aa398a637cc3b297248747314c3b98763e42631c08926c9311e8fc8ac898773f7caa48ea897df1df4ad54be3804a0ca4a884929a256311c8958928976f1d2cb324bb182b229a23f9c4e50fe52e7e3a78d41211d2e4e843874d21112dcea7583a096c32d845b9403b806600ec7284b7d8b1e161c8464b2f9a4a108a596d2412d8e1812591c9271c660b7258bd0c51fc60a247554b0d80aa3a8a4d8c4a3068d25a67909045096640f2110d3071db905661108159020a573c06b80d920dd05660ac810104420414667936723462e4cae7804701ae036457e89b121ca00ac4b491f69617143c2274b05a13642842589096960708d4032802e959b2e2c2958ac695675254a8f8998951f1dcc910950087f7429c1fd8f3894df00644b2936a94c70edc1d58acc947b58b45714a15a12a13b2360c6c11d2d282e7438fc500aa40f47438cd32091248e89c892293fb163c53749359ed640f449a92ec93eb1d4c71849d1a87e00e4a4f49cd958654124dcd0eb068926c61b3836b0b8a49824cdc5950f9926563c887872741256e87692d492472c5c2c1477793a21ddc10a8a20919f080409389e0913314a45a44891841e42da433d0472112421c8108b7b2005200e15d82f48f4b26c4b5f477793a22a5207cc7ef01f11c4e62889768d8339f47438e9916f63a0a35ac89111fd1a9e8e18d5c8d3718cc44646499f92527231eca2123da302231cc3b9260118de00c802f1762031a302c60520ad18c6a478e888c0b4bb47bb45d98a8a4daa2e4cc651e25162625b84ab21050c4e93990910625154634b93e88a4b3a240798ee8891f2c145818ab3161a123c5854503864e329a269c605173e319225dc013003e025a1cecc210d723422176c2012a750a9e2a88b4e840f173435a40118c9600420f3c6c91372079a08cc97504f5035637b8b7c8123009440182cc8023004400c82a701aa024408c89cd0d4a0d04103814b027e07ac13094ed005e02c4179420785da0a9c008801901aa024408c89cd0d4a1a8434f86a30c6e26844fe83d304fa081c32185a1059e1f04217866d21fa0bcc22680c5089614643bb8cc5224234240968eda85db0a9c008801901aa024408c89cd0d3e1a8c31b89a1040e0f8c0f881d189f642ac27641198bca098c14c409181aa09f41538637040e190c00885a1059e006408c80912de207ac77f86e318ce094c34f94ad1a3e09eca33805d0f82134cb3e8b770a8e112c0e84091873a004400c82ed139a18dc4d0811901aa0a9c10386430b42) (ReplayFast.packedGroup 6 0x75e10a81d70fa635bc6f196f716191b06057802e86ab32bcafb8c1d139101f6123807c8553411c810838d200508c62c88460829b072c3b9407d8552011c00c82eb049e0ce403e8355018a053411890291d0a1b1c38942a9808e0064175824f067201f41aa80c5029a08c419f878f05e20aa436086c7123225dc628837d1d0639f41c68be08d8f0bc419f833900fa011c6db80b11ac91b0606282cf0d82011c04c8f3b02ae232c22f8c77243e252a360d04d2096163c80c86991ff212a445d86c48553011c00c82eb049e0ce403e8355018a0534118834d067e0bc43a186c10e0a1bdc6b2847d09520aa42549019209641342c79423226640f2360c743008e0064175824f067201f41aa80c5029a08c43c78a5908821b044bb8aff18a23a52360c0190f1e093c19c807d08820bc44314441a43e31cca3243a395722afa1aad13927c633f2118c23107c615c40f888d080fb0ce40a6833f05d60bc403e91f30f7a5aa4afd835516ea0e8c1dfc3830d8d0e8e555837714322b4c925437986f2297458f837b16a50de61bc93b315610de61c18379150d0d56814903b207234443a68bf480fb031419c824f029a0cfc3c782eb05e20b3c1aa877308925a0403e83bf074640a21dfc24f05e20cfc175878f029a0ce406283550e5a247a1d1cff72072405c815903309622dea1aac04706aa260c8148e8520763fdc81c901716f612a40ab811712ba1c4a1aac019008e02641aa808712460e8c00f911b1b52247c92c894a86ab0b3c1aa84492d0201f41df9125099e29fa1dfcb010e9a11021aac04706aa12a4b1e807886ab1b044338d410e26412a154c97718a21b02118c3e503820ce43c495d6829b0ce4111833f0f1e0bac17882cf0032011c118859f0292053409f84f9243e175c2fb8a530b52446c2dd84f324060efc5948987016225646e182a900f2112403e8b01106247641d6863d06a920c652682bd29be1654258874d200220c483543bf9a222a3a118c4f9067e026417882eb0f1e088c4a582cf00320534127895b071648844918a25224e16a45478b29077e409c804908f210617fc5be8230877f2c043a683bf246e39f4148900496034204258905a877f2df43a68d0f246e23ac43683bf06fe0dc45eb4a8fa02e40ec7fb90392066163c675495b8b0205240c38019030a299c881824f027e053404c82f105d61e3c19f82231296256c547903b1a223fdc81c90370b1e1d344188aff205e11243b9495b92b6294c8b4843b28d12a3e19f82eb05e216045888b01151e2c6e003842696230cfc3c782eb05e22c6c58885d10e122934813838d20112c465948581211a408c84590051d2a1ae42c78c7f071a1dcc5478a4d1062112465782851fd9252e743902920924134148870916a22cd450391070f664b4c6798b1124e22cea3c7c24706720bac1788047016205943458bd51aca374433191308b0302644a58ce70f1e1124644855d1ac616042268d5d1b22353c6988d8b1ada16541c6874d1061252e11d8931243a358a3c7cd630b022c9c3c78ce71b2235fc25b8cb68f1f35fc04c855d0b021e5c3c7876f1aaa322468f83cf07a236446a78d311aba0d3c1c6874f1765160619f8d550b0231ac642894b02920cf4527cd1f079e0f441e68d4f1aba0d3ca508b148b0332146358d1f07a20f346aa8ce71b0a317c5278580990b31ac1e8833d0f2e0f3c3c783d3079a1c7c6ba893118e651d46aa8d311a9e35741c68a4c98d7347c1298296961b2fe41bd8bb293733ddc77882e1210d2436b11801081eb06cc70940f18b3e08cc359902901ea03c4059824102ca46e445c91af245a004c78f83451dca0c9c95781af0b0624349968c6a81e303d42cf80f12bb246bc2fb948709ea28aa07ace850b2a355425884bd096e40cc78f9035117203d4a4389b881eb5a040e58bc681e33a1414a8fc300aa09f48149031007216546ab913d293a21fc444888501d6521c07a80f110521fec3ef88ed00ea05dc586901706723c7c71a8c8520721d347d88e491b8a15849e24c8587b6112c97d842524852c3681485950d661a64a118e490e0a1d340139038937309f414a94b900aa3f0a3d0c7a10f161e643419136928f006442d92ea922b01241a5487d88e20c3c239483d8e421c6489b472f961a3f5a19ac2a11ec503fe07f833509de056493d82a12b9e13d499f853f27be006407586330c8a112c2138229247a381ca48887d25f6247c8e08ddc866b192c07f853f27be168caec829f089613bc6e040ff8c960404397878b089602ac3dc801901fe1ed42cd80b326ce0cd48ee85f71c0e16ec41e91f906a759ac8ec4335ab9e4d9c397878b016e02ac00c86330f0e14fc25485e5111a0d4c19a829507b65c4c8fc8c8513710cd605b80ab06a609f49b38019052e245497d951104c20cd41d2491581d64a2c71c827a8e5f245429f8633128e0064080876f0e5e1cd44469123291539262ca86c4928f18cc2cd80b32b9e3924a488947189d3926af19490922b14fc48a876e9c73013c8e7863124b652e47b64e33a1623bf484c90b31e6a455c8564e3199ca47e20f4c6570c3e07a22a5c3c70a9538b619395449c47166c008940f0be634de2fa8026923b1ec41bf952a8e5b1b5469b8dfa8a971cb42a5891c9c2f0154075961a9c171d34aae48dd835e2b1a2cbc4c52405090e2cb80370516))) (q (ReplayFast.packedGroup 6 0x4c0ca2482c7058a362c6488579004a0cdc6a781fd069e35520fec2e3079e0f441e68b5716b20eb41d78dec83eb0f4c1e7946f1ada35746b18d1f059e07d42c08c91007e01fc0fe81a9014a1f843f387e5020e222c475882504060ce4a498d4f1aaa362c1a785fd2e2244a465084fd1b2249246bc42039ac624c449c41fd9aba07d42c08d55164e07f419c9493279e293a0fecd1f04a60a5c17e864b12b507d60fe8d551972080c0fa8c5f164e05ec0c48d1f18be01546ae8d63079e0f3448c864b0462362a0fec0c51b6507361588783039a362c0fe82f116a507f66ae8cb91aaa080c3cb83cf03ea0f441e68c5f031205eca2586c72cee0f5c17981fd154a2b1c36a85d883fb347c1808d8b1aba0f3c0fa81fd05ae1de46488e1914810bce1e783d314be0eac53841cd8f060a8c0fa81fd171e1a9c04c81cd05e615723c1c2a31ac61e0c49886a729e91e0e15883390b02347c1e783d11aba32446a78d8b23520b5c1c68d55069e00445ab42b18546185c15885811bde1e0c19f83391aba36445868d4e8f070ac42c089311ac61e0c67342b18c2e0a8c0fa81fd05620bd45c790ff013207342aecac715b632e2158ccb91aba35541588d4f28a6157419d8d7922ae3642158c2a30c2e35748ef8d630b22347c1e783d1071a0d3c0878b57063a03d417c884f1afe20cc22482b11ad92d4e8d48010927324e467347838f0632425a8c10f02650dbe2ff836e96771a8c98a4b358b7a513242cc23512de198caa28858965f1384a544b1b8f664a8a344c63f0d1106d658d8f3f1d9606d47a740bd817a001a594cef501e641e23e1c3ef00ae1f0a58fc59101e90ac616c838d01060ac258dcb1b036606bc7864b1b9e0e06c4864499b8d32266a56ec95d2235282e9198a0a9337266c89e4adb835e357255bcab715ba2b6a588d1f513ce31647a34b0d8e9a163c2ff8d0f11ca44bc08386991a892c068898d0e95ff3c8416c8f1a95ef015414494b892534a6c4944ad3aa6a4abc2134acd8cae0c2255fce85205640b481b96b122a92ae61428f188aeb015c2ba4ab191da45da555d1a324c12a3e00c8e30950f16045e34a83846e372252ec2171ac126364c6953c92db149c4b640978df6592a010c021012d207e2c0881e94b331bc96343db85e20f6a4aec19d12b903a602e80e8861b02cc1864a4d8032094c68f87b71719280e02380c7038a1604641411d823a0d2a4f7c1fb1c41272611a8af6936b09f4aa143898b0e0e224c3c27d2a7d194e00c865292b70f34a81418387aa060a04bc013012d246e00c8d128a3f4d7428f48c9940632ca45dc2371ea122362d093c88f7719843dd8d48901310d4114467d8b0610ec33e47a781660bf418682f28ab30f243d486ed0f09126e2f68808861b1e9c4ad88bb02b2182411b864b020202241ed95cf01fe0c3414b90ab054209842cd85f5111a02dc27d802f09362852186c23712b60f4c3d381011c0a02249b38735119202dc48d830d130e109c6cf806515fa15624c3c62b23b9246e4ad891b0f4d232632287a792b61e9c17791948f4f33d43048c110f4e568484290571eee34fc444882711923a4a3d3c5230f4e25ce702943a8f4f148cb668bd90c12304467a895b12e622ec075842702020a848d2844b08ea4a5cb57898700f21e9c7b18423247e38e23d3c52308964a5c27884ef0f4e0a9c5bf85d12091261e2708b2e92e7352c4add2fb0201252e11b93f928de146a45dc95b0ec61d7445d85a10c1208dc325894a92b71684b119504929751144b58cd49177168445d9505046e252c08092fb1c0a4d9caed897a929722ec2d095050ec61d74a228d7d085e2be42e1842691770bbc080466f81b62e620f4c7ab03d1180e301866e90cf3a54079907690632b345bc47c78a8236ba3cdc5a1002219322dbc009297115d603f803301e607dca9443218642409a1fcc45b07f1117602b87c728650ea6079953083ef222c3e2805708ba07dc20743558d461fca0d1c20106d6424203ec153099e4e24045844f0aea18ec31f94bb098a068c04280d3008e1a446f4801909de0d540b285b70be61a0c2ee8685075201f22dbc35502ca17cc34185dd0d0a287c13c457589ea054c26793890116113c2c08bc709a2009a210c95714290d5621381650b8e108a0ebd2af02c901f62c083151f320074030879a800f1604023807d000e32ec5e3815709ea01f400393890116011c2c08bc71976055c267833f03ae01f400393890116011c2c08bc71976055c19f81652976133c277923d089e388c2134241a47a0da20ebc027089d001e0a08153029207140df81cb067201f419f80190b02011c41888b9052a075c7118773000d075e0a081c5037e160402389b506aa207ca79400784820a542cf85e5000e40ac078903a82e310845cf8b92800f47cc2ba8df10032001c057802f10c617d45528de302e21b1c1d58b0c82e33fe481e904d208e12dc5af4007a3e615d400c8099015e00bc003886303ae2784a8c967d02e21e64adc933483af113c00c8867143a16dc0eb85e31a79075e4f78aa515061eac30f81d70d8e412a433cd051bb218ac662486382de0d9a418c581037e07140238019028202bc58d802e86f72fcc1bd8bac8f1f159c12582768e2718f461083b9092512b625690a3217512b625690b50962429a256d10d095a4292363ca9b12e5) (q (ReplayFast.packedGroup 6 0x26560e690e8932707345ae496b839a43d24b0c1cd1329183e0e6860e8e8b07343a2495b839a4e2a49cc1cd137d1bf60e686fc9263073488a4919839a2722475c1cd1c2122560e690e4909f07346c14833839a32ba3f0c1cd15ad16fe0e685be8adb07342b647cb839a31a23cac1cd18b51dee0e68c188d7b073453345db839a296a2c4c1cd1385154e0e6896a85ef073417b451f839a258224ac1cd0f2910be0e686bc873f07342a942ef839a10ba105c1cd04150b260e68588846f49ec8cb419d8332225208bc1cd022e22b4044819d053e53bc6af82370592098c4d0419d822e22b4044823718ce338469a82c90542092c1248c45073e125414f411785de17d462486a10b3a515469c8ce105de09f40f58237033a0b3c1758c39008e0314b1a88cb022e147c28e877a833b07340448d3519b257ac0f781fb033a123461c89a3259e374a177c1cd0b3a022417787cb0e3e319c6708c490bee515469a82c90d421a7c2a9842527ce36742ed965686c71b2c42742ef839a0d8ca4c859d236207ac0448ce118920bbcaf5947486c7031415b859d236207ac04482ef046e0d8a177c59d18ce30e462485f7008e232c169970502c907ae3f082cf05d6088c41981eb05660aeeb1f92be83d707ac177823701120aec67088330fc20baca3a8047067a31644ac8c67059e151c09688eb04ea00ac92248ebab3a312493d924483d70bbc11b80890576370c6708833067a1f8417582cf04fa07ac130947518b2151c3bdc12d24890aee3f082eb05760a840e682371e021b2c4e042bb839a0bbc19e823728ba022417782371b861f84175927b0e0a20cc11182cf046e1e3c4bb82bb18b226842a382a7083a1dea3c7c78f2051213e0e68237284d0bbe27c82ee8a3f151c22493be85df20cc3f082eb19c230e42ce82eb1872088c16781592a8249ec15382ef28ea49142a3844909e6147a177c2a705d60bbc16782b312ee3ad42a392790d164bac7cb4833818a1f860ac80892aa213e40ac87e11ba620cc61c412d94264d6c0968c249067056404487e11ba613e467082c90b3a0a842ce815901a632ec633927b09e60a9ca548b2d089211d4b0a47e189f2338469a808901823174af583290dc616941a047cb8e3e31242bc95eb1a691e9e09483448f2f015c2304205839a08123c7d0491d0e0a44965408195aa2b1c0408b608f0725ec94542718b8a09c23bccab91ca11c5674b817b1e5d1a9e7bc82df211518ae0e6862a8c1b559c86f831b0bc71acc1a245d98d9e1b742c1432f802e0cbc6b2458d848e0c3a2c0c07f0bfa5a7223cc43508f11576034953688bf344455b43f389e6128a143c2871ce60a441428fd0850f39d474a82871ce50f5e0e6859b0e361c542f18c650d9243d21e9d3e713ce21f21e8c66127ce52d2048c0190b060b3439c8090879f0a5490f43cd82020042187c0190dee33f4acb960704ce1b5c3658f5e8603265cab842f387964682172d0770b5e417a158c83b05c9035e16782b105e60dec11980491326036406e80db01ae03ac18090431d0e0c3c6b5437b852a448a187d049220e40a41488049064a26148ae86ff084640fc70f903c86030b3c15882f301b608cc02480d901ba035c3c78251052a0c0413390f70846109a180c2f305620b3c02480db01b207cc1f1823313260c043c78251052a25741878dfb25190c3e15882cf01b608cc024899305e60c040f983e306a62574187435386a640e2180c1fb1be20c9430642f3859e036c06b81fb05e6491c180921286a70b647fb43018562012416783011baa09f407587f106a6412c7e28e8700aa586c81e435383e60ac402482cf07c608cc4c9845f01b607ec17980d7248e0e84187c0bb02b20e441678ac907620decb24430185e60d1417982cf056208cc024899308be07ec06b80dd01b20c04128829f0fe210942e580db03e605640a0811b028a491c1d083e3061e01e42248352875b0eb45258a9e875b29b4550430182b203ac2b385850496167c2138301084613c49f0891e86033a1481b8fc315ee40aa179c2b1046601244c9812501ae036457e82cf0676036c10081f302b20bcc21385cb224617d422f8a79058a0f8c8e4830101760c3e187844902e21dcc6168bc918062b548ac8aa2861f0b3c8ec92431146298c564430185620124167833b01ae036457e823313260494179820103e629e41f180db058a135405d84490a7e2b548ec42f3856208cc0248993024a035c06c8afd059e0cec06e81f302b2109414f91af2392159c211845f09de0f8c53f8e73084613bc59f42b1859e036c06b80b321fe0c3c9fe8c6f05620c0414b80db059e43fc06b82f303f637aa179c0db059e43fc9fe80d70c1a0b1406c82f2860307342b485710c5617da179c0b71a5d0ac616790ff27fa15c406d80d703e607ec1588f731ef63de433a8587248e0c0472f8f7901b2035c0758f531ace02dc01a8afd1e1d0ac617982b11d2e0b7c74342f38b26163484542b1859e43fc9fe857103e60bcc1d682b100aa0c047e942b185620bca1d6c2cf01d60f341d695491f950f3616f8037059e4ff42b881f301d619d46b383011f890eb69fe857103e60c061508aaa85e7422c16f9048856303aca9942318e123cc2101c3f300fe1f2a0fec2c7154e0b120fac7a71b6907360e68d631a3e0f3c1e883d31aba34c4a378d6d03ea) (ReplayFast.packedGroup 6 0x2106319953a87eb1d743b18019054218cc2a989970ac907460a686df03a10bce1fa82f28ab30fd42ac482f87ea481240bc3f51a1520561fa944e90270fd4ada481187ea4cf2404c3f527091fc61fa88108f0b0fd4409476f87ea205a0f6c3f503d91d061fa88148e630fd43c246e987ea2482335c3f511ad12be1fa88d288af13ac67984290132115a0e8c54500324ce437481d11b7219ac6cc8545267258249e9937f286a053436e80192af6269c3988615011603044ce41d1829a1b543a092671b321b04552876f0dd2151499c86dd0d9e06a40e8833f067636bc05787f1095e042478f902b1b9a40d2257c33b067e00640d489a304d2160c50e8f1f205640d480b926d095e30d23f8ce3f0ee3344478f902b206a12e45b141d1803207440e281bf015e471c419829683a355ec1a0945103a11dbe3a0814d04fa1cd40ce97268e831ba42a29339029a1b549e986c11b32499c3a0833b21fe4034662937f2c1250d23a0c54526724f4c3608d99029a499c9e68741198a4dfc1b594352af60cfc87f4741a6ae484a378d0311e4e0b94747905f2862214454546e98a8a1162373c6cf0dba2662020c041231a3db2020c04500823c8a360c5452c1505362a2814d0ee51a2657e8d64829b4be40a6960b11aa0064013884113764daa0a6c14d0f6e17cc69694dc8d0319d401c83888cf706fc0cc8b228cf320cc13c464f93c6171413c8e43218505366cc814d177e193c344864f25f200646618263004d193e0a6864f19be1edc45c834302ca16f46f286830a3e3f9a327ccc3029a193c339c14919bd193e97c859b004e17842a28a6e829b193c97c8673000e072c0a0814d02920d0c91d936b0ede1edc013467386962ef4661464f8032193c0fd81f30182483c04281cb238e235402e89b28c9f193c02389148c9f006432789bd13aa070c1058773038a5052335c0af238d199e00c86c08c9f4be400e816f03861dcc5de834b018a280a31ad4c7273e5b1a272d1c909ca12822e0c6632a8a17040b2413b82761c7c6ac461d898652a209dc5ef2ae204ea2f4c1a3062a2cd22b2c59d0bb6160a2a8c4c3165d132e2c5817b097206cc65843e1899658f218cc5a10ec618cc2df858285932584ae3856d198d0a4e28782c88513165489e91e71102158446d426399362102116c59d0e3e17da110c24705e9040e10c891c81b710941e88164814f1e943b84023a95a289431a92808007588c0818b3f16f229b4081815907c2000c5ce8a9f18560df44e783b90c3e21d443988771002215c41d88f10046305432a968311ea30a405384f11845029e2e58159153e0df413180a70f1619ac33389c5178a4fc414492aa814f036c61583b9014e026408040a78d020b9a011c159153e0df44e78873107630ac30f83b901b64f9c23a866d082a105c214802315da3f6404c80a712320b9c15183188047056454f837d139e21e44378c2b254a20246124003800608b406489bb103618aa001c023000608b4536810307c21ecc1e2815905262e7454f8c2301b60df44e7887510e2215c40d8ff5178a4fc4378825306320c341108c150caa234c3928dbe84434f9c23a8edd0442105421b830d0e6a1d02149c4f10459008e11684f1045a032440d8023137618aa011ca6d16f2008c97c8aed076e109c91e8b1680470f841498a6d02b20324131822d0aca5a3443a88b30aa2008c2e585e90c3719b45ce45e981ba11dc2038c2325b23fd45e2455181ba1ed438287430c9e19cc1148477101210dc20a849f0d92213c2f48eb921f243c42a890d6852729b408183e102b20324131822d0aca5a3443b88f10f6a1c143a1927f0cf60a4c32785cb01ba08a423b84150c36127c21b86c9109e191475d90f321f643642a8c0390aa1186e25d87b50e6624e4752456586fa2a7a149c26324fe195460a422d82b229b408180b316f20f843a183d51656098c9f78875120a21dc4788c290ba220bc3d9875b223e1e0437386e90cf2187430d89cb0aca08ac11682928f07035c08243e18166309a1ecc02f0932349a131c217153d040e53680c9173a588c1318102856318442b642638562098c7038a790cd60f62131c2b104c6097c13083e11a323da413e92ed20550f8615083d981b651dc9b3902914ee071a158c10114ce0f540ac83ad0d961b5c36a81170f05040e08080c914da2e74b118102823b04b481a41038206352c08e825f02b229c4814411da34602641ea81592c4e036c1888a7911e60a8c11d87f1075a0f6443982b116f1040e1ea811d1c0e2a9c335866716fe040c0cc8c4514f1040e1ea8b7f01b6545c081411d81b6094c131825f04c20f84681821d238e04721f0c3e1076e2de21f0c3d516fe071c39a815901662bbc5228ad10f66085c1b983e12d9621d418682c110ae1d0497b8af0838f0f5485c83b7038d2a9e06d8e0706220c34adb4aa19f76213a53cc0db1c0e43f41884a7196ce2a7a536d3e117fd299e06d825f2b4a245c70383111732167c87e4a63959a46b458d4a5f8b2636aa3ddc5fb19d107360e687ba94b70734a0b4355839a0d5241ec1cd1079293e0e68d9a8c5b07343164a4b839a368a494c1cd125112360e6848c8fe707343f945c9839a1722269c1cd09a529060e68fb29427073496e49c9839a452a24fc1cd093d070e0e681c2823b073408e49c3839a4b9a4dfc1cd28d5)))) (q (q (ReplayFast.packedGroup 6 0x405c816902b207640cc01b822b022612c43e14993852a05a67b4827d2325058e0c281630b7a37d414a827d02ee3c7c0b48f69206650bc81d41698b7a37d40b1829502d213dc4d841638b7a37d414a816302d213dca54818512df09f407ecf6920564c4497640a9815203f24a2c27d00223f1a18ac0c906291c862cb89950e42175a458c7b10e22242c43d89449147128caaa94508fc31ec43d68c42807b0b8401e41c7838e228a3c0c9610ec6176c18c46c78b3634ca281c47b182d0c5e6648316858f27fc9be82c68757140c1d54609ac7a128c1a245c399b24c6424d4371a7ce53da1aec28b20750b76414810718da4f1216bc99304f10b1e5038a2306e22862162c8490dd10b0e3b182ee8533567c468428184aa24943c0835c807f00fc01c80451c8100f60798593007a2a5c41280091bf9068604081a119b2160c1619318816b4f3c1238e3d017e267200dc01b03364b5a00dd329003602d45c14153897a416205ac0b5050241340cd80b502a61c2482440b58502066c0a980b505ba1f8448b8299058a182416b968b04920064163446fa11e1c2484542c5a60650d4b4591db05c61c2484741538fc2006c99480a702a61b1c1628dde82a702d40cd82dd0502054c14cc29904ce0d0c1938ca70d15054e0a9846e8483457421185c3048111be05a819b05ba0d3413e867120923c842ab88e310be0e1c0bd8e8682a7006c16e8153067211ba3f0c2dd03362524ae14609a00a1c248044503ac920e045d543ab95222f7a140c28105bb006c9948cc48503006c1408153067a11ba163c0af1c562672140c0b503360a84140819b280e1bfc37d8ca6858b0ee41d5838117f10a0605a833b04920dac6b280af2255072600c86d10dc225ba00dc19b0032006c2b985790ad6387200dc0190336006a05ac19b1ab2059405a819b1785037eb898015116102d699489c5014e09b413580b514d6072406f82810c1222c42d180151c4e2be2140c19b0d15037e33189c503360c5406f8281280e26140608dee85032714100959d194d072699480a7138a02d4535826b04da198c0e483150402037cace8ca7138a066c7da9407018226120e4c19b0d162714185826d0a06457427d815313a60d1a05ac26b04da00640e48281056a471c7538341016a0c94a3e82fc8503198c00c831505ea0804ace80b4839309ac3318019049e093443594e7137a0c540b58141064a0a046d6419b8032029c2f98165033617bc4e281c9058a093c12682c70cc609aca7389bd10d605ac19282811b5e0c52163c1c9016617bc2f982c500222714716931b0be605942de824f0166004490391b108a50b162f985ef039227140cd81650b7a006475380b5269907262f993290bde27140b285bd003229ac0e487930cc6197434195c31c5a160c163859f21fd07262f785f3265229ac4e281650b7a072413b8013003a46e416e8323058a43fc2cd8685143d0b762f981650b7a072413b8013237217bc4e2816f033600641b583470f1223e42b241c98be617bc0b285bd138a072437d8789194e1a320e4c5f30bde27140b2826b0336072418a80df130a030494d41c98be617bc4e2816504d616f418582dd073e570c8fa8453089e030404481c90fc10b762f985ef138a066c0b285bd00321e1c30885652e660b2c00a91b9068e147c4bf419b8bde4ca42f981650b7a27142f389d5117229ac0cd81f1038a56744938af905b9066e2f98165138a054c212814f0b7a05044b884fb02e62bac0cd820a93ab02cc0088bd5029e05042de85f3018a539c13b8b35003a0ce49cb49c5a3e6247a4ddc17b14ad25ee5fe928692730574ab7492184ce0da20aac155297e29ca3c2d35f0f0918e630f8638923b0c349454919a0ee0a44747491594a20dcc58948f5803a535a46dc2191b9d235e18a92ae91a70cac1a248518032439a140c2810689213e4fd93ff147121068158f692076321c78f483589c2146228bc517161504f60c281870d7a00645438a0300ba04f23bdc07d0d8332ecad346739f1a326485340f5a06a40ac81c901720663c7c8148591022603d2327cf6b207a3c846cb90448c5b165497844e789ce26fa2e2c43727ed08de11b8f6d20b600dc52f4237807250dc631420586c2171413c801f0ef5074626884fa833b00644b740c985fe03244bd414da74e3632053c019029a067436a80a707ea1b7c36086cf03a2499c27d8237123e0814aaa43f58eba1d8c3168a40814f067436083f5029a1b7c36e86d503a2366400c92670c9e072c19e84fb22ba247c80680a7130e2c22327c19d1b321b040e88545029a1b54933864f1a8e4032327ca6b206a3da478f8c8f205514f67878f2f05be3c821fac673029a1b7c36e86d50d9e07440ce8d990032499c1fa87690ec61d740ea833d279a13ec8ae891f233e14f44cb927b161114f60ea814f221e444417786fd0c9e139c304860717690fd60ce814d0daa07446cc92670e8606a44938a6b19be0cf49e689271dca3da481c9029202e3a14019883522be3fdc41291f50fca515c81741d1833a36640a6833f2872337a0cec14d24ce07443b4875d07ea0cfc0ea957b07b6582c36786d50dbe067419d844b0a7a21043b487630eba4bec00c83ad24da007c08c831919d90eb631a83ad206a34448178be720651dc655287709083168400c884087eb05340e886cf07e9) (q (ReplayFast.packedGroup 6 0x12cc0888e8f19de40c20d6c27d1d1e00d40bd81ad05423dcc82988ff104a1f74212826ba8fe417a0d6c26b1f9609f414a8077a0ee3a3c0bd901d021e04a4829858b18a6475c25984a92da241ec83986a300a20d34029879720bd014ea0584e128ce520423a4051a03a043c8298c5302f6410c25c80351ae6014409987f7110a4552028c17b006a043c0d681ab035e01443ea87db020e217418e838724fa0e12028c07500ee0144029881084d74074087827d069e3a3c01a817b00aa0b74ae4422b8ede211418341958ed20f5c2668cc682d312a4b51921500f10346b5486cf1c760f4c05387630eba1da43228633003226642c192e527ee046444686fd01ca112c21a86f50dbe127c0b4819501a218d457041958032370c6624169a06a2404815903309562de208cc75d05850386aab834481bf56843b486330c8a18fc06f811901c2263401341198c8a18cc3b080190ece037c866857d0c7e56843b48119256e0da401383270601046632286330ec200643b380df0c961da44ba85832c8a4d8c193834481c317d46ff40df82d24c3c2a2844d088e14fc29c863f0c8a18cc32595a101be00643b387610ed21d0c08c87950dfa326c24f85f101c2109423893d50c7a07dc1ba8613142d038607093d50c7a124c890968b06ea0652070c01909760384416411982d2113429f85390ed21d0c08c8eed20f6414c41590732cb622fc27984c8823305a4279864b0f3205a49878545088e14e431f95a101be00643b387610ed204641358553132e08ac13e83d1052e0bdc667842508e60e6c30143d1a45a4b2c0fb847516ee5842135c26b1cfe0a7c1b2c4272786519a135c27d06fe0a1c139863c8233111c31f86450c66568400c87670ec21da4135937702324f5413e8273050d09ae0b48545088e18fc32595a10ece1d841354119a6ee4f5423a8b7702320a7c5a6426ba61e13e49ea847516ee0464212826a85ef0ce47c1426b88e621f48ec81fb188d08ae27c85d682e7596c4ef4169ad52037c0b9816912f505ce31f86450c66568400c876926ee009a0b4d5a10c7e1da469b40df8c961da43b381690c6600643228e1b0c7e05cc013930f0a8a113422380df045640a40fb9030845720b423a959102c5037e3b4876702d218cc00c86451c3618fc0b98027261e15142268447205640bc814903120763b9485e942110fe2224445882711b23da40fb845b08ea2ddc4cc92351fee037c561930322160a7a0fbd12109260edc31e41738ed21d9c0b486330032191470d853f02b2284c27d41698c7e1d9c3b0855300321da40b4920b084a05cc3ca95a1002218cc223857d0936147c0fb922d068507de0088e031586490a0b9c7670ec2154c0b4920b04fa1da440d8027089a05dc742948720562b7c81d416d805a2b8a0b4c5f500321d843b4862b084a0c0440d80112062111c0b4887d2a8e4bac740839b005505a6226816392023eb20a8c26b10d5045681481b3206903c600f8d192e0a09f442040a980c203c468c80a9045503c6054811506be03c408fc295068d03c61af816301e2047c0a880a9022a16f42fb859f068d054603085bd0be609e40b984fa823f02a408a80610b7a17d41e8827881e302a4078811500c216f408f827902d60d7c2de8279255e0d1c2cf824d29ce13d42fb411f815204540b18061052a047c12f834709de2aba08fc295015204540f881f90b7a05442c440a981e2045403081f103f208d408f817302da5c1468c89310152251405894d512ad047e03081692e0a058c0ba811f04fa346408a80fc82d3167403081f90b7a08d40b5835f02d207dc17b8295255e216406486cb079d0bde2ce871f06be04544b78859243d07de35194a9098e129c2c1860b19fd05a60b481f70b3a1c6c0b580f102c601841008295079e4abc34294e724e613ec00a8049056e036c6fc416986ca0bbc2de82350aca1844307816b01e201840b4802f01623ef20b4c36505de16f411a85650c2203c408a94d500c2080414a88d681e30454030820103e216f40b485f304f205cc1af850106f63c7c80b810f20563b9478f80f120760bdc98888df205114062de806102d217cc13c81f786be05cc1a68115040207c47b4901720560d1c17b8d3f23d640ca0b4c5bd03ee166c280871f28520f3c0b44501822a01841158d1907a30d7c1a241f7822a01840fb859f1a320f3c1af871f068908ae08a834a83ef40340fb842507a6573c2498f8883ef04540fb871f0ea63d920fbc1f704fa16c20fbc5bd022a018413c942902a30d7c1a3411580c208042de8993255e09e408a927302a221ac45c41518b7a01844c992af02c60454212820103e249cc40f827903ee054415b864308a65be41e884591bf22cca0a8c5bd00c24abc100927304f20d9411a8ecf02a20e7a0fbc07b012a40bc7428f69205640b401b85990802487443f81f7295504564c9822b00c216f413c835f02e60454023804b0b3634342b585970b0a00c41a685011f0e3e2c7bf91eb08011406122945f103a424c64690a4822b264c11580470096018408a85bd04f20d7c0b9834d046a1104382871f09ea3da480b902b2076214ca2f90330a021dd4390422b80c2058c08a89930b7a09e41af8173255e08d401784250456110438f84f50f860ad479d83cd05f11f0e45c8342845701ec2c2856b0b3a167c2cb8e851ed2) (ReplayFast.packedGroup 6 0x1a2c519844b25d202bc226899d242e0eb20d0c65f0f1618fc02480b3000e0064063831f0b4a0cec0ce89af07ca1a8c0d0904520323c84824903d2052044c2598c531d0d0c7e05995ed0f26198cadd80491bd20e9c3c5863f000e19c41f280811e424124826903d257640a43848043196a0c7a31fc5f32245011601c80451cbd18b601c84028c23397c7448e93191e3942301d38316e5079e3da81e68047008c94045f18cc2214209ec159027908163c482048b671ebc86d45b18f661f822ccc01311e90cbe012832e879f167c1e7435589860d522c4c7b314b9137610084dc8043007c010458592b6160a2c0c0190cf911761bf92b087e30fc422e4441989e11022bdc58b17b9134e2bc84d283a731840e945558b3a293a077c21101dd143e00c89228627198c18945018e72194a043c019010d0d56100835489bb07c43f944c9886a51ca263cbd92d9a2f2a25dd68b1dc9128629f897880471bfc011449fa6260eec9a7838e89071e0c080447f81324f3a239c7b924ae4d643b642e7876e027c17340c9819257a2206c99908fd10262b8860f03c50ffea39828687af0ee417443d187be4a3c9e843cd965630bc53f439b8a563e921c2ca01122a2c820f3c6d303cd0da622c84cf1666114a1a7c5dd12fd0c76032825c807f00fc6f98e6500663b4a172c7b519360bba16ec45108a6037c2a342d18e2e1c744b542c3859e517a049d4050126082a135d6a31266472212ec4f1084508ce38f8c48835b1ec43d78b6e828f1eb40a39552826f124ca398287161101de353904880e34fdc23986a30d4a233a02dd121025e46f2028c0450809003e829800f00a25cbc7b9405180a20cfc02d842500ee01c202dd05300a20cfc83d9031001e3a3c82f805b052a3f2c2bd825c80b7014419f907b20a63a3c818800f04fa41dc17287090e91014602d82c300a21304793800f206206b425184e120be135c747817b006a09f413587d50de21f1414a91871f95016e74782c300a21304793800f206206b425184e120be015c0bd8f7313b6414a028c34f00b63c9c007827d1d1e414cb68805120ee0a547e58ed92061016e007805b054208cc02dc00f0be641d42fa85ed069e0f3c1688fcb20a6003c2e5827d1d1e12dc02d400f8586003c16e842520a60e6c18e9075096e41ec19f871f28f604dc7b994ab09ae0e147e5431d85ba0e6c1b4831d069d0da6161800f09520b741cd836920f6046c829842520be3a3c1eb86ab0d5e40741e684f10bde13e43159031270e5a042bd83d11f9622e4a398e8105f10f361eb82dd079a175a1ebd0790736414c00784a905863a3c2cb92151bce13cc27e90692d0258dc2c08eec879b0f341e8c39b05ba414c74782c3084a417c02b8f731a565a040bb89db20610f3616180b307360b7445c800701b63d3417c439b85ba414c00784a905863c9cb6884bd20f60da6351871f0b3a0da21c2d05f0d6a414a119c05120ed01de83d804b046641dc25482c320a612dc03b9074801f003c038c07120ed003e747800f1e4e414c01c8385067e41ec19c831d2086407483c874d13350e161cd9052863b22e45de83cc801f3a3c007817b206104de2de823509861a8c62494290b3a107c7f394c280e30144655400f85863a3c01a831d0fee003c09b810f203a04d41c2807109450e1616184c120ea06cc8214071a95613cc52a400f863a1fdc7478035001e0cec09b810f2039003e747803520f60e1444487df10fe222c3e2805120ee167c4438233084a417c135805700e20b0c83d905323ae40743578e8f084a417c02b859507de0c743fb88ed006a120c6b9903119de0a1409a800f001a04340858fcb042216f42c185f907a239248f388190f521c1438385b3243e036c1eb840d019e20bc44f872708610f5e26b8409094613dc54e43d180ae158434a9431081e137406788b30fe10e1689e9052863b221418e43698dc652143208a4a863b3a3c01a83ff20a50b0e7479073063a12a4161907b09a23c9c8298035022240c40bd94e9026e3c9a161d0730d660c742548e8f20a600e41618f27099e1a5c359838520850c761b4831d20e641ec82984b107373dcca5592ec838f071c85c4369863a41ec1b48f2720e6414c258805120ee40c474780390d2e109482f913d2ab621fc44481070fbe1554650825c870b41ec829859520ea54bc3e6862c86d30b0c18ed073063a0d3c19f950d1e4d0d3ea558eae863b0c748398e8f206252ac48c8285067e1c7c7e58f2720a605ec19d827d0b4a487c19f8f272062407434e8cad069a338c3d1431d863a3c9c82992ed067e3dca16ed05320ee014416e431da0e604447478035206205ec09b87f50fae0c7483b8c5320a50c76212826b84d63a3a16ed2551a39016e02d82d1867e41ea02dd031007244f443f882900b60d3c12ec3392039016e83b805b084a417a028c2dd0b96109c119905309520144793804b067e41ec25b84b120ea41cc03bc4e102361284287938705a2407483d85cb206209747e5940b13c223ac416957109f501462e584271d1e414c25e84b320f641cc2a89031024a246480e807700a20d3c7e542dda0a63a3c01c90310b96246482982dd1e4e4bb47b99031063a41ec19d901d021e314c747431d8e120a2216ed0530b16100c97688851ee623b419c833f203a41ec34c943d20610b0e83d905320e6))) (q (ReplayFast.packedGroup 6 0x36633a800e812f3bdc171904c80c713dc1f94003ac46000c04b80d909ea02cc07f87c1020202ec22584ef095205640758063023206ec1b28e47053a247c97980ee8233018c05980ff0ade040405580b7089a03640018427135604643cc836d06d616645818afd06ad046605980ff0ade26ac08080bb0896025c06c8003084e13bc114923d06ce046419180808233036400184a901d6282a031c003012e036427a80b301fe1f042b78bd9020202ec225842709de0c340ac85a103a2130c32695c7280625ac269923d00c62794723836701020cec32740ff82020364001842709ea02cc07f89610ec6172436680190f3215f427340efa12e3a8c39790bd2939025e06c8003084e13bc059933f02c5000e06c80970166040421380ab016e112c001856f17b20a842d195c72806247414f8d6b21ee48f2001c097016603bc66380d902b205a43c8878705e60464223844d1e96071c29d873f03c60bfc8d280030102351c58241e38a4626d45848b4b03bb2d3c58781e91649071e97c82dc823302cc04b81690f221e1c17980ef198e2f6406c8617023203640598097084e03bc0ac84fb08363d2c2b786f908a202dc28d416981de02cc04b856f17b2036421395a102d2071c22580b72aca106c7a041c781b205649538f4b0a3905a6ad080d902d2168c04b80b301de331c5ec861702331be408c416981de02cc04b856f17b25b343268607038e57640b441c781b2109c0e388352ac9071e06c8159089a4a9c7a581e282d3036405980970c9a181c0778cc717b2185cad0811982b202cc2288099017605a400182ff136a04645a640ef812e02cc07781c702022ef497c8159020202dc6a841c78d8e036421380b3012e15bc5ec864d0c0e500c06c84f1192903be2d082d0812f025c00c87b50c66191406c80b326ee2a844b085bf084d025e053933f02b213ec3198645003203bc0e3868f03ba10642c18965012e056466241c7841e03bc00c95a102b213ec3198645061a1a3c0ee8419095a160c8b181c720511a3e06c81591e95083e06c81591e96568407780d903ba12b400182ff28ce0404723829f167d077606c842681df18cc3228019016625843b180ee82c75b348ce411996822aec5a28a55167a2c1c3d7820f2d2d03be0ac881b0dbe1bf427d40d981b2206c2cd80ef0bc218ac3c8874481df036405980ef0f121e4452081190d9e006434d411981b203bcad088d481df03bc06c881b02b204640b185e5123a077414a827b014e040407f88cb06950776080816301b2206c08c80ef061a03fc0ac842509f6056405395cf052e13b41248ccb2c7a0d120b1c0d910360464077933f061a056405991dd123e1094455816281df036405980ef189e47744d5857d06d903be06c859b01de1e24ade86331356269a077c5e501de0364ad0859b00323e72077c0d91036046400c857c81b30404059859b2c465b045ec856f2d9a056405d80b701561aac35a834b0686354457e80d9084a1a3c277920b03ba267c3e080ee8d6b02ccb1180bb0ade55a4186837b177a4d9c9f085c3010210948ec46ab8166588c38f8cc70d560dec19d95cf27c20d9c3e084ef03751aae05996232d9a1c7c905827d017615bc186936727c2170c04092ca8cb31c7c633822c8b931d8c36d86cd0eba00642e4456b99fa0c8cae1826722121cf46b4455d8aba4b92215c28d0c0e0044608842686af049426a428d88e2004400c828d132e109a146c56b17b2037c14642f38b4625aa0ddd6cd17b2168c077c70312d502460b28bc3241a46e2017c67100224bac26c8b491256004492f8659157a063c7f48a050ce24bac00c8b4f0f561c9c01783b5164a4c2c2488b0f1632195c066854d09de2d1a017cb4f0f561c9c92f8abd09b222640c7802f08524a9445e88c1116e21bc422880f10d224440dd80ef23c604a4359834506364644592930b09222c3c58c83cb05e62b341ab8740805f497c55e84d91132063c229847516ee026405880c3005e2a140de842b164a2014359886117820d12017cb770cd200bc5428ce512ba0ca49b680910dc20d1232cc01124be1aac214844f16622af4299865916911aae008925f0ce24bac5988abd09b22d24353892b169d1a9e989954d25491966229844f013214fcb948b4e89b314cc5f6448b92da1df449c43f1819e1f44245865508f6119c33f91d109b20fc2245c6970b1e33ec8b6865911ca12bc45386ef09151a7691b8ab507762c5234acec91dee12f4774468f932e18aa0a9d08d02a63cb233ed20109463f3a330cff307d9197e5df81cf829200640e74653818a2efa31fc4f3180916a62b88a8887b7225414343ad8af247ec307431f8872114a0d0c2e311b9006e0d0863f009202cc00386710d164bfc4a4868f177a0f6c3db827d25f6006c65d80d3018e37a422685f1074e4e940408f21209240f48238043025a35dc27785a90b5e108c81f401b8c7e1a2c1ed8bbd04fa38ac02480b3000e006433880af133a0c7c00d8f1f205640dc0218d77215216bc7e1946720590c7e0598007009202bc0e4c0191c5d068633195bb0f2618fc059800703424ca40538a3303921a2c09d85a3033a0d1422686af064e5a8c90b84d5198a2de4814903b1fee40d43a78b5e8393068499486632b76197432f87930f3218fc02480b3000e00642d29439067626840ce81c90d46) (q (ReplayFast.packedGroup 6 0x309c0ea85230bc6478a088cc1f1a2903563de8bff184e00445f48a2b15da36f4438886110f220340c693f5043200640888c2b265e0c6c06a8cf32e5206f40db8c15184a148c0948435068a1b5c3658999273a30cc20a873a81ab2bb40088be90f7a2ffc6138a2b1b7a21c4430811118564cbc18d930505461ca443988fb27ea086400c809905062de4119893f136e102c09681b1182a1acc79084350686012c06a8247178a413c1398b3f12262e72119c28316f20264576801117d21ef45ff8c271b7a21c4430811118564c5c98241d982ee08641e28bc514e2056c3e880ed02f904463de8bff184e00445f48a2b15da36f4438886110f220340c693f50f66006436a811116f20a0c7df8cf30a4630540ec96e70c2e0b9441c861a83b3309c39281d919d24edc5ce41118daa063432596c51b7e148c392922b07860e52008c7bd0022044461586d50e6a36fc06f936a82232bb45158bff184e4c4c439883b02222de430f8a3f05ce08cc612411195da4c4c43b88f110e623ec43891ab10f2227443787ef101a0eec3a1838b0f6608641e289c7059e1064a628c25025a151c0c786a70a0e5ca41ab89410e4e404cb7e8083022202741f88836802310443de8a2b17fe006461381992bd6029c61582bf07722de4008936d14f6106c43891ab0832031451996d505f61e443c3833b0e45106e0bb89cf0b1229c42c68b3e857f1ef45158bff0432309c947841102ee0afc60a80cf0f7a28ac5ff8219184e4a3c43b88f110f222743f781a9082205dc3d98705057e342460a89a925a203ec32a89b708ce119403f80330cfe185c2c38e4b0e5a238461587e50c3e029215fc871235628ac00c82bf16f2004406284191466257417d8793049a216a20cc2a3056647545ce42bf90e246ac43a885704320b3c20c82a307a6475420a8413082e2e7461182bf0582471c4d0834506360c8c5e28a712751106699d8a3312ba30ac392879310b618e429193e4882313e454f43fb81da06da1f9c0cd26a50f0e18d87a687832024438435d9a12003a1abc6a70a0e13fc97e42d18c3e1c5211cc8912315079e3ae81e684670a8ca6241d383de074a050c7fb026a010c5a880a10966407c3ef882700861fec5a882d1026a12a42598133001604241ab80a1097a409c81086a3295208e4271835d078252141e18121046612541ebc019069d0f0e1eb8a7d1f3632a47aa43c18e3e10421aec7fb026a010c0998109097a2d44050902706ae0b4481084a90d4649b428685512952138c21383fb046508e693694a909e2169429c8f8081430d5c02187fb026604240058135096612a416888270fbe04a4050835d04720f041f9833b08320f0a1f9c33b07e5106635294a924da138c399924107f71c7c2ce8a4d243d0f0e47f80751cd50f0635284b3095208cc19d924107ad08e61ae80a10d4a010c3fd81330212002c09a84b309520b4441387df047208cc19d8e7907ad08e605380430ff604cc08480a10252209c09a82d109660d741ab833b07e621b436a823900c628ea11cc4a911460e2ca5495550e8608e49208ead07ea0f0c1e080631cde48c416f8e5887e73af478a83fb051623fa1aec0a106760284352835700861fec0998109026a12a41ae94a924da138c28683f308320484119859d149910663ef88270ff604d425484b3008604cc0058109083202821f9c7df104e1fec09a84a90966010c099800b02120d5c1f980a0883349ec1eb435d8ff604d4259882706ba3dd21f9c3f3082348fc1ebc8ff07ad0fce0b2812086bb23fc748828b206502863fd8135014212f47be88270ff604d425e88ff06ba3a62050c7fb026a04a48e4835700861fec099800d026a12a43f387df0946596c27080a1177a0fcc17584110b2213f425e80430252142c80490711a865162208c1292b990fce25484a309ae12f489181291d32419c0a98c93157d02860948695097a010c7d780a086af0d5c413827d11fe010c3fd81330212002c09a84b309522d443ef83f308220f5e02180751cda39a42c594a90aa2135c1eb8e6688231f7c3fd813500862d441688133001609f41ab83f3021212cc25485a500ea0cec74e8e9f295249b4278853928a90fce25984bd0952010c81383f300ea3afa1f9c0430946135c27080751d8e3adc2c583d78b5e10443e2887f229d0d5e413827d11fe010c3fd81330212002c09a84b3097a12a41688b510fbe01d41ab8e9907ae0cec74e43d7852a17d42f694a928aa13ccaaa80a72d520cec1c88e9a86af17942fa85ed1ce239ac7348e612a0e49b4244959e85a312e409a420f954a488a0cac5e5041e0652114c49318424f543d483d70c79083e00c820e832b17cc21285f50bca000c00882290896026400c81950c2e167413e879b17b2331c7c085c5095213dc2688519001e124c16e93e5015e1f1cabd830d06760b4216ecc2112a60b72186c3410c6e0dec03342dd98424f5489087a91122364c61b8a310fa6306a168c0fd001e18c4a89817b237908a62f98003003200440ca85e50006006400884c729921762107c6330bb102fe5218a49147502b605f80ad18ed07a62a080c52cc1078e10b84df16d1071eb508e94837730a41bf8b3e82d31bcc35841638ad215e430393f6824313342ce8a4b0cb104665238a8d076a2ab207fc4950bb103be8a788890fce06bc57a800d0241) (ReplayFast.packedGroup 6 0x4ccc222851d018607e40fd95a915d101662ce80590d4600840ca80f50242064c11041218b3a1a8c02c8021032a11242f2934081eb167438f8f8100b2366435184c30042091c26e8425032a02ec00c93f708a6113c3b28539193a126c27983e524da4a44113801f02461f2a02cc6a309861c7c2ce8f81004202ec00c805901ea49b4244849a81eb029c65d40598986167438f8f810d4600840ca801900b25b4c271845308b21d94307849a80b300840ca853908b1008602c86a30e3e130c2ce8f81084a008400c80f527ee0dc421a817281eb167438f80591f0202ec00c83f500421acc2e58f4d0112190409095b318e6113c99c820e80b3109401080bb0e3e167435985cb00b2048411695b30bae31cc2dc80f5089e116404a80ff0322030c107844f00324f9c21a855d06e203944f7873513ad064602c812101ea11640108425089e03fc8d9822d0b721c7c2ce921f03a2319a07fc3d31b3903d638f8c7300320fd44868c1080b3006438f85dd00b20fd448687a10d0a18bc2b240598bba02ec00c80f50af21a942e085650f6e1a7c0b28b350eaa036c21280210e3e167436880ff067e46c42298095088a2c4402c8c59049a05440ea827902ee013c1f68e85290e28ac4fb8ca512aa425a07fc0f50da2177405d80190af21a942e085650f6e1a7c0b28b350eaa1094010871f032240ac07f800f0a4a07ac27d8df71989064607a86d101761a9434f8165166a1d54010871f0322517c90e900d059e0a2c0ef94431d2233c42598e50832303d436885dd003215e435285c10aca1edc34f8165166a068c06d842500421c7c2ce8191069a09e4b84801303aa07ac62a88eb18710676a43895483231a947b38f751ef6011465090c7239503fe4f694ad058d03d62ee80210b3a0674903844f099a107c3464021804203d438f859d0dc634e432c86a10d3e0e7c0db402180321c7c1fa80210b722f541164021803203fc11980bb00321c7c1fa859d0d66172c09095b30bae31cc22784590116083c21a855d004207cc8e982010176006438f83f50242113c22c808b18e6167490f80a70b96095ca488191123d095e3599035147a095c4fd92ad15f5095e0168527243630dc3ad8b48841f029c2228b6b001e4bac9ea91210c7a0dfc10742338176006438f83f501ea08cc29c844f086a0d7400c84890bba1762119c019046603fe2ee80fe8467029c05d80190e3e0fd421280f50b3a0484ad985d718e6113c22c89ef011647e42228be90aba0084119843321fe2de2119c0190e3e0fd4090844f08b2022c17a80c3067e0cec4c296a9199e247c688420f805a1c3a0f0c1bb17fd077ea688c28834f23ac09f81a681eb1b4407a41b78ae605942e081b681eb006438f80f507ea24343f18cd683b346f41c193d4836f2f542f440f58e3e13dc07a833b036e31cc17a90ff19c648ba0dbc4cd01ea0cec2ce84f709a212a400c85830b7a06da0e8c4f7099a1164227808b09a212a405d871f059e497ca6a89b303a23a1478f86731d863e240d99121086a5abca70884f00de00ba0e8c2cf09520de45ba8e6f04fe1d447ae8eb2836f0bd487f802b14d21844a84817b13e903d62ce871f09ee133422c844f0116130c2688019068201240db8583069e110407a83e303de07c40f9857681eb247c07a41b798e6182c0b28bd51aca37420c9c5e51e9102eeb1180b3084a1c7c2ce80bb189e048411685d7243e31cc0c98003081a113c2dc91af016e02ac4d98445036e3e0463393f909a207440f8820114b60d020e8c445235e05648c28d270f0e00ac8cb91cd250d06de0ac86df036e1ccc27d918507b102ee05d8100836f056436f84fb036300644ab40bba6ce578c05580b7017617940ca827d2c4602cc21281590e3e16740d883cf036e13441f081d103aa4f848a188a9198a465a0dbc0b30e3e16742129623032a17940d883cf2bc602ac05b8159036e075426686d109de113c20685830876376469d93e10f820bbc60983ac83ab3e0427d8ce1084106deaf18159267e176436f848909f622a40db8cc5201906de0ac820e83634d9cae795e30156056414b9185067e0cec4d193e106ce049c59b8f810986277c337858310362594a1a8615089206c46629212836305643b841938166048400184588323370c6674111989e0fd207dc6f7226103de2de85f31bea066c05440a5a2f60912008c011014e0352008c0d5035200445f48c270f7a2ffc3d98a2b04320064615893d0e52250c43c88730fde227447d84f9153e06c40f081df0326064461280f70a7606dc359893708161d5c30b852f0222231ca0d80fb0fce00cc05241b7943a06dcac192f5085213ac60a41b78e6e36a44e08cbf167d03de4a1887311f61ca43d98099036e33cc07b86b3182a01bc59f85f51b524bd20d8c7bd17fe28ac0088be91856250c43988fb10e22184394893d01aa309c9f9831b036206dc3598345000e0d0a0dbc937018a2de20d8c01117d230ac3de893d17fe28ac4a1887110c24fcc18d84f910ea200406a8705184e06c409481b7153e44446178a7103b23be20dbcbe90e52250c4388861072e0a8c9f9887311f646ac43c886f0f6608644e389cb0a4618e4a0891e3236e2de430b86190d321b0c29d82fb11ee4ae4123912f0ca2233459f884b04ae24920d8cbff1456250c438886127e60c6c43988fb0e52))))) (q (q (q (ReplayFast.packedGroup 6 0x20446496070d52511a12ec04d2585095e00c8f412552034a128c04d230108f62478b06817f02fc74583a2846f00841154029a2fa00a44118563156108ae026868a83bf1ca410441cd879608aa09ec33d0dba077a047c633011e109a05cc0190bb1023e00c875d0ec606542a986c907e901ae124899c809b18bc321804d0d061a1400c834f00d6147c010834280d717cc45c89c2809b190c317863b00322524026801b011e02441288165084e3c2400991190b8e3f942c1823d064e01aa047c643009a006c317863b003202e4279829f084e171c2c1813d06ca519c2238249011d04f6317863b131902e6317863b02ca109c2e38065039a0972026c427215601342138e2b0c8605945e185c700ca446409e84f32c2a061c96a91b50172315c9d3413d8c5e18ec00c842702ca171c2c1894917863c24331911900ca04f40268e2b0c8608f41398015046e0b2c198806b80d6095c1204237827a05949389225046d09ce3448025012a4932026c427129218bc31d801904e609ec0b28bc3009a171c03291190cc63c242c182d3004a17c49269615012a08f213dc427027b04ec09e4273a156109a12ec5f30c86471400d825d088e08f4213425da38a0924321801b0be60a7c317863b0032109c2e380650b06023c13d89a505a638240128514811f019422885f31292006428091f5274e49cc574940b011e253a12bc46d0872111c00c841302ca171c032825703e20d7c12e8bc3264e274c5428d47092d0976317863b003205942e3858300ca0b4c12482a084af18bc31d801902ca171c2c1864305322344352833109aa25cc19c82a10171073621280190b06073412e423d884a18bc31d801902ca171c032823709de108c7b1836505da229211bc62f0c7600640b285c70b06019427d84e9047a13ec2128f4b02ca18bc31d80b3215608dc12f8e0f198a521c8159033145612c44b19310846f05944d29466827b1094321844b003604f411b84fb09d20a84317863b003205942e3858300ca08f66ca832704f108de00d842502ca13bc19a413d884a059403285c72c2a04f466788a484670dcc9f841ed831a07b2116c6ed0cd5084e52996eb12a100a616f874d0051083eaaa84a3277648020fec42f285107de3668bd883eb091c4bd41ad8f6606b45b8415782ae58f4ab084fa8227044c31041df86d62344617933919c10766543877a83ab565c50441d1842e056c4fc860c836f18f48cd92ea83472fbc10440d180321b9c3c080d0832751ec251834283231ef41e7859f07ca088c1f193e11c1a1e243c3878b03e6064419c80070326001c2cf8019004e37bc007849308ee445c2ae841305ee11620c9c9cd13ce114a0c8c3e303de0f943c387bd079e38349f091f300320d140c883a70656374c607859f09363b842c14191868a1ef41e783e50f120f8c0f8836d1c1a07f43de83cf07ca1e241f181f106da0d140c9824928a207cc3c593e123e65aa411181a3066e2f640c88173105a1094007879d23b106466f78b870032109453495190321068e3de83cf07ca1e241f181f106da0d14a2881f327c247cc111859f00320cb465d80271bde2e1c2128a6925ca06461f381911c66283c0bd8ace8327167c2eb952104a106467558e571d7606847264121884a0f4a08bc1d925d50446399877e81eb0444b6640c7806e08f41fe40bb8432283a02cc59101dd00a62c98622804301642ce80190042109401480f50da21b3c0ca80c7017605246008a87022e0bd205dc0c70b3a00640108425005203d436886cf0e3e048405d40a38012028a090ce3b029e075205dc0c700b2167405d80190042109401480f50da21b3c0ca81210322045c0fa4191817600840ca84250052167400c80f50d9e1b4402c80c705ea04863bd8c00818f016438f859d00320084212802901ea1b443678c3880b3167405d80190042109401480f50da21b3c3528e3b00b2065438f824704920cfc467807102420c3406384492af5048671d8c011c5e075207ac5c5093500a6014802101ea06541104029824203d401081950be609f405d80190e3e06440c984cd09ee1b4422c844f0936026421d91f302e6068c21e80291419068e2498c2105ba348430f96ae832706440908059084a006438f859d19c20f8c11181f1142a13ea0c8d6a9024105ce0458432824300842f980bb00321c7c35985cb0242003c9ea8173029259645f5912a82e718f43bb91bd07021c3a090c5cb0d661c7c05d80210be6003c9ea863d224207dca96821307be1c3c43a8381120a46f438584f30dd6536c61840f5804206542f9827d01761c7c07a84cd024205cc4f384530112224c6708545086606440108195024205cc4f3845301ea133438f889319c21d941f2417381ea1334010819502e6045c9e74173859e048407a80210bca06542f9827d003216743a187650b0a091c2fc823729f5048601081950242114c0b9819305d60a5a0c9c0f5004206540908453099a1c7c2ce81930dc63384a5e8d34832700840ca812108a602ec07a8545011210cc2f9827d2d52064600781f7259505ce01081950242114c07a84cd0be602ec00c871f079e3a0412f8117014e1d942aa85db25220b049c68cbb2701048607a80210bca10942ce920708921a9458880ff848e07d207ac059004210940ca80190b3a064c22c844f0af21a84352808901fe) (q (ReplayFast.packedGroup 6 0x36a02ec16500c201745ea818480bb024c03085f302ca10942ee85ef02ae01740a5845880c3024c03085f302ca10942ee85ef02ae1f64465415786d209e2030cce3012617cc0b284250bce17742f7804703b2061c3c4878b02ae133c030827704f238543444061859e001c0b285f300c2113c9e080072b3a481c17a41878be605942ee918104ea4abc0b7959d11f20f5a0c2c0470b7a17cc0e281bf01ee19e435e88330d11052e07b89c8812713dc2f980bd02ca16f40a48021027e052c4b888eb097e23ac0c381850292114c22c80930a26069a25fc1a52526497205ec5f302ca16f40a481d90bce12fc3c5878928260b3c05e804709f204fc15d92db07da488a15dc5f302ca05240ec9413059e08dc05e85bd04ea4a0415d44bfa30209d471688f91fc112b69dc800e8943086405b430d97e61d6c5f842e59f9201d200cc0190619000e00182e480d7006403542578006095a02dc00300b502ee00180ba82e7000c0b941b7800606da08bc003022d058e00c81628473000c11c4229800608a2008c0030021035600180d483cf00640f3449b803215aa146c0030519076600181d88857000c215402f800600ba204c0190811125e0018712826f000c09b449580321452038c01900e1124e00c85c4891f0064559448d803212820b6c00302d9122600186c089070064a3e40b5803202d218cc0190631098e00c826289030064373447d80321572180c019060111de00c91c688db006424d446780323392232c003128d01f6001807c800f000c003444580061e6a210c0190841110600c8dc2887b00649bb439d80060e7221cc0030eed10ce0018c508863000c31e441f8032216a20dc0192a7503a600180e887cf000c1f340278006009a20cc0192a31105600c95388823000c8de440d800632ea205c0191bb501a600c806887fb00644f843f580064e32069c00301a50fc60018c2087d7006486643e1800644821efc0031a110f6600c92ee878f006437e43c3800610ca1dcc0031ba50eb600192ea8757000c6f443a38006286a1cfc01913410e5600c8a7a8717000c4ee402d800600b21b6c00309250dae00c873a86c3000cb98435f803226f21aec01913390d5e00c899886a7000cab943378032265a19ac00327a90cc600c896485ab000c34842d38032257a15fc01912b1089e0018226854b000c507429980062842112c003144d08760018a2882b3000c51b4155800628ba0a1c003145904160018a348203000c50240eb800628aa06ec00313e502de00189fa8167000c51040ab800628e2052c0031461020616a80a51981000e97c93e1016602dc001872d01d65824040821d0155020600c89ab2b3a000c04080dd0bda0a62075c0b3000602dc00c86fb1c52037405980b727c202ac25f821c81bb03742ae40b7800602cc05b93e1020a05646fd8cc4816f02049f0810502b217d466240b381661c1415f845b044a020413e8143209203ac05b800e81670b4c15f822501024f8400c81052c46056455280b306620a54080936718763fe49d885c3054a0552198c08104fa4b2a059d3e1001e000c05981591b950a9615283aa85a70afc00182d306620a6600c808102b20a6412584272ab2451a198c081003217b414c42d3857e020400c82d30bd60a6604089ab2b3a0a64a9d42d38e0a089415f800308b6020413e800f2092441c075c00f01d612042ab42bf844a02ac15f40b78006441a055c10501020cd408080ab0dee36e405b833081574d9c080808114ce4f8400c962305a602dc055899d0006412c19b829506c2491c87f43379d0e020413e8fc51c2e40f219ac08100320404150829f015601ac79b8426866302ac63b42bf844a02049f0800f020a056466285f50006441c5e74225a7c2588c562421dac4659aa0a1c5f5010104160018081020a050c14a902b010209f47e190391c2e3a120a1d02b010209f45734105a68e588c0598b8701024f84007827d058e120c81483bd077208745724081ac46020415f81050102008400181590202120c112821d028602dc19a84f51aa1050e0828003201904169119623010200840ac810514d6298438c84f525f205641a588cb08fa58143444105ac460fac5c48b0907062ec206bd02b1eda0a2c74440818202020400180d7044a588c2418b0881af000c04096231612035c0a18104846b12a4097848d1e3d050e00780b30102000c05b92f9169605640f881c7276a4a1c19a84f5185e5a1452b871502f619d47964081a5f2588c198833701022ec41bb8b5a81030d4cb118287046a0cc41f58ff5069e050c0404353866e0a1c198962302b229ac8d2929c866f0cc419b834fa0920a44743433786620cdc1f5834f1fea2b54ae794b0869f05644bd433786624f8419ac1591a8d0cc6143800324f6003c19890392686003c075842700ca171c080902b1d0a40a41a98049011236c417b845b24790cc681c80b32c464d145c3432d8b3e17da195cc4f18e6487ca48430d849e0f3ca4842f784f21c044c241ed878e07b2177c5fd10fe220c44588e7086244fc27e951481f70f3c07d8b3485db08ac5a542e7803201343d24237803201343d2823723d10b9605782270d790b761be925285a705645c142c7a05640dc81c86811d090b0651e8bfe857f167caec4299886e500a141c17b22a509fe5c4837f16d909ee3db8c4a84e7) (ReplayFast.packedGroup 6 0x3a1481590391e3e5b7401a910081a7034c115825d03ad07760a481d9000e02f411b804d05ea07ac0ee88031b020f5c11541dd800e01340a482f51c7a0b3ca09823704ba19c416685f903ba25dc7b5904b295e3a1a0eec0070686097493d802b03ba0aea05ec237199249cc0f580bd0462006c1a5423185d60d2a05ec04d017a08aa117ca950cbe2b8a116c241223108a6150927b05d908963328614827b04f43b94207a40619f2102d3db053107f61a7902883bf0ed40ef41ad8ce206b20f1c38103c507de62c860283cf009c396409f813e495a02ec04d00b907960269292828b15a40a241dd8f3208120edc149150d07260bb8238838707c41aa41a7809a2f520cdc04d0ea9065602681da830f009c6004185800e29920c0c02717ed05b6254826a80a713040294163859e19ea0abc59d149505562b48408828b15e424941378292072207ad1c900c60d12078c4bd1961037e158839e81ab0f2411640d184220a92052c02d094205b204fc0df18e9023e8e78f6d20ba3a2436294250485009e04780d5004e1b7c02680a4804f0344047890d009a2f6407891f309de009c04f85a304921934b60860708a201f420683c304ae16a425384d5032a109a04fc027011e034427b80f123e60134007890d013e104413e84a9215603d4026807d2ada109a07acc7b2a2605ec318402781aa023c27b804d099a009a04fc04d17b25b3404f842521560a7c2d18cf50492571c23e806924e2107c0a58cdd03f60c94666845081e303c404784f7009a035448680f5001e125c07e902881eb03d40268c0881eb03c402680f50862003a07ac0f1011e13dc06a804d01ea003c07ec3350702104207ac0d5009a16c4078808f01a213dc21c87c1121a09f4254861720565a341f7921d10ea3da448285a319ea0bcc3268ff70dca17e4007822f066a0fc4114893b0e1a1c4443f86b7040d03c604780d109ee013406a87c1121a2f64b66809f082603c407a85a304920bcc23e841f0e0607ec1008145253e130c01340f5809a027c85580d081e3013404f80d50f820344486879905e642aa06ac4f5011d034648680d1009a023c0fb80d5095203c4b6680f509a213dc261927b01fa18c44dd951281eb2ef41ec40f181a21b7c04740d5809a258419b81fd085e03d2068c08f009a13d4052c4f7004d023e007890d011e034402696cd014a166c212883d2ad230449059505013e0cd42fc827d073a417486890671d3241c480485750106180477b888f1faa0dec7be40a5814a243404780d1009a2f64b6680d5084e03c4209841702aa165c9b1807924f611342238b4b026e11d40ab8be30292050401383010929055e2918547112e07720aac90d011e035421380f108260294068804d17b247242519201002e5a941a340f1921a023c06a8427014a034402683ad24f60a1c9b1940b23910356699829f01aa109c486808f01a20134b668065063a585401340d5921a013404795c72a0a193405280d12d9a027c209841702ae110c93890ab03e6080466e815509f630bc2518462814b2434047804d17b20294212800f07be104c20b80d50c9a055c034844303e603c414f8365002213ec0aac441113503c61ef83ff167d035605284250b4634cc93d8b3e814b023c052800e81a301342d082c8814b01341ef809f8856058c222408f921a013430b80a7030a037c068800f014a084404f80f1184e03541ef8c2902aa023c9f383d3051a2e7422586570a8612ec5f485cb18ea196c5ff4155809a243406f800f01a20614052809f01e2309c05380d518521ebc1ef82110c2e104c61184fb0dd64c3c5ff83b708ba0ba459f823b215503c60788ef11dd212e425b84ab1d923bdc7778b3b011d03c6053840d03b25a8c31a8551011d029606f80a7121a013407580a508a20764b518961011e1b3c18c40a5809a04140c280d101d65aa4059938f10f221bc1db802d0c2e10a407880dd09f213cc0ac81550dd6141422e80a5020210d411286552cf6172c6eb40f1809a04140c280d101be03acb5480b3271e21e440683b7121a04bc07882250336253405240f181a203ac097804d020a0614b5480b3271e21e444e887510020edc01686170caa59ec2e58cbd009a041432a863308d236840f28299030203c41c0815881a3003c05396a9016e2bb406f890d009a0f840cd80d12d4601e40c381d909c213c427988a9072247920cdc0a7086a4a84343940d033e18740c34185830a003c06f890d16f213cc0268b87014e0f9c068818780f25a8ca6781d926d10616486804d170e29a40078b7907ce5aa45b68187030a2e0c1be85f51611061e06f804d206a40ac25b80d1207506161318b8282af013432695c72305052eb9283c305410476336961081e319140f3843c81d312b479640db99b24db47f040a984623c7a049c1650be61774279809301b609e400e804d04ea1d54848802100ba03c405484ef084a179c0308bd5062613b4074840b1af6113c0e18f4c81d3089c33c85170a8e047206dc16509de109402685e70bba01848ae8aeb1bee567c357836b0cba1a343df843b0b02102c22780e9044e0a4a049c16509de0084212804d00ba13cc2f385dd0be613c4030819b0126457457587011bee567c1b586af0cba1a343df81e10b02036c7a683b90186354206dc2732575024e02682750eaa3312030c22b0be6))) (q (ReplayFast.packedGroup 6 0x4c8c3578de10036093c024800f082a13c408b40378066001c01b802705f2167c0258425004211642298c0f012a0ce401f84f9072a17845d780db06e23d342888168807f006c019804b004e001c22c84cf006e0be4607859f079e114c04a8425048e39ec2eb8de7084213ec09f83170832061201bc01b004e00cc003804b084a00848dc8339052a17d40c88453162237bc7d68459099e084c4d640338036109401b84cf004e003c002803f008a0b3c010877302e20fc4227845b0066397c7b68f6f0072548c8e580570abe4aca022c02708b100fe267807d08b100de00d800f084a009c010803f006e076405381cb008a3ddc0b88f7d1eda013425b90ff184e050c1e98502806f0b3c01f800f084a009c0108037009b001472f8f7d1eda3dbc0ca80392396015ca78887f1106157c2fe87c511ce103c7b8862708f611243b98f77096e050a01fc027000a003c2128021007a00fc72f8f7d1eda3b348e588890fce241c7b082fd0036003c7b683d31e9a4b241ef4037859e00dca4140338476112402282cf00ba00cc028804c806708ec25480332a15017600780050b2608ec010927b047e208447392cb243a4914680905880a7003c11d82290cea336a026c079006e542a022c0470476076405781c5037e013400781d9037e07140ed80050686008402293b50451013611d8afd067a20cc015803719a5011600d91f3014e11dc1a1883310c6008414d802b277900f601b8045009a520c00d823b004249ec1508b4b000a003c01e81c6809b006c002823b1dee00841478ef3054203645a540458476249a01bc005008a3a2401b804d20ae1d2c029905128c20b7c81e4053800a011402690570e963a2401b80330476163c35980811ff6116481e877322fe0b7c41188ed08d6415402881d903b647d481591f303a9014608d86bb00c60d0a026c005008a3a240268ee91d12003c11d80d70079013601b80050b1e072c22481d920a20b3c2fe82451042239c450903c808b011402681cb05860762026c23b124e517a022c23b008a01344938c98809b011411d84b71372517a022c0050b1e013425b8051047601141228825110e243c749405180a60012026c01b047601140198005184e01340288c9900a70b7c823405180a231343a58c99110a1a4c16788c5242a076427e81a90a61013611d8045000a01346268c990d2e0b7c822404d800a41f47498c990c3e1dac81a4033847612a426784c5006601140268d1700f9013611d80050b1e100c64c888505c226e44768bb71ddd00ce11d80050d66415c82a874b0d2e023c81540059d2e014c02e833f0066001423790388067014c02e804d00c2423c02e80052116416c8aa88810f9240e4148942b20ca014c0038ef500664dcc2b0884d1fa62214476918f0096508c35f8fb7095212c43a190872102046c270940b299e2c0c0078b29270e14d45e6904b00f60e8c64b406180ba0cfc029405d800a3b140308f7a809b0ce48124005801e416c01c85cb00a60084212908f20ca165402b804d080209f443f8889020e1f9c02e8007067222e477a8b2920724094167878d0d320014668405d8b9601347bd828b2071014e00d8f2f1d2e40e40bd809100a60a44142908b1fa600841e784f509f2322c54f4055835210342a8405381223cbc74b903902f600d482d805d11121f7ca3f807520ca002c02a82831fa6423c2e380210b4a422c8c7904b0996421c54c84cd2102070c351833b281615442708fe100d2014c61781232da624bc6704091a0723dec048908b1e5e153c412888700b9024674b8f2f02f60084847940100ae10948324061a43a416a02ed05b1e5e010c8ad908f0042422c8c78400809b422c02b905b00720084847859508c252e42008889104e40e438a82431ef6001c594401b8456024402e8ccf0042034c026801b08a617742f3806101d609449398f4d240e320405e8327012502f6026801b00c2024402e8ccf01d649cc7a6802109e6034c05e85ef0b9609744c4810281d7069c010805d02ca034c05e801b012217bc007825d166a018c8e481e123ca03aa069d413012102f627b8090812717bc12e83ec8123006c02680d308a601846e394eb04ba02442f78d4727da03dc0498e8505b602f2069c09104ba00842f785dd0126006c0268165084a114c22c822701a62ccc0f281d705ad0246b5485ef01a6013400d825d01ee11640cd8021099e02441a540f799c6013400d845300c203dc0d18dc729d6116416784cd1f59068e2f780d30f6e0b9c9a4804d00361164229825d02ca278ca9a8b3281ef17bc12e8d46812708ac0b281a30036029c0268459012603dcb2c879e83bb093412782711fc1075e026827a839f018c29b41a380c217bca52410398522cfc5ff80eb02061bac61141959ef63dac3a68f7c827711247fe401b8276006a05ecac716122e2c5b68b892a9e0eec43a8873054a241447d806f034629a427b8b788037006c27b80bc8037006c12e8ce31a8d00a6010834a8037013481c902b0b223a1411580bd0952097433885e70c5a220c4738029003646c416785de805308ac8158e85017a12a401c80211ed2013481c8671207600a481440bd846e02f411580d3812613ea05ec23704ba504c05e81dd163a073c06982cf02ca08ac0108195034e2cd40eb84490a8e018c29041d784ba013433896a303c2) (q (ReplayFast.packedGroup 6 0xb1c8aa8d7710fe22042d685ab020e1f242ab87a9008640ec386833b1206405c15784ae80871d3481440018b0e001c074804322aa00e443f8889110235dc1c481070ff61f242b085ad0b56155c3d48709015205ec2308a990142000400590830a56204c25484e109460c82021ce511d32010c38484bd051103a62c3801f0246001c19d80e91d0e39447418043229e043c6bb838910fe15841d9945a81d31694359858722aa00e443f888911020e2408387c90e86155c3828f8101d23c8489d8f290766044a074c17b153202841de904480af001c74a9059206e3cb42c8890f02f6222482482d9014240140d483b880ab0014003801f001e4ed40e380e90cea00d40bd90592396164444484610016015c8a99063211a2a64050805520fd055e007829f025a055c0b28bbd2872001c00293b5038e03a433a817b20b23f440a993fa82cb0a7c096800f004e001433a90590b2205920abc29f025a003c00f81570cea24340024157859e04b482c890d02ad059674a8ef307523f420abc0050b22003c33a81c71de6219c2db8c96828747240754117822e016c78f40fd81b2003a00dc01b01f904fe00d832c8277006c19540198036006202dc01b00b504d600d8190822f006c08b41318036309a008c01b002104b600d8b4a8247006c5c341158036125a086c01b07a1042600d9428820b006c1e741038036261a07dc01b086103de00d841081eb006c1f040eb80360f7a070c01b0759036600d836c81a7006c63940bd80363a0205bc01b2a5902be00d83348127006c90f409180360872047c01b1551021e00d81048107006c604407b80362e92038c01b187901a600d8c3e80cf42343a6904880c319d4002405d8cea08a201fc2f5003f007c495803e809b0cc430a8fe0803f091c00f804d05e2001401f84a905d6001c167805d1e621d34030405d803e01341788005007e12a417582cf00ba019c804905d0b22010c944840510fe220c897888b11ce0314224800f20e248d423d94c1016d019e00d82cf05e20bac01f801f009a0174002874d00ce3fec2ff84492252003c82888e507f20fc2033c2f1000a007c026874d059e0bac01f805d13fa17fc2fe813a80bb001402e85630bfe3fec80490030086313202ec171000a12a402e905d0b22010c8b2840480bb0014254858f13fa415c74481b30c5223a43fc813502f640aa026c2f1000a00fc1758007059e3c848268ff90bfe40f4026817113f901368148ff9000e3c842548523207a356c04c8e8702f6163c316828301e221fc006800b02160434897914913a203341088784803f0bac01f80490da20cec2d28007003e246c18a81fb04020132028c0672069007e175833b00a2012419d80b1003e0b4c1b3401f85e20bac01f80c50162017402486d10db20cec2d284a9000e007c0074067a0523c7c80b902b021e2c7a00fc005059e019c00f90291fee40acb1f85ff1b4a143c56e93b4803f006c48f81b7057e333c1ab801e80cf3fc404381092c7e3c847439029207a05ec700405d80921b6419d800703820f8c1f281ef03e207cc3c5800f00a2007c0268ff0803f006c00f846500ce0a1c20e942880a3006c07d8398809b130c093403f800e012401f85a500a2017402680691e42091c0f382eb05e20b3c038800e80d31124216404d807e0174b54824706760bac02681e7014e014417886b300920b3c034807b0116112499c8d6500420fb400d9037022a117a03dc2cf05e20bac01f805100ba091c00786b30b4a029c0f3804d06765aa40348049000e01c600d86cf2d52029c002844f0ebe1d940ab807107c206dc0988ff720564ed41b7407186ae01c411283c707d626fa034c0071e363c7478f838d001e006c05281b715b2116c41b8f25086a112479582c1061a5a4a02ec03f05d601ec02e8069018a151ca62963f0b4a1ef40e983e280d300fc03d82f1000a0bac00382cf1e4240f48088043004201a4824405d807e014417882eb000e0cec00285a50c6a10b40e1912728aa1ef4617824700ba0aa481a84f9070901ee01f833b00a20bc400285a505d6001c16784490c6a00840e1912728aa1ef46178247085a017482b9003210a3cac02185ff00d315ec007405d8ea2017425c8ffb20365104815405d9e363c74a208f1e80a30bc4002803f00ba014406284490036309c00783df0cea10d409680212109014602e805105e200141758007059e1d0c053844915da01840d990572006010ca8d40619e463c6c2c88b0080bb006c61382f1000a00fc1758007059e003c33a80c5089e0084074900520da4164041804305de1012028c01b05e200141758ff90bfe001c79082cf207a16440218405018a21fc441888b11ce18a43a18051208e04b427e9459208210d41ef800e80a3151c22484fd28b24102026c33b244100fe01f82f1009a01443b995b70036001c224800f07be333c4164051809a031417882eb059e026402e805102e10176615804d800e03d401fc0c505e20bac01f804d00ba05c4615405d85e20bac01f804d059e0264028c4490036309c002800f0cee148c2a383df298a14d400d83df08b62bb45ff8af3257a410441b8ff8809b006c613800501321dccadb81e70a4611240078aed18520f7c33b8471105a2a7c20381fb03e647e48e98bff03c64af42098be4807f091c00380492d4647241a280e10c12) (ReplayFast.packedGroup 6 0xc7a01fc03f05f1002e71e800a802f3c7c17c800520523b940d78016808f1c141df8b748073018c1a3403580020184091401b8002048a009c02700c1002e00583e48007045c0754001804e000401080390095000600080030696012c167807c8007012c00090ff011200141678047009a004c1b0900d23e605c403c80350006006c601838100ad011e026804b000243fc04482cf0026011c1b0811b0326058c0e28ff1036231f452c80e304150136002803500060134098861f18550136000853d000a4aec16f92648097000449340358002009c002800f006a017403b4035806a0004010800f004e43fc167812109e613dc075803ba4a20d1201cc2cf00a900d60a4802700270004167892707ea43fa000c013084e004c0218001000e01942e380271bde0b3c025833908a6303c8fa809513ce119c0fb83a5160631149aa8791065d004e01b8001806a0124009800120763c7c815915b110a23b41679029068a009c909800505aa45843a681a9206604943578dbb206a230c27e8da72cb500d6000802723e1004e009800300020b3c2d2833b004e00148f8921300920b540d480179e3e405c087902b00a233e405a93108027000401382cf23e2484c02482d5011204da000c027002e004c0248005059e0004010912306f604d413e85f5001e0d1401d80351e4200e457f403582f600d417287d50fb61f7c41488ed1112472c81e905d1ae245841a6905500c6331201dc00f059e3a1c16c8e7d00730b541e980a7022900060098049000a0b3c01c82d9000209f4a1c8b7d0076013474a8e891c163a62026c2cf02f60a4482c9005211a0b540d480f0807739441488f2c80030004009403980260d3c000401780260b3c212805480270014009803900b6005c0bd803500763bcc7738587001e518c33a890f071222241de80a08077001402d801705c641242c3800500b6184c803946280733c841718ec8802f52dc1a740138026001421292e128c6164402d8039080222243ef8105084a3f24007801702f62a2c3c682851dad00e677582e3207d005e08284250ef22b3c7e4807280271ef44938039059e00146f7833b23e2169419f86d500421c1401d8dd50026005400b804d050e5bac096861f261a260c5df92f2809b1b2c36c8021059e4d4406480df0ae2171c1fb82cb18b249b427c84f1015605d41e682e312d100ee01c8def067e008413e829f0076123c05e403b9bde00e48f880210e0a001406f85c709f202ac171803b20923a1c790903f0b0e47fa01cc03909f2000a01cc7bd124e00e48f883390e0a0014167805b09f213d427884a32392006c09882d102f6015c5bf8f208073001404b892728c61c14002804d007212dc25884bd015212a4167859f0bea13c401b91b902da3ca46f780150c562a040c040398b1e03a447e888723c2100c01c8e4481d3163ca11855b263e187c3a5813109824082055c00301560cec771833f1d92043c77386171bde16940108ef30b0e3ba49708b1f1de202d477784b30806043c43f8889020e1fec08983b1027102d626681c30d463e0427894a91266081c0128a830ad902ae30b8926809b185ca31805b0c2e025c026800f22aa22043e491f105221c24a5140a99de20b8c823408588b636c202dce4505c63a1a026d1db2091006e551861f0261000e01380a900b6000c0138005014e0b3c2068489010a1b5436e86cf003650e419d83b9078605ccb54805126725a54088804d094a18d449091668037021405382cf00b612242068003004e00140558635004252a42a884d700360b7c21640ab810a1b7436a8103004e0b3c053805b091214f4001860501561e3c0d982a1157502ae0108085804e000c3b9405b804e000c405401b9eee01047878f6d1cbe3de47b784b92d621012001c0a7059e003c29f8539015610342448449003603dc334805b153e0f0c22196a901721394001401b81560b3c053853f001e009c02d83c3010a5aa400d9725090256da00dc0a7044e03ac07a80fb046a079c00d405b81560b3c053853f0912003c01380b501d6016c29e40b5815611241678027016a51cc87f90ab07a502d6055853f004e02d40078005026219d40538aed059e43fc03b8089004224d423983b717fd02d605582cf014e14fc244840d0a723d6c8e4802100a902ae01380a99bde079c00782cf2d5247c466280a9003603ea054c14d2c1255ac37d8e2903f611f2045d32f24520c6cb2a407587824a3a034c80d031a0fec0f64057814e310402b8027014e5bbc0348c0d0f660df41b98b4f17a617d424d86f7122e2fd405a8ba917165bdc8d693aa80af029c055405580ae003c02a8449084e014c93d8287000e50e4a9a8f6328e63624270814280a7015c029405580ae009c2138055089d015e13e800105410156045805324f60a1c0038049287201942e3953522320bdcb9993a70845014e0138005001e0004096867500a63de2021c28702ad0006013800080171e241ae4001800a001c00f8157001e01540968123084e01942e38057000240ac7448f23006a05ec021905d0e1227a4a51905511c2238ca0587f90fba217c03a838700160d34099811d0352052a021ce892056001c791817b0092007c19d903d05b23fec1dc8089014e47cc09b8c7106be29dc54d4001800a007c02a812300ae109c003800f00023a146a98f1f1ca6)))) (q (q (ReplayFast.packedGroup 6 0x164c41088e706661eec314403587aa01a45d3807905320864086887510ae00045aa801d1752012c5878247004e01b40118c5917223a1c18d837506b23e140ff909e803b01a45d3807f15960a6410c9313077621cc47d801d01022e7401a852b03be2e8c5ca89eb17220dd484e408189ee01e200ec07900fe2b2c989887311f6012c587800116aa091c00e853329fe2e8c3598940803b00040348ba716aa01ec14c807f15964c4c43c880d043221c4430887311f60eec0258b0f048e148c00e8b9510ea215c3a1806d0a8e27ac62c8b9106360dd41ac8e85018e3e1203fc00100f2194c5aa407980da29d203bc7b326260eec35c887510e6241447d870b0efa0822036c069053201ec5d38d1b10e2218443a890510ae20041ea800116aa01dc5d4804b161e091c1c0802712562e7464f81d117422e44abe8d9922ba3a145ca91ef15960c6c036909f1f0a0e4c2c9808080ef01a410b807b078a012c5d38299131e262c1c08d1b10ea21e44388801101a227403c8acb2bbe0eec5ce808b174614a40c786a72e525bf403f809d09de01dc9558ba081170a64013807b09b214cc045407980d20a6403d8ba71a3621d448288571002012c587800116aa091c1c0802703d203145ce82fb193e07445d08b91012255f45d1946f00f10246abe915d172a0c6c1d793d912850076394801c80d313d40f38ba900962c3c27884f9173a01ec14c82190bea009c0008b5514ea2e84123815d053a094c0488b910dee0c3c6dc8b95075e250c743887910de1d645d18a9302f63c840348193159602b429d814f12960bea048c37304665074296408b88ae2e6a00ec08b0d66478a005c00b044629d2005c00b2d522ea2005c00123e6072456587bd16aa2e5403d8ba7076a06343d5872900962c3c01380ff048e088406182a300160e5c5c8834910c9005600a801d05722a3a044c7352422091c1a594d506822c7436e82970652036c1348ff08107009c123880307c607bc66c846d0541012e13e804a80cb104c2778082809701941118205010a01940258299042247cc565404b80ca1ef4032807b0532009c01f8005161e2e9c2e887ed17363a54743802101a6012c74c82cd0e9a027c5d4408580022d52032c085005a2c3c14c84f900c90216016807b0f662c3c14c8ba7043217441bf8b6910ea2414b768ba109e6019616e8a74808b001c78f40438b3e025201ec02f001d00de01b8027007a00fa01bc03709f200042fa8021084a13d400780d916f205149f39323072a38b43de8a60807b000401e812101f900f61b184f5006e08c41a28363084a13c40078c0f09460e548e488d306e203aa01ad31310f221bc40683bb0a561c9c0a396fd096a1522004c303264a0c1406686570121001e01e800700120112006c013001d002626780370002009c002803d000e0ce400780430012004c2c38131001a02242138881110601943e488e70c4e18942af85d30baa1ae413e833f045a3a647d18084801b3a240138035002640ac148824702590026013803d000e003c01b8339000a3bcc811903710ce41640038ef31d2a00042c88c9701120024006887f0f1a52e408383771a0e0cfc8464089ad56243c722403d804e00dc007822924f6004c7bc80530079020e23c88a880671984041803309f5020e27b800103d229aa019c4f31a8d00b601680fb001d00b60598033166200b403784f9152900b60008b6d0066079c6068083005a02cc5988097002214ac27c8a95025e02245dc897b02b605f43f487fd17b646ac42a828126f62e5a044c1e7181a02ac097852b005a02243fe87ff115e22dc403848b2452301c4f58bda810702cc1178215166201bc01980a9010603ec5fd91d10fd620040bf815d015713c4602408381062b8c0a78141006600dc055833f2ae2107a055c03724f62cc2041c033045e02cc598806f012e004404184f1006502a60198097002213c4094822f01662cc403780839d0a12a40008b6d00662b8c0598b31045e01bc0bb802712f6020c61784a3269a0cec72a409789ea00ca041c16b02de120c8954033801e00cc041403982ce52b401c847d0276039c0728ad3050d00e62b3824f24f6042401b8038806702a404b8b3107da00045b680fb004e13dc5ff80ab06a200cc010803980724722055c167003e093c0e78453086e234204bc0a902ee08bc6058b310ba203ec05596e5180a1bac88f80fb08ea10a4b728c0524f2301c336800116da2424481886f012e4a945ff892b181902ae05980a918162cc42e88b970cae02ac129892509e6210c60289050dd6447a055cb970cae02cc0548b311816174405589251086241405b96ed0c7d02ae598828701a62e5c054800116da03ec22d82551772059c212801922e502a60598b311a8e494c54a40a1834a38944f583da812f121445788b709b61414203842908e1025600f91ae81130574097817e80fb11ec00740798a76115203bc0ed0fa205e40858c7880e7048c013934680c7195c1e587ab0e520b149d54061a98a279c5e64047808e4d2c5ba40498092087a02ac0c10ccd012602491f303b1012602a804923e60ee4030405580520152030c3ab2d720e9a028c539004e12349d1805080bb0a8c01f405b856600fa02bc5fb0e4e1cac8b74051886a4a846258539281a067c34394a8809b1ecc32b83dd124a0a4441f404b8162) (q (ReplayFast.packedGroup 6 0x13e0098f7c808b004c7b74041842a0112015cf6b0027009c003802b04760d1c010927b00a6017411d802b068e008493d812d000a000402f88250fba1f940208001001e004c0e38ef301e6028cb87404b8866018201ac04b16d900ae02b804f005500a60038028805701b401a802b00da001c11d834b0d4a01d40178d8704760d2c136802705fa00fc15b88bb01721b840f54075805e088c664800104762e6418b83110b42169c370969b0f3207ac95b82fd177e08f2036c23b0541018674381831d0900ae003805d04760d2c0158177004249ec27c801480bb08ec150804f804208ec027402b847600bc015927b0b3a00dc04940578002517c11d80d6808b0d6c1f9403d850e00be01e802f23e62af2017c045169e04040008b0914ae0d4c01e8045025a003c070802f167e04bc02e800b00c2033402b40618352062c0c7818d16922c9421a873f179a225c94a8b77074e12640468ff10186061a02ed30b24e22c94151839a80af01140d4812d001e00bc1538b3f0716295c1a9803d0796195c02b838f100a46ac3e8830902b605741298b192aaa2d1a02bc12d0cae00041a983b5164a124402b8b191692056c40b8727039a23042844057819a04b432b8353298a0a8c0e6815b09222c6201eca57005a0004022812d00ba2d3c5848abd00ae2d34aef803d167d015e0228a5700ba2d3c0168abd262621c48d58879101a0eec0008b0912ce040410b812d00c22c640ad806d00ae531444c8b492e521a9cb7e816125fa027409580cb019e080a036cb4f262621e4080812d226a2c9467481ed05460334067800b1dba2ce2030cb4f005a2af49898871235600045848101025a0184592818d093e01a627a801080c3015c19194b103f20e8202ec027005a0004022812d00c204045848ac100d214b443891ab00b901a60cc936d2bd6009c4bd964719fa07749a64061825a0004584800f018a04040138061006600dc824867507d23c1a030d4870201017601f805785460acc8ea800a808b029c52b8abd00022c240f3892b167e04bc02296a91a8d01460388383011d0126aaa841309922baa011c023261e079c0538b6d02462e240248b0906fe174481b81050b7a0424027c007069501260bb827d003659ac013800504a60a945b68b890246097c5dd826116b626b4220852d1e3e21d40d088571dca0d641e1831b0681008e152802700465aec5bc4023804613cc5c0402383ce4c3c5b68219021a21e44378875120a22cc5c480270dd6008c35987731b6e148c29c8b85125a44745ad960916c9008e5c48b6d0432048c22e8b0911b6015c12f89ac802b006c4868015001604b401680230cc2040402e93ca8047008c00d890d002a0014096802d0f66002c32b8b4d07960404066804912ee00fc1518307279621241ba869d25021b943748747169d012600a802d003624340058101025a1eccb6c8871235601748ea4023802a006c49580a7121a0014096802d0f66002c32b8b4d001e038455e8675167e0144b4984f3168e1bac08088b116920fb42a580231649006e0008b0909f213dc00a801b000201240538ac70016013c00580010036029c03080a50cae0a945b68b89019a01a403680570dca1df4b048fab2cd601d45b2405780022e245b682a5130225f400d81ad004e001405380a50016195c1e5870b0b96173c2e6829f04a624948d5884510e21cc402b810d170a59ac29c93ac80db0294481890b235621ec492810d04a6348cb354069a95a2de4359870900c6001c8e484f30946047c1074063800e054a030c4f3000e0a945b68b8916f22e0499092b4809f0a940668b6d171226b45ad8a630dda4dbc4584049802a000402481a9029213e410d889b09ee08bc4d6804b81762e2c5c48b5b16f21ae467b404980022e2c00a800116da0004563800b003600d427b8b79262621c48d5865709f20a945c4892526de01da01ac00116110056018930f002900c60188015802a000453440319a52005400d8015006a00c4000804900962b1a024c1490091012e5c484f317021bac3d5800b0cae13cc5c0800b079613dc5bc806124ee2e1201ac00b002a195c279803502ce596427b8001158e20c45bc8b8b17122d945c086b90f564b1201ac4f3006a00045b24035806200d40258b5b17a25874031404b819a1ca43d58657079600045c4897d13022e04b0e80d50ab222d4437889d108a13dc56691d516f2096c12c82ad0d72205496c857f05561d642e7848713b211ec3e7403580020a92018c001171500561118a57002a023a00ed1d527264c1200ac0dd0016033401380ff010600fc04c83e328ea0a8c10681f30ad215e48ea847d108e03dc07c400b810a012c5878015172e020c005401580962c3c000807916aa091c00e8ba92d5a01a45d3807900f62e7400e8ba907aa00045aa807f006247bc0118b9105320dd42968879101a21c40258b0f1d0a005456582191316263c03683c5011204a4220804f006a2e8c62c8539067a5b1201ac18f0a4e06e404d809d01da572c0af87d080632e741ea800100d22d5403f8acb00962c3c14c8219004e043443c880d00622e8c0c7852708fe06f2018c069174e01e403d807f159600045aa801d1752012c5878247004e00d45ca853902220204b62933906ea1b745c8816706ba263409e8031018617e40da8a5f194502067c2909f00be) (ReplayFast.packedGroup 5 0xa7a008c003001a05dc13e801b010213e427b8003000226b401a400d801a004400180071e3e0084000812304fa014c81d902b26460a542128e850b2a3f0c8168fc90c92456c2da887f0f8a01f42074011800600045c18037001b000c006800100e5003600180011706000c000800d01021ab2006c00d0542079c27a829f0022000c00086ac8023000c008871d0e2e0cec003826504ce01ac617839f004a07e40f882010386183c0aa86350a8e01540448196801b000c000812309ea00440068062801701e406c400980ba004c029804f008a46ec02b4003800600840038009000600dc323834b01a6002c00a83e303e2006402340158696007c48682cf0029002e111800980060084003800b0012091c017802d000600dc082801f121a0b3c1a280151a9a00cc05f82bd06fa0dfc1919218802b3c7c002902b1dca40a49918058801705dc0018037121a002400f8247049e0414069813f07fa16ec00283ed1d0a40ac7e4819c801300a4001c007001647cc486803f0076010400582230f7a0054486803f007a00bc93d84fb09ae07f412983e50f160f8c0f982a32d5212440458065000638dc0048abf235600e447780170b660562020c00b0446361c01e40038006012427d4015921a00fc00a803b915a03fa00ac00b044600f400a8e37084d00e6028802e802f195c0208118802b13d400596a9010602141f1805f00c207bc0f88015049e093400b833b0da23f8403a8ff11f02049a00bc0150016088c123802f03fa020c042808b2d5213d44868005010e0de43a6806705223a6200ac00b010a020c0368223121a49ec6c7955900f600ba005c0070016079c00a890d09ea00e400f824f09e2012c895804d00760cec00b8c2f03e90136034800a8097002c01c8015048e00bc0fe802d003e13d448681e7044e012c050925c80730054005927b2de200ba00ac4f90017016c00596251a8d002e0bb800b00b65894016801506fe0a1c12984f707da01c40ac8177002a0dfc02681bb007202ba005c00700b6002c01e890d00563534045803e805749ec150802e8017016c4869625007e017c005824d057e06241f6808b00ed002e486805b2c4a00cc005927b1fb600aa01ec29f0079021e4868053003e3b942548005059e3c7c81b8587205603bc814405b80a6007c4869347290e021a005c05b001500c617f8030802b0bfc00a401b85fe006a045c1510015022617f8928810b070400540839c1a002a040c917001501fe9cc800a80f726440054079a7ce002a03bc8f3001501d6137800a80db0c2c0054061856e002a02fc2b50015004e0098f6c80bb004c78740578026397a029c0131ed1))) (q (ReplayFast.packedGroup 3 0xda004c3831d09000e01c800b005a00040038021007e10940078015004a000c00480431f5a0dfc00d4009801600b4029837f001100e6005802d000200e40138037007e010401d968d276a127400a403b800200ec020c00b0002006a01fc4f90016000401780130016000401682dd0045000e0018120807b000c068403b800609fa01cc003017500de0018122806b000c563403380063492012c00301b1008e00182a4803f000c5c5401b80062c2200cc00316b5005e0018b64802b000c5c44013800629a2008c003170100360018b788017000c0088001001a05dc13e84250036002c00740118006003400080110046) (q (ReplayFast.packedGroup 2 0x1e1c3c483e303e21eac003827d003647cc01a803d2d52009c06686570062001400a8017003200cc0068f1f205213bc0d587470a9a004200bc0030002002c8f980350496009c248841b00d6005c21f8b430039003600080192bba0032010c01b001600040138033268d006e3de8002801f00a4015400b8002) (ReplayFast.packedGroup 1 0x80230006088c000801b000a00bc00a801300de0022002c00300025aa400f8003001e001403f8083052a0082002c0030016000400783e50f16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39809 : (runProg 6 (evenMask 217) (s39809,get4 s39809 0) p39809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R Z7405 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4772,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5736,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z6571,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R (R Z7555 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z973,(R (R Z4987 u48 48) u112 112),Z973,Z973⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6023 u68 68),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2885 u24 24),(R Z6790 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3854,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1141,Z5192,Z1141,Z1141⟩,⟨Z2302,Z6202,Z2302,Z2302⟩,⟨(R u127 Z3063 127),(R Z6980 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4299 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1413,(R (R Z5404 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2538 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3241 63),(R Z7220 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R (R Z7497 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z789 79),(R (R Z4855 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1809,(R (R Z5834 u48 48) u112 112),Z1809,Z1809⟩,⟨(R Z2774 u38 38),Z6658,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3689,(R (R Z7642 u92 92) u94 94),(R Z269 u38 38)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),Z5040,(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z2131,Z6071,Z2131,Z2131⟩,⟨(R u113 Z2943 113),(R Z6817 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1260 u26 26),Z5247,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2347,(R (R Z6240 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u108 Z3114 108),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4470,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R (R Z5495 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),Z6436,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3261 127),(R Z7254 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u1 Z43 1)⟩,⟨Z887,Z4909,Z887,Z887⟩,⟨Z1911,(R (R Z5871 u48 48) u112 112),Z1911,Z1911⟩,⟨Z2794,(R Z6714 u68 68),Z2794,Z2794⟩⟩,⟨⟨(R u102 Z291 102),Z3741,(R (R Z7693 u94 94) u98 98),(R u102 Z291 102)⟩,⟨Z1064,Z5072,Z1064,Z1064⟩,⟨(R u108 Z2163 108),(R Z6124 u92 92),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2988 u26 26),(R Z6878 u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4106 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z5295,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u102 Z2392 102),(R Z6312 u98 98),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3175,(R Z7127 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z704,(R (R Z4636 u48 48) u112 112),Z704,Z704⟩,⟨(R Z1523 u26 26),(R (R Z5628 u48 48) u112 112),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2633 113),(R Z6492 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R Z3316 u112 112),(R (R Z7307 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R (R Z7535 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z949,Z4939,Z949,Z949⟩,⟨Z1983,(R (R (R Z5975 u24 24) u68 68) u88 88),Z1983,Z1983⟩,⟨(R u127 Z2840 127),(R Z6751 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3799,(R Z7765 u98 98),(R u79 Z341 79)⟩,⟨Z1095,Z5141,Z1095,Z1095⟩,⟨(R u108 Z2217 108),Z6174,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z3011 90),(R Z6934 u92 92),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4210,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,Z5352,Z1382,Z1382⟩,⟨(R u49 Z2515 49),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3211,(R (R Z7188 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4714 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),Z5662,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u100 Z2681 100),(R Z6539 u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3372,(R Z7345 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R (R Z7410 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4783,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1782,(R (R Z5747 u48 48) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2733 113),Z6595,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R (R Z7563 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z980,Z4991,Z980,Z980⟩,⟨Z2104,Z6034,Z2104,Z2104⟩,⟨(R Z2907 u88 88),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z406,Z3863,Z406,Z406⟩,⟨(R Z1154 u24 24),(R (R Z5204 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,Z6210,Z2319,Z2319⟩,⟨Z3086,(R (R Z6994 u98 98) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4308,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1420 u26 26),(R (R Z5413 u48 48) u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2543 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),(R (R Z7231 u92 92) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u65 Z30 65)⟩,⟨Z811,Z4880,Z811,Z811⟩,⟨Z1871,(R (R Z5848 u48 48) u112 112),Z1871,Z1871⟩,⟨(R Z2778 u38 38),Z6666,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z276,Z3701,(R (R Z7650 u92 92) u98 98),Z276⟩,⟨Z1027,(R (R Z5051 u48 48) u112 112),Z1027,Z1027⟩,⟨Z2136,Z6094,Z2136,Z2136⟩,⟨(R u113 Z2953 113),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨(R u90 Z1267 90),Z5257,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,(R Z6256 u98 98),Z2358,Z2358⟩,⟨(R u63 Z3128 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R (R Z4500 u48 48) u112 112),Z671,Z671⟩,⟨Z1499,(R (R Z5505 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2594,(R (R Z6452 u92 92) u94 94),Z2594,Z2594⟩,⟨(R u63 Z3265 63),(R Z7274 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3543,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u65 Z67 65)⟩,⟨(R u90 Z904 90),Z4919,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1959 102),Z5931,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2798 102),(R (R Z6720 u68 68) u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z300,Z3756,(R Z7728 u94 94),Z300⟩,⟨Z1072,Z5086,Z1072,Z1072⟩,⟨Z2169,(R Z6132 u98 98),Z2169,Z2169⟩,⟨Z2992,(R (R Z6887 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u90 Z497 90),Z4122,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z5303 u48 48) u112 112),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2401,Z6335,Z2401,Z2401⟩,⟨Z3191,Z7144,Z3191,Z3191⟩⟩,⟨⟨Z712,(R (R Z4658 u48 48) u112 112),Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5637,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R Z6500 u94 94),Z2645,Z2645⟩,⟨Z3320,(R (R Z7311 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z146,Z3596,(R (R (R Z7539 u24 24) u88 88) u104 104),Z146⟩,⟨Z953,(R (R Z4948 u48 48) u112 112),Z953,Z953⟩,⟨Z2003,(R (R Z5984 u68 68) u92 92),Z2003,Z2003⟩,⟨(R u127 Z2849 127),(R Z6758 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z3816,Z7786,Z349⟩,⟨(R Z1102 u24 24),Z5147,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 Z2224 108),(R (R Z6179 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4238 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1389 u92 92),Z5362,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2526 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3220,(R (R (R Z7203 u24 24) u88 88) u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z738 15),Z4722,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5689 u48 48) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u100 Z2687 100),(R Z6547 u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3392,(R Z7351 u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R Z7436 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R Z4809 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),Z5751,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6608,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3649,(R (R Z7567 u92 92) u94 94),(R u65 Z237 65)⟩,⟨Z990,Z5000,Z990,Z990⟩,⟨Z2110,(R (R Z6046 u24 24) u88 88),Z2110,Z2110⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z6800 u24 24) u68 68) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1176 u88 88),Z5220,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,Z6219,Z2329,Z2329⟩,⟨(R Z3096 u44 44),(R Z7041 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4356 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1465,(R (R Z5439 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u49 Z2547 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3253 127),(R (R Z7238 u94 94) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3517,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4894 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5857 u48 48) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2783,Z6670,Z2783,Z2783⟩⟩,⟨⟨(R u102 Z283 102),Z3718,(R (R Z7671 u92 92) u104 104),(R u102 Z283 102)⟩,⟨Z1048,Z5056,Z1048,Z1048⟩,⟨Z2144,Z6104,Z2144,Z2144⟩,⟨Z2961,(R (R Z6842 u68 68) u98 98),Z2961,Z2961⟩⟩,⟨⟨Z477,Z4002,Z477,Z477⟩,⟨Z1274,(R (R Z5264 u48 48) u112 112),Z1274,Z1274⟩,⟨(R Z2373 u38 38),(R (R Z6294 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3152 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,Z4512,Z689,Z689⟩,⟨Z1508,Z5596,Z1508,Z1508⟩,⟨(R u49 Z2598 49),(R Z6464 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3271 63),Z7287,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,(R (R (R Z7523 u24 24) u88 88) u98 98),(R u1 Z89 1)⟩,⟨Z913,Z4925,Z913,Z913⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z5960 u68 68),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u63 Z2808 63),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3769,(R Z7747 u98 98),(R u15 Z315 15)⟩,⟨Z1081,Z5120,Z1081,Z1081⟩,⟨(R u108 Z2178 108),(R Z6144 u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3001 90),(R Z6906 u94 94),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,⟨Z1344,Z5310,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6352 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,Z7169,Z3197,Z3197⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4678 u48 48) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5648 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,(R Z6511 u94 94),Z2665,Z2665⟩,⟨Z3327,(R (R Z7317 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3614,(R (R Z7545 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z963,Z4954,Z963,Z963⟩,⟨(R Z2024 u104 104),(R (R Z5992 u68 68) u98 98),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2859,(R Z6763 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z360,Z3829,(R Z7820 u104 104),Z360⟩,⟨Z1121,Z5176,Z1121,Z1121⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6190 u94 94),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3037 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4250,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1399,Z5371,Z1399,Z1399⟩,⟨(R u113 Z2530 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3227 u94 94),(R (R Z7207 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4740,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5702 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2691,(R Z6556 u98 98),Z2691,Z2691⟩,⟨Z3399,Z7392,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4836,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),(R (R Z5824 u48 48) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2755,Z6623,Z2755,Z2755⟩⟩,⟨⟨Z247,Z3665,(R (R (R Z7636 u92 92) u94 94) u104 104),Z247⟩,⟨(R (R Z1018 u88 88) u92 92),Z5010,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2122,(R Z6062 u98 98),Z2122,Z2122⟩,⟨(R u49 Z2921 49),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1181,(R (R Z5243 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2342,Z6227,Z2342,Z2342⟩,⟨(R u108 Z3105 108),(R (R Z7054 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4454 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5462,Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R Z6408 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3257 127),(R Z7244 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4900 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),(R (R Z5864 u48 48) u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2790,Z6696,Z2790,Z2790⟩⟩,⟨⟨Z287,Z3735,(R Z7677 u92 92),Z287⟩,⟨Z1057,Z5062,Z1057,Z1057⟩,⟨Z2154,(R (R Z6114 u24 24) u88 88),Z2154,Z2154⟩,⟨Z2977,(R (R Z6866 u68 68) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R Z484 u26 26),Z4042,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1322 90),(R (R Z5288 u48 48) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u102 Z2382 102),(R Z6304 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3163 127),(R Z7114 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z693,Z4546,Z693,Z693⟩,⟨Z1515,(R (R Z5604 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u113 Z2622 113),(R Z6480 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3294 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3577,(R (R (R Z7528 u24 24) u88 88) u98 98),(R u1 Z100 1)⟩,⟨Z934,Z4934,Z934,Z934⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z5967 u68 68),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u63 Z2823 63),(R Z6742 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R (R Z7752 u98 98) u104 104),(R u79 Z331 79)⟩,⟨Z1085,(R (R Z5134 u48 48) u112 112),Z1085,Z1085⟩,⟨Z2204,Z6163,Z2204,Z2204⟩,⟨(R u90 Z3007 90),(R Z6920 u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨Z1363,Z5341,Z1363,Z1363⟩,⟨(R u49 Z2510 49),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3201,(R Z7178 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4696 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1627 u24 24),Z5656,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2672 u36 36),(R Z6528 u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3353,(R (R Z7333 u92 92) u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3618,(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z167 u36 36)⟩,⟨Z967,Z4979,Z967,Z967⟩,⟨Z2029,(R Z6007 u68 68),Z2029,Z2029⟩,⟨(R Z2881 u24 24),(R Z6775 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),Z3845,(R Z7831 u104 104),(R Z377 u24 24)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5187 u48 48) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6195 u98 98),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3056 127),(R (R Z6971 u92 92) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z567,Z4290,Z567,Z567⟩,⟨Z1403,(R (R Z5399 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u113 Z2534 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3234 63),(R (R Z7212 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4757,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5707,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6563 u98 98),Z2700,Z2700⟩,⟨Z3418,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R (R Z7407 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4773,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),Z5737,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2727 113),Z6580,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3635,(R (R Z7556 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z974,Z4988,Z974,Z974⟩,⟨Z2083,(R Z6028 u68 68),Z2083,Z2083⟩,⟨Z2886,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3858,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1150 u24 24),Z5195,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2312,Z6203,Z2312,Z2312⟩,⟨Z3068,(R (R Z6982 u94 94) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4300 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1414,Z5407,Z1414,Z1414⟩,⟨(R u113 Z2540 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3242 63),Z7224,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R (R Z7498 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z790 79),Z4857,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1817,(R (R Z5839 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2775,Z6659,Z2775,Z2775⟩⟩,⟨⟨(R Z270 u38 38),Z3690,(R (R (R Z7645 u92 92) u98 98) u104 104),(R Z270 u38 38)⟩,⟨Z1023,Z5041,Z1023,Z1023⟩,⟨Z2133,Z6079,Z2133,Z2133⟩,⟨(R u113 Z2946 113),(R (R (R Z6818 u68 68) u92 92) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1262 90),Z5251,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨(R Z3119 u92 92),(R (R (R Z7085 u24 24) u88 88) u98 98),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z659 79),Z4484,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),(R (R Z5499 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2574 113),Z6444,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3262 127),(R Z7256 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u1 Z44 1)⟩,⟨(R Z888 u26 26),Z4910,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1913,Z5872,Z1913,Z1913⟩,⟨(R u102 Z2795 102),(R Z6715 u68 68),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3745,(R (R Z7696 u94 94) u98 98),(R u102 Z292 102)⟩,⟨Z1069,Z5081,Z1069,Z1069⟩,⟨(R u108 Z2165 108),(R Z6127 u94 94),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2989 u26 26),(R Z6880 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z492,(R (R Z4108 u48 48) u112 112),Z492,Z492⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z5296,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨Z2393,Z6319,Z2393,Z2393⟩,⟨Z3177,(R Z7131 u98 98),Z3177,Z3177⟩⟩,⟨⟨Z706,Z4637,Z706,Z706⟩,⟨(R Z1525 u26 26),Z5630,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2634 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R (R Z7536 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z950,Z4940,Z950,Z950⟩,⟨Z1989,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1989,Z1989⟩,⟨(R u127 Z2841 127),(R (R Z6753 u68 68) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R Z7767 u98 98),(R u79 Z343 79)⟩,⟨Z1096,(R (R Z5144 u48 48) u112 112),Z1096,Z1096⟩,⟨(R u108 Z2218 108),Z6175,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3012,(R (R Z6946 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z539 79),Z4224,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1383,Z5356,Z1383,Z1383⟩,⟨(R u49 Z2518 49),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3214,(R Z7191 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4716 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z5683 u48 48) u112 112),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2682,(R Z6540 u98 98),Z2682,Z2682⟩,⟨Z3375,(R (R Z7346 u94 94) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,(R Z7412 u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4787,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),(R (R Z5748 u48 48) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6597,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R (R Z7564 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z984,Z4995,Z984,Z984⟩,⟨Z2107,Z6035,Z2107,Z2107⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z6797 u24 24) u68 68) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3864,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1167,Z5206,Z1167,Z1167⟩,⟨Z2326,Z6211,Z2326,Z2326⟩,⟨(R Z3092 u44 44),Z7026,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z618,(R (R Z4353 u48 48) u112 112),Z618,Z618⟩,⟨Z1447,(R (R Z5414 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3250 127),(R Z7232 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4885 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5849 u48 48) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),Z6667,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3703,(R (R Z7651 u92 92) u98 98),(R u102 Z277 102)⟩,⟨Z1037,(R (R Z5052 u48 48) u112 112),Z1037,Z1037⟩,⟨Z2141,Z6095,Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R (R (R Z6832 u68 68) u94 94) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z460,(R (R Z3958 u48 48) u112 112),Z460,Z460⟩,⟨(R u90 Z1268 90),Z5261,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2367,Z6272,Z2367,Z2367⟩,⟨(R u63 Z3136 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z677,Z4502,Z677,Z677⟩,⟨Z1502,Z5587,Z1502,Z1502⟩,⟨(R u49 Z2595 49),(R (R Z6454 u92 92) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3266 63),(R Z7277 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u65 Z69 65)⟩,⟨(R u90 Z905 90),Z4920,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1960 102),Z5939,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2799 102),(R (R Z6721 u68 68) u98 98),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3763,(R Z7737 u98 98),(R u15 Z305 15)⟩,⟨Z1074,(R (R Z5098 u48 48) u112 112),Z1074,Z1074⟩,⟨Z2172,Z6136,Z2172,Z2172⟩,⟨(R u90 Z2995 90),Z6899,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4126,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R Z5307 u48 48) u112 112),(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6336,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,Z7159,Z3194,Z3194⟩⟩,⟨⟨Z715,(R (R Z4659 u48 48) u112 112),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5639 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R Z6504 u94 94),Z2647,Z2647⟩,⟨Z3321,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z147,Z3602,(R (R Z7540 u24 24) u88 88),Z147⟩,⟨Z960,Z4950,Z960,Z960⟩,⟨Z2015,(R (R Z5988 u68 68) u94 94),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z6760 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z3817,Z7793,Z353⟩,⟨Z1108,(R (R Z5168 u48 48) u112 112),Z1108,Z1108⟩,⟨Z2235,(R (R Z6180 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4240 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1390 u92 92),Z5366,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2527 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z739 15),Z4730,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5692,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2688,(R Z6548 u98 98),Z2688,Z2688⟩,⟨Z3394,(R Z7360 u98 98),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z7440 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4826,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1796 100),Z5752,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2745 113),Z6615,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3651,(R (R Z7568 u92 92) u98 98),(R u65 Z238 65)⟩,⟨(R Z992 u24 24),Z5001,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2115,(R (R Z6047 u24 24) u88 88),Z2115,Z2115⟩,⟨Z2912,(R (R (R Z6802 u24 24) u68 68) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z3874,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1177 u88 88),Z5235,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2330,Z6220,Z2330,Z2330⟩,⟨(R Z3097 u44 44),(R Z7042 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4426,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,Z5441,Z1468,Z1468⟩,⟨(R u49 Z2548 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3254 127),(R Z7239 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4896,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,(R (R Z5858 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u102 Z2787 102),Z6672,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z284,Z3719,(R (R Z7672 u92 92) u104 104),Z284⟩,⟨Z1051,Z5057,Z1051,Z1051⟩,⟨Z2145,Z6108,Z2145,Z2145⟩,⟨Z2965,(R (R Z6844 u68 68) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z480 u26 26),Z4006,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1277,Z5265,Z1277,Z1277⟩,⟨(R u102 Z2379 102),(R (R Z6295 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3153 127),(R (R Z7108 u92 92) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,Z4534,Z690,Z690⟩,⟨Z1509,Z5597,Z1509,Z1509⟩,⟨(R u49 Z2606 49),(R (R Z6468 u92 92) u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3273 63),Z7289,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3561,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u1 Z90 1)⟩,⟨Z917,Z4926,Z917,Z917⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z5962 u68 68),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u63 Z2811 63),(R (R Z6736 u68 68) u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R (R Z7748 u98 98) u104 104),(R u15 Z318 15)⟩,⟨Z1082,Z5125,Z1082,Z1082⟩,⟨Z2181,Z6147,Z2181,Z2181⟩,⟨Z3002,(R Z6907 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z504 90),Z4172,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1355,Z5312,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6353 u24 24) u88 88) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,(R (R Z7174 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4680 u48 48) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5649 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6512 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3328,(R (R Z7318 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3615,(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z164 u36 36)⟩,⟨Z964,Z4955,Z964,Z964⟩,⟨(R Z2025 u104 104),(R Z5995 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2860,(R Z6764 u68 68),Z2860,Z2860⟩⟩,⟨⟨Z366,Z3830,(R Z7821 u104 104),Z366⟩,⟨(R (R Z1123 u88 88) u94 94),Z5177,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6191 u94 94),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3045 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4262,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1400,Z5372,Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3228 u94 94),(R (R (R Z7208 u24 24) u88 88) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4747 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5703 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2692 100),(R Z6558 u98 98),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3412,Z7393,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R (R (R Z7491 u24 24) u88 88) u98 98),(R u65 Z23 65)⟩,⟨(R u79 Z785 79),Z4838,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1800 100),(R (R Z5828 u48 48) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2757,Z6628,Z2757,Z2757⟩⟩,⟨⟨Z249,Z3668,(R (R Z7637 u92 92) u94 94),Z249⟩,⟨(R (R Z1019 u68 68) u88 88),Z5011,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2125,(R Z6063 u98 98),Z2125,Z2125⟩,⟨(R u49 Z2930 49),(R (R Z6806 u68 68) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,⟨Z2343,Z6228,Z2343,Z2343⟩,⟨Z3108,(R (R Z7068 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4456 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,(R (R Z5484 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R Z6412 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3258 127),(R Z7245 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u1 Z40 1)⟩,⟨Z864,Z4904,Z864,Z864⟩,⟨(R u102 Z1905 102),(R (R Z5865 u48 48) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2791 102),Z6700,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3737,(R Z7684 u92 92),(R u102 Z288 102)⟩,⟨Z1058,Z5066,Z1058,Z1058⟩,⟨Z2155,(R (R Z6116 u24 24) u88 88),Z2155,Z2155⟩,⟨Z2982,(R (R Z6867 u68 68) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z485 u26 26),Z4044,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1323 90),Z5290,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u102 Z2383 102),(R Z6307 u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3164 127),(R Z7116 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,Z4550,Z694,Z694⟩,⟨Z1516,Z5605,Z1516,Z1516⟩,⟨(R u113 Z2623 113),(R Z6482 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R Z7296 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R (R Z7529 u24 24) u88 88) u98 98),(R u1 Z104 1)⟩,⟨Z935,Z4935,Z935,Z935⟩,⟨Z1977,(R Z5968 u68 68),Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6745 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R (R Z7753 u98 98) u104 104),(R u79 Z334 79)⟩,⟨Z1086,Z5135,Z1086,Z1086⟩,⟨(R Z2210 u44 44),Z6164,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3008,(R Z6921 u94 94),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z518 15),Z4188,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,(R (R Z5348 u48 48) u112 112),Z1364,Z1364⟩,⟨(R u49 Z2511 49),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3203,Z7179,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1628 u24 24),(R (R Z5659 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2673 u36 36),(R Z6532 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3355,(R (R Z7336 u92 92) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z194,Z3619,(R (R (R Z7551 u24 24) u88 88) u104 104),Z194⟩,⟨Z969,Z4980,Z969,Z969⟩,⟨Z2040,(R Z6008 u68 68),Z2040,Z2040⟩,⟨(R Z2882 u24 24),(R Z6777 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z3847,(R Z7832 u104 104),(R Z378 u24 24)⟩,⟨(R Z1127 u94 94),(R (R Z5188 u48 48) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z6196 u98 98),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3057 127),(R (R Z6972 u92 92) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4294,Z579,Z579⟩,⟨Z1404,Z5400,Z1404,Z1404⟩,⟨(R u113 Z2535 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3235 63),(R (R Z7213 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4764 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5728 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6564 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3420,(R (R (R Z7401 u24 24) u88 88) u98 98),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R (R Z7408 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R (R Z4780 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),(R (R Z5739 u48 48) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2731 113),Z6587,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3637,(R (R Z7561 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z978,Z4989,Z978,Z978⟩,⟨Z2084,Z6031,Z2084,Z2084⟩,⟨Z2896,(R (R (R (R Z6794 u24 24) u68 68) u88 88) u92 92),Z2896,Z2896⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3860,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1151 u24 24),Z5197,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2317,Z6204,Z2317,Z2317⟩,⟨Z3071,(R Z6989 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z595 108),Z4302,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1415 u26 26),(R (R Z5408 u48 48) u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2541,(R (R Z6390 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u63 Z3247 63),(R (R Z7227 u92 92) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7499 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4858,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5843 u48 48) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2776 u38 38),Z6660,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3691,(R (R Z7646 u92 92) u98 98),(R Z272 u38 38)⟩,⟨Z1025,(R (R Z5043 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2134,Z6087,Z2134,Z2134⟩,⟨(R u113 Z2947 113),(R (R (R Z6822 u68 68) u92 92) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1264 90),(R (R Z5254 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2354,(R Z6248 u92 92),Z2354,Z2354⟩,⟨Z3124,(R (R Z7087 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4496,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),(R (R Z5503 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2576 113),Z6448,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3263 127),(R Z7265 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u1 Z45 1)⟩,⟨(R Z889 u26 26),Z4914,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1923,(R Z5906 u92 92),Z1923,Z1923⟩,⟨(R u102 Z2796 102),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3746,(R (R Z7715 u94 94) u104 104),(R u102 Z293 102)⟩,⟨Z1070,Z5082,Z1070,Z1070⟩,⟨(R u108 Z2166 108),(R Z6128 u94 94),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2990 u26 26),(R Z6881 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),Z4114,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z5297,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u102 Z2394 102),Z6326,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3185,(R Z7133 u98 98),Z3185,Z3185⟩⟩,⟨⟨Z708,Z4648,Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5634 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R (R Z7537 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z951,Z4941,Z951,Z951⟩,⟨Z2001,(R Z5980 u68 68),Z2001,Z2001⟩,⟨(R u127 Z2846 127),(R (R Z6754 u68 68) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R Z7781 u104 104),(R u79 Z344 79)⟩,⟨(R Z1097 u24 24),Z5145,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u108 Z2219 108),Z6176,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z543 79),Z4234,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1387,(R (R Z5359 u48 48) u112 112),Z1387,Z1387⟩,⟨(R u49 Z2524 49),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3215,(R Z7195 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4718 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5687,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u100 Z2683 100),(R (R Z6544 u98 98) u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3378,(R Z7349 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R (R Z7423 u92 92) u94 94),(R u1 Z12 1)⟩,⟨Z758,Z4792,Z758,Z758⟩,⟨(R Z1787 u36 36),(R (R Z5749 u48 48) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6600,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R (R Z7565 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z985,(R (R Z4998 u48 48) u112 112),Z985,Z985⟩,⟨Z2108,Z6036,Z2108,Z2108⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z6798 u24 24) u68 68) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3866,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1168,Z5207,Z1168,Z1168⟩,⟨Z2327,Z6212,Z2327,Z2327⟩,⟨(R Z3094 u44 44),Z7032,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4354 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z5417,Z1452,Z1452⟩,⟨(R u49 Z2545 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3251 127),(R Z7234 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4888,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z5852,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,Z6668,Z2781,Z2781⟩⟩,⟨⟨Z281,Z3708,(R (R Z7667 u92 92) u104 104),Z281⟩,⟨Z1038,(R (R Z5053 u48 48) u112 112),Z1038,Z1038⟩,⟨Z2142,Z6102,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R Z6835 u68 68) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z470,Z3980,Z470,Z470⟩,⟨(R u90 Z1271 90),Z5262,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6280,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3140 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z683,Z4506,Z683,Z683⟩,⟨Z1503,(R (R Z5594 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2596 49),(R (R Z6456 u92 92) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3268 63),Z7279,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3555,(R (R (R Z7521 u24 24) u88 88) u94 94),(R (R Z87 u68 68) u98 98)⟩,⟨(R u90 Z907 90),Z4921,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1970 102),(R Z5955 u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2801,(R (R Z6724 u68 68) u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u15 Z308 15),Z3765,(R Z7740 u98 98),(R u15 Z308 15)⟩,⟨Z1075,Z5115,Z1075,Z1075⟩,⟨(R u108 Z2174 108),Z6139,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2997,(R (R Z6903 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u90 Z501 90),Z4138,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1341,(R (R Z5308 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6348,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,Z7162,Z3195,Z3195⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4660 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5643 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,(R (R Z6508 u94 94) u104 104),Z2652,Z2652⟩,⟨Z3324,(R (R Z7314 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z152,Z3604,(R (R Z7543 u24 24) u88 88),Z152⟩,⟨Z961,Z4951,Z961,Z961⟩,⟨Z2016,(R (R Z5990 u68 68) u98 98),Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R Z6761 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,Z3823,(R Z7802 u104 104),Z354⟩,⟨Z1109,(R (R Z5174 u48 48) u112 112),Z1109,Z1109⟩,⟨Z2241,Z6184,Z2241,Z2241⟩,⟨(R u63 Z3025 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4242,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1392 u92 92),(R (R Z5369 u48 48) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2528 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3225 u94 94),(R (R (R Z7205 u24 24) u88 88) u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),Z4734,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1659,(R (R Z5694 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u100 Z2689 100),(R Z6554 u98 98),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3395,Z7374,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R (R Z7446 u98 98) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4827,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1797 100),(R (R Z5819 u48 48) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2750,Z6616,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3661,(R (R Z7590 u98 98) u104 104),(R u65 Z239 65)⟩,⟨Z1000,(R (R Z5008 u48 48) u112 112),Z1000,Z1000⟩,⟨Z2119,(R (R Z6048 u24 24) u88 88),Z2119,Z2119⟩,⟨(R u49 Z2914 49),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1179 u88 88),Z5236,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,Z6222,Z2338,Z2338⟩,⟨Z3099,Z7047,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),Z4440,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,(R (R Z5450 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3255 127),(R Z7240 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3522,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4898 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),(R (R Z5859 u48 48) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2788,Z6691,Z2788,Z2788⟩⟩,⟨⟨Z285,Z3722,(R Z7674 u92 92),Z285⟩,⟨Z1052,Z5060,Z1052,Z1052⟩,⟨Z2146,Z6110,Z2146,Z2146⟩,⟨Z2966,(R (R Z6847 u68 68) u98 98),Z2966,Z2966⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4034 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1280,Z5266,Z1280,Z1280⟩,⟨Z2380,(R (R Z6296 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u127 Z3154 127),(R (R Z7111 u92 92) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R (R Z4538 u48 48) u112 112),Z691,Z691⟩,⟨Z1510,Z5600,Z1510,Z1510⟩,⟨(R u49 Z2610 49),(R Z6470 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3291 127),Z7290,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R (R (R Z7525 u24 24) u88 88) u98 98),(R u1 Z91 1)⟩,⟨Z922,Z4930,Z922,Z922⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5963 u68 68),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6738 u68 68) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R (R Z7750 u98 98) u104 104),(R u15 Z320 15)⟩,⟨Z1083,Z5127,Z1083,Z1083⟩,⟨(R Z2187 u98 98),Z6148,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u90 Z3004 90),(R Z6910 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4174 u48 48) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1356,(R (R Z5323 u48 48) u112 112),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,Z7175,Z3199,Z3199⟩⟩,⟨⟨(R Z722 u94 94),Z4692,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1606,Z5650,Z1606,Z1606⟩,⟨(R Z2670 u36 36),(R Z6519 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3351,(R (R Z7319 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3616,(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z165 u36 36)⟩,⟨Z965,(R (R Z4962 u48 48) u112 112),Z965,Z965⟩,⟨(R Z2027 u104 104),(R Z5996 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2871,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z371,Z3832,(R Z7822 u104 104),Z371⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5179 u48 48) u112 112),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6192 u94 94),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3049 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z562,Z4266,Z562,Z562⟩,⟨Z1401,Z5390,Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3229 u94 94),(R (R Z7209 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4749,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5704 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2693 100),(R Z6559 u98 98),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3413,Z7395,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4847,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1801 100),(R (R Z5832 u48 48) u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2766,(R Z6632 u104 104),Z2766,Z2766⟩⟩,⟨⟨Z258,Z3686,(R (R Z7639 u92 92) u94 94),Z258⟩,⟨(R (R Z1020 u68 68) u92 92),(R (R Z5032 u48 48) u112 112),(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨Z2128,(R Z6064 u98 98),Z2128,Z2128⟩,⟨(R u49 Z2932 49),(R Z6812 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1256 u26 26),Z5245,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2344,Z6232,Z2344,Z2344⟩,⟨(R u108 Z3109 108),(R (R Z7082 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4462,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,(R (R Z5490 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2569 113),Z6416,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3259 127),(R Z7251 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R u1 Z41 1)⟩,⟨(R Z885 u26 26),Z4905,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1906 102),(R (R Z5869 u48 48) u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2792,Z6703,Z2792,Z2792⟩⟩,⟨⟨(R u102 Z289 102),Z3738,(R Z7686 u92 92),(R u102 Z289 102)⟩,⟨Z1059,(R (R Z5069 u48 48) u112 112),Z1059,Z1059⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨Z2986,(R Z6870 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,⟨(R u90 Z1324 90),Z5293,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2384,(R Z6308 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R Z7117 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,Z4632,Z695,Z695⟩,⟨Z1520,Z5606,Z1520,Z1520⟩,⟨(R u113 Z2624 113),(R Z6487 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3297 127),Z7304,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R (R (R Z7530 u24 24) u88 88) u98 98),(R u65 Z126 65)⟩,⟨Z941,Z4936,Z941,Z941⟩,⟨Z1978,(R Z5970 u68 68),Z1978,Z1978⟩,⟨(R u127 Z2834 127),(R Z6747 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3795,(R Z7755 u98 98),(R u79 Z335 79)⟩,⟨Z1093,Z5136,Z1093,Z1093⟩,⟨(R Z2212 u44 44),Z6168,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3009 90),Z6929,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4190,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,Z5350,Z1366,Z1366⟩,⟨(R u49 Z2512 49),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3208,Z7184,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4710 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,Z5660,Z1629,Z1629⟩,⟨(R u100 Z2679 100),(R Z6535 u98 98),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3357,(R Z7341 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3620,(R (R Z7553 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z970,Z4983,Z970,Z970⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z6015 u68 68),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R Z2883 u24 24),(R (R (R Z6779 u24 24) u68 68) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3848,Z7839,(R (R Z400 u68 68) u88 88)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5189 u48 48) u112 112),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2295,Z6199,Z2295,Z2295⟩,⟨(R u127 Z3061 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z586,(R (R Z4297 u48 48) u112 112),Z586,Z586⟩,⟨Z1411,Z5401,Z1411,Z1411⟩,⟨(R u113 Z2536 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3237 63),(R (R Z7214 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4767,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5730,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R Z6566 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3432,(R (R Z7403 u24 24) u88 88),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R (R Z7409 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),Z4782,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R (R Z5743 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6588,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3639,(R (R Z7562 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z979,Z4990,Z979,Z979⟩,⟨Z2086,Z6032,Z2086,Z2086⟩,⟨(R Z2906 u104 104),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3861,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1153 u24 24),Z5201,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R Z6208 u104 104),Z2318,Z2318⟩,⟨Z3075,(R Z6990 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u108 Z604 108),Z4306,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1418 u26 26),(R (R Z5412 u48 48) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2542 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),(R (R Z7228 u92 92) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R (R Z7500 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R Z810 u112 112),(R (R Z4879 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u104 104),(R (R Z5847 u48 48) u112 112),(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u104 104),(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u104 104)⟩,⟨(R Z2777 u38 38),Z6663,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z275,Z3697,(R (R Z7648 u92 92) u98 98),Z275⟩,⟨Z1026,(R (R Z5047 u48 48) u112 112),Z1026,Z1026⟩,⟨Z2135,Z6091,Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R (R Z6827 u68 68) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨(R u90 Z1265 90),Z5256,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,(R Z6252 u94 94),Z2355,Z2355⟩,⟨(R u63 Z3127 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,(R (R Z4498 u48 48) u112 112),Z669,Z669⟩,⟨(R Z1497 u94 94),(R (R Z5504 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2593 u98 98),(R (R Z6451 u92 92) u94 94),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3264,(R Z7272 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u65 Z66 65)⟩,⟨(R u90 Z901 90),(R (R Z4917 u48 48) u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1958 102),Z5918,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2797,(R (R Z6719 u68 68) u92 92),Z2797,Z2797⟩⟩,⟨⟨Z294,Z3749,(R Z7722 u94 94),Z294⟩,⟨Z1071,(R (R Z5084 u48 48) u112 112),Z1071,Z1071⟩,⟨Z2168,(R Z6130 u98 98),Z2168,Z2168⟩,⟨(R Z2991 u26 26),(R Z6882 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z5299 u48 48) u112 112),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R Z2397 u112 112),Z6328,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3186,(R Z7136 u98 98),Z3186,Z3186⟩⟩,⟨⟨Z710,(R (R Z4657 u48 48) u112 112),Z710,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5636,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3595,(R (R Z7538 u24 24) u88 88),(R Z139 u68 68)⟩,⟨Z952,Z4945,Z952,Z952⟩,⟨Z2002,(R (R Z5982 u68 68) u92 92),Z2002,Z2002⟩,⟨(R u127 Z2847 127),(R Z6755 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,Z7783,(R u79 Z346 79)⟩,⟨(R Z1100 u24 24),Z5146,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2223 108),(R (R Z6178 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3019 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4237 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1388 u92 92),Z5361,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2525 113),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,(R (R Z7202 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4720 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5688,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u100 Z2685 100),(R Z6546 u98 98),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3380,(R Z7350 u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R Z7432 u92 92),(R u1 Z15 1)⟩,⟨(R u15 Z759 15),(R (R Z4795 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),Z5750,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6607,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R (R Z7566 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z986,Z4999,Z986,Z986⟩,⟨Z2109,Z6042,Z2109,Z2109⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1171,(R (R Z5218 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2328,Z6218,Z2328,Z2328⟩,⟨(R Z3095 u44 44),(R (R Z7039 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4355 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,Z5432,Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3252 127),(R Z7236 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4890 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5853 u48 48) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),Z6669,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3716,(R (R Z7670 u92 92) u104 104),(R u102 Z282 102)⟩,⟨Z1046,Z5054,Z1046,Z1046⟩,⟨Z2143,Z6103,Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R (R Z6836 u68 68) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,Z3986,Z472,Z472⟩,⟨Z1273,Z5263,Z1273,Z1273⟩,⟨(R (R Z2370 u38 38) u48 48),Z6292,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3151 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,Z4510,Z688,Z688⟩,⟨Z1504,Z5595,Z1504,Z1504⟩,⟨(R u49 Z2597 49),(R Z6460 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3269 63),Z7282,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3557,(R (R (R Z7522 u24 24) u88 88) u98 98),Z88⟩,⟨(R u90 Z908 90),Z4924,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5959 u68 68),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨Z2806,(R Z6728 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3767,(R (R Z7741 u98 98) u104 104),(R u15 Z309 15)⟩,⟨Z1076,Z5116,Z1076,Z1076⟩,⟨(R u108 Z2175 108),Z6140,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z2998 90),(R Z6905 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4142,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1343,(R (R Z5309 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6350 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,Z7168,Z3196,Z3196⟩⟩,⟨⟨Z719,Z4676,Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5647 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,(R Z6510 u94 94),Z2658,Z2658⟩,⟨Z3326,(R (R Z7316 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,Z3613,(R (R Z7544 u24 24) u88 88),Z158⟩,⟨Z962,Z4953,Z962,Z962⟩,⟨Z2022,(R (R Z5991 u68 68) u98 98),Z2022,Z2022⟩,⟨Z2855,(R Z6762 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z357,Z3826,Z7807,Z357⟩,⟨Z1112,Z5175,Z1112,Z1112⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6186 u92 92),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3035 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4246,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,Z5370,Z1393,Z1393⟩,⟨(R u113 Z2529 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3226 u94 94),(R (R Z7206 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4738,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5698 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2690 100),(R Z6555 u98 98),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3397,Z7375,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R (R Z4834 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1798 100),Z5822,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2753,Z6619,Z2753,Z2753⟩⟩,⟨⟨Z244,Z3663,(R (R (R Z7633 u92 92) u94 94) u98 98),Z244⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z5009,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨Z2121,(R Z6056 u92 92),Z2121,Z2121⟩,⟨(R u49 Z2920 49),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1180 u88 88),Z5240,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,Z6226,Z2339,Z2339⟩,⟨(R u108 Z3100 108),Z7049,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4450,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,(R (R Z5460 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z6404 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3256 127),(R (R Z7241 u94 94) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4899 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1900 102),(R (R Z5863 u48 48) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2789 102),Z6695,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3733,(R Z7676 u92 92),(R u102 Z286 102)⟩,⟨Z1053,Z5061,Z1053,Z1053⟩,⟨Z2153,Z6112,Z2153,Z2153⟩,⟨Z2976,(R Z6855 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4036 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1287,Z5267,Z1287,Z1287⟩,⟨Z2381,(R Z6302 u92 92),Z2381,Z2381⟩,⟨(R u127 Z3162 127),(R Z7112 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z692,(R (R Z4540 u48 48) u112 112),Z692,Z692⟩,⟨Z1514,Z5601,Z1514,Z1514⟩,⟨(R u113 Z2621 113),(R Z6472 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3292 127),Z7291,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R (R (R Z7527 u24 24) u88 88) u98 98),(R u1 Z92 1)⟩,⟨Z924,(R (R Z4933 u48 48) u112 112),Z924,Z924⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5964 u68 68),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u63 Z2815 63),(R (R Z6741 u68 68) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R (R Z7751 u98 98) u104 104),(R u79 Z328 79)⟩,⟨Z1084,Z5131,Z1084,Z1084⟩,⟨Z2189,Z6155,Z2189,Z2189⟩,⟨(R u90 Z3006 90),(R (R Z6918 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z507,(R (R Z4176 u48 48) u112 112),Z507,Z507⟩,⟨Z1361,Z5340,Z1361,Z1361⟩,⟨(R u49 Z2509 49),(R (R (R Z6355 u24 24) u88 88) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3200,(R Z7177 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4694 u48 48) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1618,Z5652,Z1618,Z1618⟩,⟨(R Z2671 u36 36),(R Z6520 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3352,(R (R Z7332 u92 92) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3617,(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z166 u36 36)⟩,⟨Z966,Z4964,Z966,Z966⟩,⟨(R Z2028 u104 104),(R Z5999 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2873,(R (R Z6768 u68 68) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z374 u24 24),Z3842,(R Z7829 u104 104),(R Z374 u24 24)⟩,⟨(R Z1125 u88 88),(R (R Z5183 u48 48) u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6194 u98 98),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3051 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z565,Z4270,Z565,Z565⟩,⟨Z1402,(R (R Z5393 u48 48) u112 112),Z1402,Z1402⟩,⟨(R u113 Z2533 113),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3233 63),(R (R Z7211 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4756,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2695,(R Z6562 u98 98),Z2695,Z2695⟩,⟨Z3417,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R (R Z7495 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z787 79),Z4848,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R (R Z5833 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2768,(R Z6652 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z261,Z3688,(R (R Z7641 u92 92) u94 94),Z261⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R Z5038 u48 48) u112 112),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2130,Z6067,Z2130,Z2130⟩,⟨(R u113 Z2940 113),(R Z6814 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1259 u26 26),Z5246,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2345,(R (R Z6238 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u108 Z3111 108),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4466,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1493,Z5493,Z1493,Z1493⟩,⟨(R u113 Z2571 113),Z6428,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3260 127),(R Z7253 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u1 Z42 1)⟩,⟨(R Z886 u26 26),Z4908,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1907 102),(R (R Z5870 u48 48) u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2793 102),Z6712,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z290,Z3739,(R (R (R Z7690 u94 94) u98 98) u104 104),Z290⟩,⟨Z1063,Z5071,Z1063,Z1063⟩,⟨(R Z2159 u44 44),(R Z6123 u92 92),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2987 u26 26),(R Z6873 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4078,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1334 90),(R (R Z5294 u48 48) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u102 Z2391 102),(R Z6310 u98 98),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3166 127),(R Z7126 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R (R Z4634 u48 48) u112 112),Z702,Z702⟩,⟨(R Z1522 u26 26),Z5607,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2632 113),(R Z6488 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),Z7305,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3587,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z948,Z4937,Z948,Z948⟩,⟨Z1980,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1980,Z1980⟩,⟨(R u127 Z2837 127),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3797,(R Z7758 u98 98),(R u79 Z340 79)⟩,⟨Z1094,Z5137,Z1094,Z1094⟩,⟨(R Z2214 u44 44),Z6172,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3010 90),(R (R Z6932 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z524 15),Z4206,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1381,Z5351,Z1381,Z1381⟩,⟨(R u49 Z2514 49),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3209,Z7186,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4712 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),Z5661,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2680,(R Z6536 u98 98),Z2680,Z2680⟩,⟨Z3359,(R (R Z7343 u94 94) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3632,(R (R Z7554 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z972,Z4984,Z972,Z972⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6019 u68 68),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R Z2884 u24 24),(R (R Z6783 u68 68) u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3849,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1129,Z5191,Z1129,Z1129⟩,⟨Z2300,Z6200,Z2300,Z2300⟩,⟨(R u127 Z3062 127),(R Z6979 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4298 u48 48) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1412,Z5402,Z1412,Z1412⟩,⟨(R u113 Z2537 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3239 63),(R Z7215 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4771,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5734 u48 48) u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R Z6568 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3433,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39809 ok39809)
