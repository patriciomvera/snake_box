import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s35285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 909818389160493094) (lf 57349)) (node (lf 3557072901) (lf 900822190994817082) (lf 3557072901) (lf 3557072901)) (node (lf 128106595147973) (lf 9298077846437966217268) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 1044909887320260616) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3195205) (lf 127555295051826) (lf 2885787659)) (node (lf 1581231) (lf 1008919577168183374) (lf 1581231) (lf 1581231)) (node (lf 131405532717255) (lf 9298077853035035983936) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906676941) (lf 765688906493804556) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 3342701) (lf 1098999263142838332) (lf 10805715085)) (node (lf 135802102669491) (lf 1134986279256752144) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951430) (lf 8265123247394833252438) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 11945787412) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 918841536836894748) (lf 1062964968028831826) (lf 33537050976269)) (node (lf 11806492703664705601592) (lf 6862999539014284247086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709890863261) (lf 122608700391484) (lf 123709890863261) (lf 123709890863261)) (node (lf 139105067180253) (lf 97862440861732) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1204363) (lf 3359007) (lf 127554489745446) (lf 1204363)) (node (lf 1035927981061849222) (lf 918839882200645667) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918146) (lf 7379562420672666271798) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1908841) (lf 9002812823478508863496) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 3293515) (lf 8707746009480191049784) (lf 42333143932939)) (node (lf 102816619602099) (lf 1008923977362178134) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026183699) (lf 8265123235300205346880) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040943791) (lf 7748515293456293724172) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465157) (lf 3375485) (lf 134153572876356) (lf 29139004465157)) (node (lf 12416639157) (lf 7527091322972686172188) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961290) (lf 1004410478438940684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880247) (lf 945863679390810132) (lf 16577880247) (lf 16577880247))) (node (node (lf 120956816408716) (lf 837765199141748782) (lf 120956816408716) (lf 120956816408716)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 1062957277017636932) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 127550328635428) (lf 974959) (lf 974959)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 1062942977796046890) (lf 4630814725)) (node (lf 32438747488267) (lf 981891934036115520) (lf 32438747488267) (lf 32438747488267)) (node (lf 1679437) (lf 7600923351756606799930) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 111059801817096) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3424599) (lf 891820483057057852) (lf 10537246853)) (node (lf 33538661834789) (lf 7084252365015470014480) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369477) (lf 1080973869248577608) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248952557) (lf 9395961868) (lf 17248952557) (lf 17248952557))) (node (node (lf 12282159251) (lf 734172510832263184) (lf 13288276038) (lf 12282159251)) (node (lf 102816351084699) (lf 8043645193033766928412) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 1826836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140753864818872) (lf 15838576660) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1269903) (lf 864790088797028387) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 819754093865517108) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 14764728412) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 15838576676) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 882803388063383602) (lf 13355901063)) (node (lf 15839084684) (lf 1008916280780783688) (lf 15839084684) (lf 15839084684)) (node (lf 112713566560397) (lf 9298140900131284402234) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749317144652) (lf 909804095509004300) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11745222795) (lf 3408225) (lf 1062960569982206012) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 9297996761853464100880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 9298167931624653324364) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 294932) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959660571) (lf 1008895936393117712) (lf 14093582418) (lf 3959660571)) (node (lf 68723839311901) (lf 8855355975473992138780) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057741) (lf 12819185706) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 909818389160312868) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805813393) (lf 1080962877555081268) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 8043645206227906461748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726437) (lf 74769206771720) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 8117333095634495160358) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155655) (lf 3440913) (lf 1044926379994873894) (lf 155655)) (node (lf 3154436103) (lf 107214866645050) (lf 3154436103) (lf 3154436103)) (node (lf 127556839325892) (lf 981883680853753908) (lf 127556839325892) (lf 127556839325892)) (node (lf 6912794663) (lf 91268592222216) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3342661) (lf 990889780731117618) (lf 10403029131)) (node (lf 1974465) (lf 117660831105108) (lf 1974465) (lf 1974465)) (node (lf 999912930287337614) (lf 8265069192104676802624) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211051) (lf 97865930522636) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570207763) (lf 3457393) (lf 8707755023276515573828) (lf 5570207763)) (node (lf 135801968418983) (lf 6715425576528734748700) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 882810539452432392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 101159096746004) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 85835946946058649289785356) (lf 963859940924637212) (lf 1062970465587003480) (lf 85835946946058649289785356)) (node (lf 12953526433) (lf 8264952088618760306734) (lf 12953526433) (lf 12953526433)) (node (lf 1008927827197264028) (lf 14965997628) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 9445872513900345131228) (lf 101159096746020) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3178789) (lf 990883183661350950) (lf 1597587)) (node (lf 7046750245) (lf 927847081589604387) (lf 7046750245) (lf 7046750245)) (node (lf 99740291233317385788735498) (lf 7527172402059630149686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161865) (lf 9002839845076273135624) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887580933094851559428) (lf 3408207) (lf 115461069619256) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 1008926174237950042) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 9298167925027583557696) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 8707745985290935238668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981059645553156114) (lf 3506557) (lf 9002956971651933814852) (lf 10182981059645553156114)) (node (lf 12953526453) (lf 7379535384781250838556) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825607806998102042) (lf 945860934504169484) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577896681) (lf 1062957271447273492) (lf 16577896681) (lf 16577896681))) (node (node (lf 778273) (lf 927837191689322542) (lf 778273) (lf 778273)) (node (lf 97926681115941660810297348) (lf 9298059828740921819182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106390194929471084095537184) (lf 13288333382) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105591) (lf 945863679390810148) (lf 2105591) (lf 2105591)))) (node (node (node (lf 107761535877253) (lf 3522863) (lf 8560172049193664806954) (lf 107761535877253)) (node (lf 10994736874783047434250) (lf 1008913531800387648) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625469003) (lf 8855301948771138011194) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726059) (lf 9127526408) (lf 15906726059) (lf 15906726059))) (node (node (lf 7526974222789667537028) (lf 3342681) (lf 107758045659196) (lf 7526974222789667537028)) (node (lf 64324987412517) (lf 8855139796094808195088) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045651) (lf 8855446071655795523656) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986913395) (lf 134149814779916) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905047) (lf 819744752043212816) (lf 134153707094086) (lf 14429905047)) (node (lf 1126004372998078634) (lf 7527172387765978988572) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555817037) (lf 122607492284452) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615707) (lf 1062964968028782612) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564823) (lf 900827139937992756) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 7527109350565335220276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 15571083368) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 129749620555812) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1140924423) (lf 3522875) (lf 1098976173398392882) (lf 1140924423)) (node (lf 11142112669538808283150) (lf 112155823800387) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 900825484228100160) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 1062926485121302540) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892968591) (lf 3514795) (lf 14764703804) (lf 13892968591)) (node (lf 12349513906) (lf 864770298930003984) (lf 12349513906) (lf 12349513906)) (node (lf 1761367) (lf 1080977167783460942) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 134148203511828) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537361547) (lf 783715955829489692) (lf 134154512400466) (lf 10537361547)) (node (lf 11658900736126696718364) (lf 8265069172313467502620) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 51132995575837) (lf 12819251250) (lf 51132995575837) (lf 51132995575837)) (node (lf 2072701) (lf 1062940778772611108) (lf 2072701) (lf 2072701))) (node (node (lf 1581217) (lf 864791194952532022) (lf 1581217) (lf 1581217)) (node (lf 40136939708425) (lf 7527172400960118521908) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 9126969352) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 801731997163995174) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 8560172046994641551398) (lf 1138821)) (node (lf 30239724199943) (lf 1008908582051905594) (lf 30239724199943) (lf 30239724199943)) (node (lf 127556839325832) (lf 8265105214304626065460) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638257863) (lf 765686707470549000) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3293511) (lf 1044936275599523896) (lf 13624270987)) (node (lf 32439284441139) (lf 123156241842260) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 981890277923520576) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 945832893065166860) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570453523) (lf 3178869) (lf 8117477227315245695044) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 7527082315773431414812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 945860934235734024) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798679) (lf 491540) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663780156267462668) (lf 1008895937198424092) (lf 9003074085033454960744) (lf 85837127663780156267462668)) (node (lf 565315) (lf 7379562416274619760686) (lf 565315) (lf 565315)) (node (lf 1135030266232406172) (lf 909834889686761540) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1139548161054703836) (lf 990893079265738788) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 801734196187250730) (lf 1409359877)) (node (lf 3825508361) (lf 105558753935395) (lf 3825508361) (lf 3825508361)) (node (lf 120410282221707) (lf 918834385179476022) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175145189) (lf 1044909887320457224) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797112474236461060) (lf 3539279) (lf 129754720993336) (lf 9887797112474236461060)) (node (lf 8929061901273753084066) (lf 1135026965952036954) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605092909203) (lf 8043699260418551283784) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657386792662171752) (lf 8707754992490189996044) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237015) (lf 3441023) (lf 1098986069003272260) (lf 1237015)) (node (lf 1531963) (lf 8264979100320919928860) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 1098983321835044876) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248985273) (lf 13556596756) (lf 17248985273) (lf 17248985273))) (node (node (lf 778255) (lf 981880387217866798) (lf 778255) (lf 778255)) (node (lf 125907571875973) (lf 963865983540953134) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709958095008) (lf 1062960575552520266) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056439) (lf 1098986069003108388) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 120957688315946) (lf 4765048839)) (node (lf 15772016811) (lf 1080971125838446656) (lf 15772016811) (lf 15772016811)) (node (lf 51132458639373) (lf 9298059835337991585850) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 134149546344456) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154255887) (lf 3490139) (lf 1098986069003108412) (lf 3154255887)) (node (lf 64325524332597) (lf 6862999522521609830416) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135158293) (lf 8265069198701746569292) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 1062926485121859596) (lf 16577896691) (lf 16577896691))) (node (node (lf 10738647176) (lf 864770297789153296) (lf 129755928952906) (lf 10738647176)) (node (lf 35738222026805) (lf 8265042150715703230492) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605909) (lf 778276) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255266875) (lf 129749620555796) (lf 8255266875) (lf 8255266875))) (node (node (lf 1318945) (lf 927848737702264884) (lf 1318945) (lf 1318945)) (node (lf 113812943986823) (lf 8264979113515059462196) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892515) (lf 16376127604) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 1062977062656868388) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9731907719) (lf 3375425) (lf 882803389405626418) (lf 9731907719)) (node (lf 11745452199) (lf 981896882039767116) (lf 11745452199) (lf 11745452199)) (node (lf 1062962225558880396) (lf 8855337980866691924032) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726093) (lf 76971719819276) (lf 15906726093) (lf 15906726093))) (node (node (lf 10035172900632860393480) (lf 3309923) (lf 115454627168316) (lf 10035172900632860393480)) (node (lf 1499191) (lf 8855301925681393827856) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1080981565829988436) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798452) (lf 11140382740) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14698111123) (lf 837759151358033948) (lf 16375513176) (lf 14698111123)) (node (lf 516143) (lf 1008892084881096732) (lf 516143) (lf 516143)) (node (lf 105180088500219139439820828) (lf 122607492595762) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 68726792364093) (lf 11408850980) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1335331) (lf 963877534855512118) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 8265042163909842763828) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 1062924286098046984) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 8117369124431514189862) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 7748542329347709157414) (lf 1138823)) (node (lf 127005338427527) (lf 900825483422728227) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829174317131) (lf 8855446060660679245876) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781959) (lf 97865662087176) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3539273) (lf 7748515317645549535288) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 138549404860500) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033483997203) (lf 8043744292016778559552) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194343) (lf 1098955282677465100) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 3252619) (lf 13154058308) (lf 14161240211)) (node (lf 3825655861) (lf 8043591149838238384156) (lf 3825655861) (lf 3825655861)) (node (lf 1549287205854937160) (lf 860280996711710732) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2023655) (lf 127550328635412) (lf 2023655) (lf 2023655))) (node (node (lf 87971467575436) (lf 1135014318951071772) (lf 87971467575436) (lf 87971467575436)) (node (lf 1614019) (lf 7896071250339426730030) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 945863686705791044) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 111055640952868) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 882798990016872490) (lf 2483134469)) (node (lf 1333122666856742920) (lf 963877535526600768) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8043708269824413548682) (lf 1080963973643927606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 882780299661443080) (lf 1925227) (lf 1925227))) (node (node (lf 9731940485) (lf 3277139) (lf 9002956965054864048184) (lf 9731940485)) (node (lf 1482805) (lf 1135030264486920288) (lf 1482805) (lf 1482805)) (node (lf 1089988771729391762) (lf 927851480038883400) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507192107241) (lf 8117477196528920117260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237139) (lf 107215269134371) (lf 9003056050843736145988) (lf 1237139)) (node (lf 67623924949035) (lf 7527136358968959959068) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 122608700391444) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153056760913526968) (lf 14093533204) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1319055) (lf 1135002774548742190) (lf 1319055) (lf 1319055)) (node (lf 8412634141899923931268) (lf 1135002771931168814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 1564760) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 14093533220) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 990885382684606506) (lf 13355786375)) (node (lf 1400973) (lf 109964249694280) (lf 1400973) (lf 1400973)) (node (lf 12249124504285601153036) (lf 9298086856935755857978) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930667) (lf 1098953083654438920) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956875) (lf 3244381) (lf 13556596796) (lf 9731956875)) (node (lf 33538661720085) (lf 8264952072126085890064) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327403610181) (lf 1080976068271833164) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 91262015537172) (lf 16577880275) (lf 16577880275))) (node (node (lf 12349341832) (lf 107212048072720) (lf 990902974870650954) (lf 12349341832)) (node (lf 68723570860085) (lf 918820091528314908) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 127556167467044) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 765703198936973348) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362346513) (lf 1008905279020367907) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489772093634) (lf 7527136372163099492404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990851) (lf 122609640079442) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 7231889380094826070054) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13490069641) (lf 3506497) (lf 111062620389426) (lf 13490069641)) (node (lf 16040452263) (lf 1135019267223158860) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 7896125303430559924288) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 747674507984289804) (lf 16980517101) (lf 16980517101))) (node (node (lf 1224996691971784712) (lf 3178861) (lf 127550328864828) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 9298059812248247402512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 1135026961187029076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101521842143284) (lf 1062940778772611092) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 8043618171440365453450) (lf 900809546141335580) (lf 129757942218856) (lf 8043618171440365453450)) (node (lf 1564847) (lf 8265123215508996046876) (lf 1564847) (lf 1564847)) (node (lf 139103053766861) (lf 1004418177973239864) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672121417788) (lf 828760191729549348) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 417827) (lf 1080963977066709046) (lf 417827) (lf 417827)) (node (lf 12101460469257547055112) (lf 918833285667848244) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638241477) (lf 828737101985251336) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 101166210285606) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 11140562982) (lf 90117)) (node (lf 10773348927598900822020) (lf 900827140340645946) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 110514274869385) (lf 927840484922605620) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1098953083654012936) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033271307) (lf 3227973) (lf 129754318340146) (lf 5033271307)) (node (lf 1433745) (lf 1008919579315667022) (lf 1433745) (lf 1433745)) (node (lf 113813078204559) (lf 927847081992372288) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 93467883945996) (lf 16980484301) (lf 16980484301))) (node (node (lf 720655664502898824) (lf 3285391) (lf 1099005860212703292) (lf 720655664502898824)) (node (lf 101717107859607) (lf 6641611578635998052380) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 9298167939321234718810) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549813) (lf 97862440861716) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 927831143905607708) (lf 1098993765584666706) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 7084360467899201519662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103322218653) (lf 1564732) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 990889780730806308) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335435) (lf 3473695) (lf 129753513033766) (lf 1335435)) (node (lf 8486322024707295297670) (lf 918839888039215168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 7527136373262611120182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161895) (lf 101164197019656) (lf 7584161895) (lf 7584161895))) (node (node (lf 15944059559941) (lf 3342667) (lf 9002893914660080746552) (lf 15944059559941)) (node (lf 100617462112403) (lf 1080981571400237142) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020456222141603906) (lf 8855419045659984740416) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 882782498684698636) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 3391869) (lf 945863679793578052) (lf 46732801187861)) (node (lf 12953526455) (lf 819740899725983772) (lf 12953526455) (lf 12953526455)) (node (lf 104575551798932480008470554) (lf 909832137485139980) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781975) (lf 107758045659156) (lf 16577781975) (lf 16577781975))) (node (node (lf 120957017759884) (lf 864786796906020910) (lf 120957017759884) (lf 120957017759884)) (node (lf 46734412161093) (lf 7527172397661583638574) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1062972120760156228) (lf 1843297) (lf 1843297)) (node (lf 909407) (lf 129749620326436) (lf 909407) (lf 909407)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 1098971775351881770) (lf 9463472261)) (node (lf 58827831894059) (lf 1008911876090232867) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458688581) (lf 864793388674187322) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 909801897425715208) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3178841) (lf 909834881834975292) (lf 112710479093893)) (node (lf 33538661834773) (lf 7526974222785304559632) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610195) (lf 1135017065582329928) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248952553) (lf 120955675049996) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429642899) (lf 783715955024183312) (lf 120959567364166) (lf 14429642899)) (node (lf 138001260109995) (lf 8265006121918684200988) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 129755190755348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 16375513108) (lf 2056315) (lf 2056315))) (node (node (lf 1564827) (lf 864790095440904244) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 8264961099116549947444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925349) (lf 14967079004) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 16375513124) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 11945869362) (lf 13356032135)) (node (lf 1433647) (lf 1135017068199903304) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 9298167921729048674362) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788193594314408012) (lf 9395404812) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13892706443) (lf 3440993) (lf 1098989367538040892) (lf 13892706443)) (node (lf 93091568025196665124454420) (lf 7379562399781945344016) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327672045589) (lf 963883575726997582) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 115454224138260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107144219) (lf 1008913528579162128) (lf 120960372670546) (lf 6107144219)) (node (lf 68723570810909) (lf 9298077833243826683932) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555702301) (lf 11409285162) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250171) (lf 11140382756) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329821) (lf 1135006073083625524) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 8265006135112823734324) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 801715503818244104) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 8560054953404329705510) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155659) (lf 3457297) (lf 1062940778772791334) (lf 155659)) (node (lf 6912598055) (lf 963872585778118714) (lf 6912598055) (lf 6912598055)) (node (lf 110514207752328) (lf 1008905279020630068) (lf 110514207752328) (lf 110514207752328)) (node (lf 108203214782563847118569510) (lf 747672310840082440) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11476770955) (lf 3162439) (lf 1098976173398622258) (lf 11476770955)) (node (lf 1974417) (lf 119857706909780) (lf 1974417) (lf 1974417)) (node (lf 1071978770998050958) (lf 8855365002464456196160) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211047) (lf 101164465455116) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422740499) (lf 3482023) (lf 111063828348996) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 6862999529118679597084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 891817738707189768) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 12348489748) (lf 2023543) (lf 2023543))) (node (node (lf 85837127537679366701088780) (lf 963877533110681628) (lf 1098999263142838360) (lf 85837127537679366701088780)) (node (lf 17248559289) (lf 9297969756748374245422) (lf 17248559289) (lf 17248559289)) (node (lf 1135030266232520860) (lf 127556167467068) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606975724) (lf 882806686598234148) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1044926379995103270) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 927847087293972544) (lf 3825524745) (lf 3825524745)) (node (lf 120410416455883) (lf 900819986669961270) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040712) (lf 891787497708158984) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797105876965343236) (lf 3440975) (lf 12348751928) (lf 9887797105876965343236)) (node (lf 133603213631667) (lf 1008926176385433690) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222074355730) (lf 9298239982621621616704) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974385) (lf 9002893890470824935436) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 3539325) (lf 990899676335767620) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 7527109337371195686940) (lf 12953526453) (lf 12953526453)) (node (lf 121510733439179) (lf 1044940126306500620) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577896633) (lf 1098986069003108372) (lf 16577896633) (lf 16577896633))) (node (node (lf 221207) (lf 95668451049518) (lf 221207) (lf 221207)) (node (lf 97926681115943859833552900) (lf 918829987132964910) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12987084341976450695200) (lf 14966898758) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 107758045659172) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1105927) (lf 3162419) (lf 8707746001783609655338) (lf 1105927)) (node (lf 10994736881380117200906) (lf 1080969471201902627) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132458688525) (lf 9298023806540972556346) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 120955406614536) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3359067) (lf 990899676335603772) (lf 1171471)) (node (lf 64324987412501) (lf 9297861653864642740240) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995624981) (lf 9298167929425630068808) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 8707809035685718540300) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416376969) (lf 837759150552727568) (lf 13556711498) (lf 12416376969)) (node (lf 1126004372998078618) (lf 7600959364060951412764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057755) (lf 105015708942372) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 1098993765584617492) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826967) (lf 918833290969448500) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 837768492375031860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 15839256684) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 134148203937828) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1140924421) (lf 3244349) (lf 7305793456577180106802) (lf 1140924421)) (node (lf 11142328850567594852390) (lf 112163272949836) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886822541) (lf 7896107289032050409536) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177963) (lf 747674506507878412) (lf 16175177963) (lf 16175177963))) (node (node (lf 7600842263877932630150) (lf 3539297) (lf 15570108476) (lf 7600842263877932630150)) (node (lf 134152768102578) (lf 7896071233846752313360) (lf 134152768102578) (lf 134152768102578)) (node (lf 48934106587207) (lf 8265123242996786741326) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329300565) (lf 801731996492808212) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12550643867) (lf 810737553593761820) (lf 14764703832) (lf 12550643867)) (node (lf 532543) (lf 9298086840443081441308) (lf 532543) (lf 532543)) (node (lf 68725718556701) (lf 11946156082) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 1098969576328445988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1843361) (lf 878307492667850806) (lf 1843361) (lf 1843361)) (node (lf 57730333745223) (lf 7600959377255090946100) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 945830694041583624) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 7231925408891845099558) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 8707745999584586399782) (lf 1204357)) (node (lf 56628540203047) (lf 1008913531397734458) (lf 56628540203047) (lf 56628540203047)) (node (lf 127556839309448) (lf 9298122882434240004148) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638257831) (lf 93467615510536) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3342663) (lf 1062950674377441336) (lf 11476885643)) (node (lf 30240126951443) (lf 123151745450051) (lf 30240126951443) (lf 30240126951443)) (node (lf 50033618231379) (lf 1008911876090396736) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927727) (lf 76971720015884) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 3277173) (lf 8707773037675025088580) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7600869292068403839004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565960) (lf 1044940126038065160) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986798647) (lf 115454224334868) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736230924) (lf 1008913529384468508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 7527136368864564609070) (lf 581699) (lf 581699)) (node (lf 794719) (lf 13154902084) (lf 794719) (lf 794719)) (node (lf 1153060609204256988) (lf 1062950674377408548) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 97867943788586) (lf 2483101701)) (node (lf 7046897701) (lf 105564055699520) (lf 7046897701) (lf 7046897701)) (node (lf 129207314800843) (lf 7896125297933001785398) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241481) (lf 7305793433487435923464) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731940491) (lf 3162451) (lf 134152767569976) (lf 9731940491)) (node (lf 8929043885775664726162) (lf 1080987066810892384) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133605361344659) (lf 8265060189303468556360) (lf 133605361344659) (lf 133605361344659)) (node (lf 1657395039200723052) (lf 111060070252556) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3691175955) (lf 3506559) (lf 8707854102468317904964) (lf 3691175955)) (node (lf 33539064487979) (lf 8855274910680699322396) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 105014769303572) (lf 121510733373595) (lf 121510733373595)) (node (lf 16443580601) (lf 945866977925742612) (lf 16443580601) (lf 16443580601))) (node (node (lf 86441664369572614215221262) (lf 1008901984982138926) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125907840311429) (lf 981880382318870574) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564941984) (lf 14094426194) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 13288128548) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 127554758180906) (lf 9597689991)) (node (lf 12550758539) (lf 1135012670153392192) (lf 12550758539) (lf 12550758539)) (node (lf 59928551661581) (lf 918836584202731578) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 945830694444744712) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 3539291) (lf 909835981346619452) (lf 5301739535)) (node (lf 31339638464533) (lf 7084360451406527102992) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 963882476215369804) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846332147) (lf 8707854071681992327180) (lf 16846332147) (lf 16846332147))) (node (node (lf 12349341846) (lf 878307490117713936) (lf 134153975529546) (lf 12349341846)) (node (lf 35738222026781) (lf 8855337961075482624028) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 1826852) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 134148203937812) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214830097) (lf 107214463991860) (lf 2214830097) (lf 2214830097)) (node (lf 127008023060679) (lf 8855274923874838855732) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 16375513183) (lf 1990891) (lf 1990891)) (node (lf 2105597) (lf 1099005860212703268) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13490004103) (lf 3408193) (lf 8707746006181656166450) (lf 13490004103)) (node (lf 11745452175) (lf 1008918477656555596) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097464460) (lf 9298059838636526469184) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091621) (lf 1062926485121433612) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035172900632860393480) (lf 3342691) (lf 990907372917112892) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 9298023783451228373008) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 1135024762163740756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936101522781667380) (lf 945847186716147732) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12550627467) (lf 864776894657355804) (lf 127558113624156) (lf 12550627467)) (node (lf 1581247) (lf 1080949679992766492) (lf 1581247) (lf 1581247)) (node (lf 123709890977997) (lf 882810542673657912) (lf 123709890977997) (lf 123709890977997)) (node (lf 114852675792889672658419804) (lf 93464394285092) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 303139) (lf 981884785264377910) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 8855337974269622157364) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 1098953083653881864) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 8707664934791293583398) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 8707773021182350671910) (lf 1204359)) (node (lf 819750800901554310) (lf 900825489529700416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060747) (lf 9298167918430513791028) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781927) (lf 7748434226463977652232) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3162443) (lf 882806687940509752) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 138551552344148) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 63227623530515) (lf 8265105220901695832128) (lf 63227623530515) (lf 63227623530515)) (node (lf 16175194319) (lf 7305793435686459179020) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 3449251) (lf 120959433146436) (lf 14161436819)) (node (lf 4362543159) (lf 8264952078723155656732) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054346960968) (lf 860285394758287372) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2023639) (lf 134148203708436) (lf 2023639) (lf 2023639))) (node (node (lf 990879889489084556) (lf 810743601377476654) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630403) (lf 8043645202929371578414) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 1004418178778546244) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 491556) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630618117) (lf 3260715) (lf 909820588183748650) (lf 4630618117)) (node (lf 1333122668064718856) (lf 981890277923356707) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8634004080183119200394) (lf 1135007169977679926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537279629) (lf 3293523) (lf 990893079266000952) (lf 10537279629)) (node (lf 33538930286643) (lf 1135039058432458864) (lf 33538930286643) (lf 33538930286643)) (node (lf 1089990970752647314) (lf 963880277192114248) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175194349) (lf 8707773006888699510796) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237127) (lf 109964249595939) (lf 9003074065242245660740) (lf 1237127)) (node (lf 94902964506261946789871642) (lf 7600923335263932383260) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 111063492804628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140753999134904) (lf 720916) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1564833) (lf 819754099167117364) (lf 1564833) (lf 1564833)) (node (lf 1026930679425286276) (lf 6863008549512073887796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942181) (lf 778328) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 720932) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 828760191998033970) (lf 11208351879)) (node (lf 1941675) (lf 963880284506996808) (lf 1941675) (lf 1941675)) (node (lf 12249124504285601103884) (lf 981886979388637242) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930661) (lf 76968230027276) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731956871) (lf 3277149) (lf 945866977925742652) (lf 9731956871)) (node (lf 64325524299813) (lf 9297969740255699828752) (lf 64325524299813) (lf 64325524299813)) (node (lf 48933972254741) (lf 1135019264605585484) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 97859890610196) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 963859940119330832) (lf 1062960569982320714) (lf 1269787)) (node (lf 68723570860061) (lf 7896125283639350624284) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767885) (lf 12819152934) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980598971) (lf 801731996492808228) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509830161) (lf 1008905283517022260) (lf 6509830161) (lf 6509830161)) (node (lf 7896134315035445444742) (lf 7600923348458071916596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990819) (lf 1098993770618060882) (lf 1990819) (lf 1990819)) (node (lf 2105585) (lf 7453250308979743342630) (lf 2105585) (lf 2105585)))) (node (node (node (lf 900799099506311300) (lf 3522881) (lf 115460666966066) (lf 900799099506311300)) (node (lf 16040452239) (lf 113262784577614) (lf 16040452239) (lf 16040452239)) (node (lf 12322920488879339946054) (lf 8043699256020504772672) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175177933) (lf 7453232280287582666764) (lf 16175177933) (lf 16175177933))) (node (node (lf 1224996691971768328) (lf 3244397) (lf 129749620555836) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 918813494458548240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 1080987063388209236) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549875) (lf 11408850964) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286173) (lf 900827138327379996) (lf 134155988795496) (lf 1286173)) (node (lf 1581121) (lf 9298140883638609985564) (lf 1581121) (lf 1581121)) (node (lf 121510733389981) (lf 1044940129259290680) (lf 121510733389981) (lf 121510733389981)) (node (lf 114852675792886373586534460) (lf 97860561813540) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368227) (lf 1135007172595253302) (lf 1368227) (lf 1368227)) (node (lf 12101532526851584983048) (lf 8043699249423435006004) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16443613413) (lf 74770817515528) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 8117396146029278461990) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 91265371176998) (lf 155653)) (node (lf 1368103) (lf 918836589504331834) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 8265069185507607035956) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 6789149491433807593480) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3260741) (lf 134152364916786) (lf 5033517067)) (node (lf 1974447) (lf 1080977171206242382) (lf 1974447) (lf 1974447)) (node (lf 131405532684431) (lf 7896134310629814681664) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167116) (lf 801717703512834060) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1204243) (lf 3375473) (lf 7453376426261984362564) (lf 1204243)) (node (lf 135802102669479) (lf 7527055294175667142684) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 105012487421960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 1044932977064558612) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569877) (lf 89620667334684) (lf 9003002015344788996178) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 7527082325669036064814) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103053652125) (lf 778300) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224653533) (lf 1044932977064558628) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597579) (lf 3490079) (lf 134151559610406) (lf 1597579)) (node (lf 3825524773) (lf 918839882200670272) (lf 3825524773) (lf 3825524773)) (node (lf 99740291179273090748661770) (lf 864791189650931766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161893) (lf 828737104132898824) (lf 7584161893) (lf 7584161893))) (node (node (lf 42332338626565) (lf 3391821) (lf 108863999754296) (lf 42332338626565)) (node (lf 133602945179827) (lf 1135024764781297750) (lf 133602945179827) (lf 133602945179827)) (node (lf 102157552558725185994768402) (lf 9298140903429819285568) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 8117450174931155845132) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931262867980292) (lf 3416479) (lf 8117513256112264724548) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 9297978754052024352796) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 9396019212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 990899676335603732) (lf 16577781943) (lf 16577781943))) (node (node (lf 270363) (lf 878307492130979886) (lf 270363) (lf 270363)) (node (lf 97926090784102505085681668) (lf 900815588623450158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12987084341976450695256) (lf 1098986074036666436) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 115457138689183988937637950) (lf 134148203708452) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 7453367404769078444074) (lf 13221568645)) (node (lf 10994520702000933650442) (lf 1008911880586788928) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551710789) (lf 7896071256936496496698) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 8707773004689676255240) (lf 16846266603) (lf 16846266603))) (node (node (lf 13758472325) (lf 3211609) (lf 13153894460) (lf 13758472325)) (node (lf 64325524299827) (lf 702640712344371216) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972369429) (lf 8855401035659521736776) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837160) (lf 127552744914956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159239) (lf 810737552788455440) (lf 127556637229126) (lf 12282159239)) (node (lf 138001260109979) (lf 8855301932278463594524) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 134153237331988) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 115454627168276) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826971) (lf 878307492533633076) (lf 1826971) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 7084387492795500675124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990885) (lf 15570821224) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 115454627168292) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 990889780730888242) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 1135017070347386952) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 9298239979323086733370) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788191944845590604) (lf 76971719688204) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745222791) (lf 3473761) (lf 14093533244) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 7527136352371890192400) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 981897974504915022) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 5905874964) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 1080953530431176720) (lf 127557442535506) (lf 6107389979)) (node (lf 11658900736126696767540) (lf 927827290783072284) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725987057693) (lf 105014769680426) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 91265370996772) (lf 16846119099) (lf 16846119099))) (node (node (lf 15100813469) (lf 1135014320561684532) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 8855301945472603127860) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 74770817384456) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 8707628905994274553894) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 107763280150566) (lf 77978150488493595035746308)) (node (lf 3691307015) (lf 963877535123947578) (lf 3691307015) (lf 3691307015)) (node (lf 1044945627757707400) (lf 1080962874132299828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3227975) (lf 9003001997752602951730) (lf 13624254603)) (node (lf 131954281660560) (lf 119859854393428) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998018190) (lf 9298086860234290741312) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211023) (lf 891789696731414540) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570224147) (lf 3506545) (lf 7748542345840383574084) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 7084360458003596869660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 12818907144) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896983) (lf 101160975794196) (lf 7986896983) (lf 7986896983))) (node (node (lf 85837127663781805736280084) (lf 981874339434151964) (lf 1062977062656868440) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 819750795330633774) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9298167940976811278492) (lf 134153237332028) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153060609606975708) (lf 12348489764) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1089541) (lf 3227941) (lf 8560280133385698639910) (lf 1089541)) (node (lf 7046897703) (lf 927847081589628992) (lf 7046897703) (lf 7046897703)) (node (lf 129206509478091) (lf 8265042165009354391606) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175145191) (lf 9127297032) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797112474236461066) (lf 3457359) (lf 120958627840056) (lf 9887797112474236461066)) (node (lf 133603213598867) (lf 1080983768276009050) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361377491) (lf 7600977402648716738632) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242088) (lf 7453376395475658784780) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 1044942872669519940) (lf 83418980840616371454885892)) (node (lf 1515701) (lf 7600896313666168111132) (lf 1515701) (lf 1515701)) (node (lf 138003542139091) (lf 1062954524816015372) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577798329) (lf 13288128532) (lf 16577798329) (lf 16577798329))) (node (node (lf 221199) (lf 107214061338670) (lf 221199) (lf 221199)) (node (lf 125907840344261) (lf 927837186387722286) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450662432) (lf 13556768842) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105567) (lf 1044942872669356068) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617319431) (lf 3227955) (lf 115460130095146) (lf 2617319431)) (node (lf 12550791339) (lf 1080969474624847936) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710733) (lf 900822185693216826) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 127552476479496) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973579) (lf 3391835) (lf 1044942872669356092) (lf 1140973579)) (node (lf 33538930286629) (lf 7084333429808762830864) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135158341) (lf 9298239987019668127816) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 990868890010189836) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416458889) (lf 864770297587589136) (lf 120959835799626) (lf 12416458889)) (node (lf 1126004372998013082) (lf 900805693018800156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555816989) (lf 12818284580) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255332411) (lf 120952453791764) (lf 8255332411) (lf 8255332411))) (node (node (lf 1564815) (lf 918841538447507508) (lf 1564815) (lf 1564815)) (node (lf 118211393167559) (lf 7896044232040197341236) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 15838576735) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 1044956066809085988) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4899086345) (lf 3277117) (lf 107764085456946) (lf 4899086345)) (node (lf 11142328850567594852366) (lf 963882481382768716) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472097464516) (lf 8043681241621995257920) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639757) (lf 76969840771084) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 3162467) (lf 15838576700) (lf 1187857)) (node (lf 16376045746) (lf 8043645186436697161744) (lf 16376045746) (lf 16376045746)) (node (lf 65426915254343) (lf 981902372551442516) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329300533) (lf 91263491948564) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14698127515) (lf 878300893853155356) (lf 15570108504) (lf 14698127515)) (node (lf 516155) (lf 963856087936303132) (lf 516155) (lf 516155)) (node (lf 68725718491165) (lf 14966734898) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366077) (lf 828755793682972708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15100813457) (lf 918834390481076278) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 900818887158333492) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 74772696432648) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 7453286337776762372134) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 108862791794726) (lf 1335429)) (node (lf 100617059360903) (lf 1080966176089964602) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 8265123228703135580212) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 801715504489578504) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3424585) (lf 1098979471933276216) (lf 13624369291)) (node (lf 63225610018867) (lf 123158389325908) (lf 63225610018867) (lf 63225610018867)) (node (lf 47834460741651) (lf 1080969471202066496) (lf 47834460741651) (lf 47834460741651)) (node (lf 7449731119) (lf 990868890009960460) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 3309941) (lf 9002920942854914785348) (lf 14161207443)) (node (lf 1515577) (lf 810733700471226396) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 1098983321566609416) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986667575) (lf 5906071572) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230797) (lf 1080953531236483100) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 7600923345159537033262) (lf 614467) (lf 614467)) (node (lf 778331) (lf 13154115652) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 1098979471933243428) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 828755793951522858) (lf 4630585349)) (node (lf 7046733833) (lf 107215269298240) (lf 7046733833) (lf 7046733833)) (node (lf 120410416439435) (lf 981884780365381686) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175145161) (lf 107761266884616) (lf 16175145161) (lf 16175145161))) (node (node (lf 10537246859) (lf 3195219) (lf 945857082723811384) (lf 10537246859)) (node (lf 8929061900174174208146) (lf 1080987068958376032) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089990970954113218) (lf 8855355999663247949896) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657395039200723048) (lf 7748542315054057996300) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5838659603) (lf 3539327) (lf 9003002007648207601732) (lf 5838659603)) (node (lf 33539064422427) (lf 9297996768450533867548) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407855819) (lf 105015306240020) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248886969) (lf 111056580591636) (lf 17248886969) (lf 17248886969))) (node (node (lf 1319067) (lf 1008913530592428078) (lf 1319067) (lf 1319067)) (node (lf 1026932878649893058) (lf 1008901980485746734) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140752589668512) (lf 14093639762) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056415) (lf 13556596772) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 134151828045866) (lf 10134560903)) (node (lf 15772115115) (lf 1135014321366990912) (lf 15772115115) (lf 15772115115)) (node (lf 59929625468941) (lf 8855355991966666555450) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224444023324234301610) (lf 990866690986934280) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239495) (lf 3178845) (lf 13288128572) (lf 3154239495)) (node (lf 64325255864357) (lf 7527082309176361648144) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672078421) (lf 981896874993287244) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662547) (lf 9003056020057410568204) (lf 16443662547) (lf 16443662547))) (node (node (lf 12349259912) (lf 918823943845543952) (lf 8117513259410799607882) (lf 12349259912)) (node (lf 68723839311931) (lf 9298059818845317169180) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605901) (lf 122609640030244) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 1098999263142838292) (lf 16980599027) (lf 16980599027))) (node (node (lf 4362346525) (lf 963877534721294388) (lf 4362346525) (lf 4362346525)) (node (lf 118210990497927) (lf 9297996781644673400884) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 16376389748) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 6567806593440074252326) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9731907717) (lf 3440961) (lf 9002893911361545863218) (lf 9731907717)) (node (lf 16040452267) (lf 1008918479804039244) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 7600977398250670227520) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177957) (lf 6272640659568023879692) (lf 16175177957) (lf 16175177957))) (node (node (lf 1224988445433233416) (lf 3539303) (lf 1098993765584617532) (lf 1224988445433233416)) (node (lf 30239992635415) (lf 7527172381168909221904) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 1008926169741606996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 91265370996756) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14698111115) (lf 864780749122306076) (lf 129757136912476) (lf 14698111115)) (node (lf 1564859) (lf 1134992876326518812) (lf 1564859) (lf 1564859)) (node (lf 139103322218715) (lf 12819300408) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 1044928579017981988) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 319523) (lf 1008906383028650038) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 9298059832039456702516) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 747672307484622856) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 828753594928267302) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 11140792358) (lf 1335431)) (node (lf 1035927981531652258) (lf 900825483422752832) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979639883) (lf 9298239976024551850036) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 801715506368626696) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559947) (lf 3244363) (lf 8117450199120411656248) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 981902379597906006) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026216531) (lf 8855401031261475225664) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194287) (lf 7453367388276404027404) (lf 16175194287) (lf 16175194287))) (node (node (lf 945853788618670227) (lf 3187075) (lf 127556503011396) (lf 945853788618670227)) (node (lf 4362543157) (lf 8855247889082935050268) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 860288693293219852) (lf 1794139) (lf 1794139)) (node (lf 2023607) (lf 909834881834975252) (lf 2023607) (lf 2023607))) (node (node (lf 120957017759898) (lf 878300895061114926) (lf 120957017759898) (lf 120957017759898)) (node (lf 1663171) (lf 8265006131814288850990) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 122608700555332) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 5906071588) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 93464394432554) (lf 2483200005)) (node (lf 1333122668064702472) (lf 981890282822516800) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 8634058123378647646346) (lf 7379562422871689527354) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742795) (lf 108860778528776) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479126669) (lf 3424597) (lf 1044936275599753272) (lf 112710479126669)) (node (lf 31339638579237) (lf 6641530507245635469328) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206034056095482002) (lf 981894675970031688) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194345) (lf 9002920912068589207564) (lf 16175194345) (lf 16175194345))) (node (node (lf 1499287) (lf 112161125400643) (lf 8560199086184591867974) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 864776895999770652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1564692) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 135256306679992) (lf 14764703764) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1826977) (lf 837768497676632116) (lf 1826977) (lf 1826977)) (node (lf 1026932878448541828) (lf 7084369478396991160372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942187) (lf 1826904) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 14764703780) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 101167015591986) (lf 13355835527)) (node (lf 15906201741) (lf 981894683016511560) (lf 15906201741) (lf 15906201741)) (node (lf 121509793849541) (lf 1008908577555513402) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 747674506507747340) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745239183) (lf 3318163) (lf 111056580591676) (lf 11745239183)) (node (lf 64325524299797) (lf 7084369458605781860368) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327403610133) (lf 8265123241897275113548) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315731) (lf 4026826772) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946378259) (lf 963877532305375248) (lf 8707854105766852788298) (lf 1946378259)) (node (lf 35738221977629) (lf 8043699236229295472668) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057749) (lf 14966636582) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 91263491948580) (lf 16846315739) (lf 16846315739))) (node (node (lf 6510092321) (lf 1008905279020490804) (lf 6510092321) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 864790090139303988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 630578715964833800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105569) (lf 93469628776486) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1138699) (lf 3547567) (lf 11946098738) (lf 1138699)) (node (lf 131403384971431) (lf 963883583041880142) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339945998) (lf 8265060184905422045248) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127590605) (lf 91268860657676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956873) (lf 3260781) (lf 134148203937852) (lf 9731956873)) (node (lf 101717107957927) (lf 1008885487811330064) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1135030259721961556) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662517) (lf 97860561813524) (lf 16443662517) (lf 16443662517))) (node (node (lf 51129237069837) (lf 918823944650850332) (lf 134156257230956) (lf 51129237069837)) (node (lf 70922862567457) (lf 9298167905236374257692) (lf 70922862567457) (lf 70922862567457)) (node (lf 139103053766813) (lf 1098983324787834936) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 882803388063301668) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1400995) (lf 864793393975787578) (lf 1400995) (lf 1400995)) (node (lf 12101532535098123534344) (lf 8265060178308352278580) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906676933) (lf 9127100424) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 9002839861568947552294) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3408145) (lf 990883183661121574) (lf 286725)) (node (lf 3691372583) (lf 927843788759089210) (lf 3691372583) (lf 3691372583)) (node (lf 128106595131529) (lf 963869282075836468) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 747672308961034248) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3293509) (lf 945853784188928050) (lf 9597722763)) (node (lf 1581201) (lf 1135020366734786638) (lf 1581201) (lf 1581201)) (node (lf 1071978770998051014) (lf 8043708263219759530048) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1957999) (lf 7231925394598193938444) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3408241) (lf 108864805060676) (lf 3422724115)) (node (lf 100617327796375) (lf 783712102706954268) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 860288693024784392) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461493) (lf 1098976173398310932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51131384569869) (lf 107212853379100) (lf 1044956066809086040) (lf 51131384569869)) (node (lf 11806492703664705568800) (lf 810743596075876398) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135030266232520908) (lf 1826876) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104664527069) (lf 1098976173398310948) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3522847) (lf 945847187119161382) (lf 1335443)) (node (lf 2617548809) (lf 918841539252813888) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233316286277107722) (lf 8265006136212335362102) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047258185) (lf 8560117987306438590472) (lf 7047258185) (lf 7047258185))) (node (node (lf 42333143965709) (lf 3359055) (lf 111063023042616) (lf 42333143965709)) (node (lf 133603213615283) (lf 1135024766928781398) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438002440724053245970) (lf 8855446067257749012544) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 8560172032700990390284) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981046450943836164) (lf 3441021) (lf 8707809066472044118084) (lf 10182981046450943836164)) (node (lf 1515703) (lf 7084387479601361141788) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357895706) (lf 14966423564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1044942872669356052) (lf 16577650871) (lf 16577650871))) (node (node (lf 270351) (lf 918829992434565166) (lf 270351) (lf 270351)) (node (lf 97926681079912863791333380) (lf 8265042160611307880494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517664) (lf 1099000917779185732) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105595) (lf 13153894436) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 107763548586026) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 1008911876090257472) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 42336231399437) (lf 8265006138411358617658) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 115457848393736) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758603405) (lf 3277145) (lf 945863679390810172) (lf 13758603405)) (node (lf 29140480991253) (lf 8264843985735028801552) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995625029) (lf 8265123239698251857992) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 129751768203276) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 878300893047848976) (lf 129755660517446) (lf 14429642887)) (node (lf 855786745484361882) (lf 9298023790048298139676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555817045) (lf 134155384815636) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615723) (lf 990907372917112852) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237135) (lf 900818892459933748) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 7379535397975390371892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 15570108511) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 120952453791780) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122313) (lf 3506491) (lf 1044932977064640562) (lf 1122313)) (node (lf 61026049810471) (lf 112161125466188) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 7527172407557188288576) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788193594314358860) (lf 1044912086343385100) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892706439) (lf 3490145) (lf 720956) (lf 13892706439)) (node (lf 134702591025331) (lf 7600923328666862616592) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 1008919572671791182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 127550328438804) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537361555) (lf 1134996725959720976) (lf 129756465823826) (lf 10537361555)) (node (lf 11658900734477227950108) (lf 8043708243428550230044) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725718556749) (lf 882810542271004722) (lf 68725718556749) (lf 68725718556749)) (node (lf 9298289549712696230074) (lf 990883183660941348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319057) (lf 837769597188259894) (lf 1319057) (lf 1319057)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 882780298318872584) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 9002776811174164250662) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 7748515307749944885286) (lf 1106053)) (node (lf 6912663591) (lf 981886984287633466) (lf 6912663591) (lf 6912663591)) (node (lf 1044945627757707400) (lf 1135006070466052148) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577798375) (lf 9002758780282980319240) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3260743) (lf 12348522552) (lf 11476787339)) (node (lf 1466419) (lf 123151745450019) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 963875879145603136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 9395732492) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570256915) (lf 3539313) (lf 909834882774548548) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 7379508363183486566428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 9127583752) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986896951) (lf 107756703416340) (lf 7986896951) (lf 7986896951))) (node (node (lf 85837127663781805736280076) (lf 981891931620196380) (lf 1099005860212703320) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 837765193840148526) (lf 1597507) (lf 1597507)) (node (lf 1135028616763637916) (lf 134155384815676) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1153060609606910172) (lf 101160975794212) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 872488965) (lf 3260709) (lf 8707854085975643488294) (lf 872488965)) (node (lf 7046750217) (lf 927848738507571264) (lf 7046750217) (lf 7046750217)) (node (lf 113813212455051) (lf 9298059833138968330294) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638257865) (lf 74772696760328) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797112474035109892) (lf 3490127) (lf 127555697705016) (lf 9887797112474035109892)) (node (lf 6863008549520194945170) (lf 1135026963804553306) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410953375891) (lf 918844280784126024) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323242088) (lf 108861046964236) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182981059645553156100) (lf 3383707) (lf 1062957271447437380) (lf 10182981059645553156100)) (node (lf 1581241) (lf 837755298235498524) (lf 1581241) (lf 1581241)) (node (lf 121510733439131) (lf 1062972117002059788) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248985321) (lf 108857557303316) (lf 17248985321) (lf 17248985321))) (node (node (lf 188431) (lf 963865988708352046) (lf 188431) (lf 188431)) (node (lf 112713432342661) (lf 8265069182209072152622) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668572) (lf 14966931530) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105535) (lf 1062957271447273508) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 11409227818) (lf 4764803079)) (node (lf 11745452171) (lf 1080969471201927232) (lf 11745452171) (lf 11745452171)) (node (lf 59929625468997) (lf 8855337977568157040698) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250187) (lf 129751499767816) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973575) (lf 3473755) (lf 1062957271447273532) (lf 1140973575)) (node (lf 33538930286613) (lf 783705505637187600) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 927853679062138956) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 1044912086343942156) (lf 7718199347) (lf 7718199347))) (node (node (lf 101165808402568) (lf 864780748316999696) (lf 127556905664586) (lf 101165808402568)) (node (lf 9224227823600260169882) (lf 8043681221830785957916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 1564708) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255266907) (lf 127550328864788) (lf 8255266907) (lf 8255266907))) (node (node (lf 8191210140627507527822) (lf 927840490224205876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486189767) (lf 8043618184630142189620) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892547) (lf 15839518828) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 1098999263142838308) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 7748515314347014651954) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 963882483530252364) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990904631520952460) (lf 8265042170506912530496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980484331) (lf 9395535884) (lf 16980484331) (lf 16980484331))) (node (node (lf 9346855575561) (lf 3228003) (lf 16375513148) (lf 9346855575561)) (node (lf 16376070325) (lf 8265006115321614434320) (lf 16376070325) (lf 16376070325)) (node (lf 48934106488855) (lf 1008923970718318676) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 882796790993436692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550627475) (lf 819744752848519196) (lf 15838576728) (lf 12550627475)) (node (lf 516151) (lf 981870486714220572) (lf 516151) (lf 516151)) (node (lf 105181121531399715726983244) (lf 1004418177570586674) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727329235005) (lf 93462515236900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15101075617) (lf 927841589735833654) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 8043681235024925491252) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 990866690986377224) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 97867675353126) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 111061815083046) (lf 1597573)) (node (lf 127005875364007) (lf 1135009371618508858) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 9298140896832749518900) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 7453286321284087955464) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3457353) (lf 107764488110136) (lf 13624500363)) (node (lf 32439284424723) (lf 131954482479188) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026200147) (lf 1135012667535818816) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194347) (lf 1044912086343712780) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 3342709) (lf 115461874925636) (lf 12013756563)) (node (lf 35737953558581) (lf 7896017197248293535772) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346977364) (lf 105012755857420) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2023667) (lf 120952453562388) (lf 2023667) (lf 2023667))) (node (node (lf 121506840682637) (lf 1134996726765027356) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 864786791604420654) (lf 680003) (lf 680003)) (node (lf 778327) (lf 14966882372) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 107756703416356) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 101166478721066) (lf 1409392645)) (node (lf 7046897673) (lf 963875884313002048) (lf 7046897673) (lf 7046897673)) (node (lf 8634058124478226456770) (lf 1008906378532257846) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1080992019110461640) (lf 7748515291257270468616) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758472331) (lf 3227987) (lf 8117513249515194957880) (lf 13758472331)) (node (lf 8929061901273685835922) (lf 1135030262339436640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 981902380672499858) (lf 9298077857433082495048) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200706664) (lf 909804096448970764) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5838921751) (lf 102265520676922) (lf 8707908145663846449220) (lf 5838921751)) (node (lf 67624059232299) (lf 7379562406379015110684) (lf 67624059232299) (lf 67624059232299)) (node (lf 120410684874907) (lf 107764957872148) (lf 120410684874907) (lf 120410684874907)) (node (lf 140753999134952) (lf 1062960569982205972) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1319063) (lf 1080959579020197934) (lf 1319063) (lf 1319063)) (node (lf 918844288368394372) (lf 1080959575597416494) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 14966997074) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 111056580591652) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 8117513241818613563434) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 918844286085726280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285601153092) (lf 9298077849736501100602) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 1062924286098604040) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3195229) (lf 1044943972181000252) (lf 5301985295)) (node (lf 64325255864341) (lf 810727103401459728) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076821) (lf 1008918473160163404) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662515) (lf 9003074034455920082956) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165808402568) (lf 927831143100301328) (lf 8707809069770579001418) (lf 101165808402568)) (node (lf 33539064504349) (lf 7600977378459460927516) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398229021) (lf 14965997604) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599019) (lf 1062977062656868372) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830173) (lf 981891933230809140) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 7379562419573154644020) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 115461539430482) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 765703200144965670) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13490004101) (lf 3473729) (lf 108863597101106) (lf 13490004101)) (node (lf 11745419407) (lf 1080976071694614604) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097415308) (lf 918839882737614912) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091597) (lf 6567788564747913576460) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1224996691971784716) (lf 3211625) (lf 120952453791804) (lf 1224996691971784716)) (node (lf 93696104730989123407855654) (lf 900799095949033488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1080983764853276756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676543674628493180980) (lf 990883183660941332) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14698373275) (lf 878307490923020316) (lf 134155183489116) (lf 14698373275)) (node (lf 1564855) (lf 8265105201110486532124) (lf 1564855) (lf 1564855)) (node (lf 123709890977949) (lf 14966784056) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 1062942977795899428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 57730333745161) (lf 7600977391653600460852) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 801715503818375176) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 7231952430489609371686) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 120957419880486) (lf 1597575)) (node (lf 1035923583015338118) (lf 900827140743299136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081278475) (lf 7527109351664846848054) (lf 50033081278475) (lf 50033081278475)) (node (lf 9076870068535266164902) (lf 8117369107938839773192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42332338626571) (lf 3260747) (lf 8560172056890246201400) (lf 42332338626571)) (node (lf 92487031319405306755432466) (lf 1008923975214694486) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033618214931) (lf 9298122889031309770816) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943823) (lf 107761535320076) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004465171) (lf 3219847) (lf 129755526299716) (lf 29139004465171)) (node (lf 12416639157) (lf 9297969746852769595420) (lf 12416639157) (lf 12416639157)) (node (lf 51133398278219) (lf 882810539720867852) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 13153894420) (lf 16577880279) (lf 16577880279))) (node (node (lf 990879889489084556) (lf 819750800632234030) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728707) (lf 8855301942174068244526) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 990899682979577924) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 120952453562404) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 1044928579018129450) (lf 4630683653)) (node (lf 1400875) (lf 981890277923381312) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 7527136375461634375738) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 891787498916200456) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758505101) (lf 3408215) (lf 8560280143281303289912) (lf 13758505101)) (node (lf 31339638579221) (lf 6862891436130552741904) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076883) (lf 1008916274136907848) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175177961) (lf 115458116829196) (lf 16175177961) (lf 16175177961))) (node (node (lf 1761431) (lf 123156241842243) (lf 8707773038774536716358) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 7896071240443822080028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 778260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140753999036600) (lf 15570108436) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1269911) (lf 878304193998700596) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 7527091336166825705524) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 14765514844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 15570108452) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 9002839868166017318962) (lf 11208417415)) (node (lf 1941645) (lf 1008916278633300040) (lf 1941645) (lf 1941645)) (node (lf 130305886871749) (lf 1135009369000935482) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788193594314408036) (lf 882782497342128140) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3375457) (lf 990902974870536252) (lf 13892722831)) (node (lf 64324987297813) (lf 7084387473004291375120) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045637) (lf 9298140910026889052236) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 107756703219732) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946378251) (lf 981874338628845584) (lf 9003074068540780544074) (lf 1946378251)) (node (lf 68723839311925) (lf 8265060165114212745244) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555767837) (lf 882810541734133802) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 882796790993436708) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319069) (lf 1008913530995081268) (lf 1319069) (lf 1319069)) (node (lf 8486466154191170060422) (lf 7896071253637961613364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (node (lf 2105537) (lf 7748398214159633039398) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1812045835) (lf 3178821) (lf 120958225186866) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 981897979403911246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339913230) (lf 8855355995265201438784) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980484325) (lf 8117315066942334484492) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940489) (lf 3309933) (lf 1044956066809086012) (lf 9731940489)) (node (lf 101717107957911) (lf 1080943082922999824) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1135039055815114836) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 882803388063301652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 33537319477269) (lf 918820090991370268) (lf 990907372917162066) (lf 33537319477269)) (node (lf 11806208975238779568160) (lf 9298239962830412316700) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139103322218701) (lf 107764957872188) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067245789) (lf 11945787428) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1466531) (lf 878307492936286266) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123517960) (lf 8855355988668131672116) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443547845) (lf 74772696563720) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 882796790993616934) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p35285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207a965c1dd25954b860b287530926149296fc75b069116b62c985ac877701141dd52dd8d321a5c2ee52db86ee04f418552d98176068275ec44508a63af28c2cf2b2262131489451359eaa44d42679184a5af1ea43d88788a5ab0e4401f812b251a0ea225cc6e109714b4e0b480b503314b463ea86790f154b3e2cf872307a6141a87acf1b21ea133c86852cd83d6054a25cc11b09714b2e2c987d10b52489c1c252c982c6124c29152c7873a194c2ee4e7f9dee39fc0c09006877b011c1de434b86ea0d2a962c63f010216fc12488f3107f21bc41f52c3a5764afa960c17306994afe02b8220a57b16742cf84b4a577186c30b87c2853b07e414e52b9898a133c71c52b783be053a95ac75b069548663ea9218871b1f641c652b3873e12e2958c13d06214abe0fd861304394ab61b981e90719473e068836f0d1e1f3491986b51083473c42052ab81a209ba1a6c37506993b4e1ba875b06993aee31f864122253ae635286a10bb93aa62758518874b0e441d24ea583ee020412545b58fc216d274ece9d1d523a942228ed29d533a7475c84431d513ae62248e9d9d763ae42278e9ca55347243fe52a78f621e9c39f52a58f8e1dda951c13f0a0947061ca864123824a6a899c44b088e44ca950c03b25314a7e0da81bf02a14a761ba86d30dae0d2294dc1f7010a092a94cc5eb0755221e46e8886a52f06d40df8156a52b042401e82df09a247b4949d1e702554a4646e8814a51f1b0c35e87c2a51b222440bc86f102d46a630e91a8a517048c0c642198f6e1ecc10c827e8fcb0dcc3f281ef07194a263f285b2a50f1f643c752858d1e0dc4068826ca5071acc940c923124a241a93fc7cb070549f62c987cd0b5549ee2f48033240d49e62f4876d0cc949de2f6863f03ee0204101824924eb472441452738d9a1374083812b053a49c64258810a4df49143e987c2a4cb1f94932526d8e5a1cd43e1526b89ba04aa934c27f012203a421d5267810a0922425c91d109549962cd81ef0b69498e06f8102a4c3498488f85ef22f949862f485eb224105662ee86fb0d0905560aa81b702b1497e08d84bc85f30dbc17c522386d6488a92ec035074d496e17e91a8a4b34464227916aa4af023421c525582da05a421c4ce5895e3392929c87124a324bc420524f83760734081418b8b2616ac0c5924d91c2492e492881aa4931f342c9868d08fe1ad4923d1cf114d49163ab87550bb9087e0fd821ea487023421d51a983f646a291bd243223e48dc8855243a486111c2228ec6a48745442298eb2a483089c7e0523f86e60e3291ec1ad01ed48ee3ac857d0f1d48e60b18526a46f11342228e9ea46b1a3c35a52338d1e081c137448b8b4203a42455231811a10f2917c57d0f2148b6916911f08a23b1a916c44f08aa3a7a915cec322ea114c88d52298b26077491185ab244f21e4473c8e911cd48961b7831b244707741c3522186de081c347826f035e0bea90fc13d03d20c8c0ab521d8ea6059419e521b86ea1d8c90cc6970f85485e2ce83750eca1f0a0d1c6e102360aca0d0c1a1036a068a905c5bf2416199290ac2cb09ca041c09652138c1201441e447fb812617442e785cb04ae05bc01547419056247c3fd473d8e821ea439e52118faa1e22907c8fb105948363f4887ea41723e448e88ec840707cc01c8202a41318f4330520783e6481616d8202a4071db4331520183be054a8ffc88311f7246447d51fd85b647ee3b686f6a3f31c9c0a4830ea3ef07cc101489b9136247443f51f58032004403d51f38bde00fc27283aaa3e317642e283bd88d20ef28f7c4d1021204b28f6c5f105be080a8f5c727029214128f4c12d23cf20bc409c9031025479644d891d0ff9478e394872f0f85478602383b8a3bf1d6429f51dd8b3616d28ecc39d23b1199e309830300be0882331c6670b72198a8edc63d089219928ecc653012e10ea8ebc763069147562ee86a90da61f0a8e9c84b123a2442245c6a709151e4e2d086a7091d0ede1cc83b68f231e443d38792a3731684245489191ba224241bd1b9106d47463d286b5125a473e4978904a39b247444d488b87320ef23f4c7e911153f2612f8fc891430e6445051cb806600c477051c9923a20da003c007000618fc1245045827e073a45cc63f0c7a41123f7c7ef1171471e30183c691ef119c1de47eb8fd623da427c7ef109d471612c8f70a3870e641dd51c1884a46fe3f9883ca37b19948ddc89b2373247447c51b78f8e1ad2450c5ff07791fce3f988a0909b213441cc919107146d607d91b391ca202e485880aa363050c0a3802a828305140a0802aa35f04ec09c802aa35b1d640b6853ea357034407c51a980c608828d3c59d0856122a3fcc861125e24821c2c36b07091fde34787cd0b2a03440ed85ab11be23943fc87f71196202c484852701ee113435950b5811e09cc12b509ba13612fc2699098a137426c26390b4a34b06dc0df819ea347077c09e8156a34305a40b6843ca33346648d082bb85760b347bf51a1a0c60af47cd505f9d0a39b41648e9885a3417c16882bb059a3e1a8cfc7af0f4e05ac1a5519d8a3e29c28cdd19b20bf417c16282db1ef1417e7ca82c120bd466e7c4905b059242528ccd05d1f1a0b048475195808e46528cbc4c109a63d1a8c4d1971da211448c4519788a6113c766519588c20ef28c9c1dd0705) (ReplayFast.packedGroup 6 0x4cce02a807aa663058c997c749265b124c292532b8b564ca6473890ca64f229c40253258d2a09ba991c613257d4c8607c92ab0d694c7e3f78884a63b1d24292531b888e3e9a0abc1c702ad4c663bc93179206238298ad29b262746cc07c530b83d64772983c1e523b94b961c292e190f2239c2d552c9910e209202ac05300aa073a962c7f1104946d68da929aa58706cc47952b181ee1acc955c80f121d4a862f79306a5331a6c3625295879a141a944c749123549fe06980f8a4e71f242b285a8a4d72424359486990d223aa934c23f067d499e08d86e1056949763bb85e90ef148e60fb92c482b317ec0ac47f78a921fda916c377256148ae0fd92c2a45307e4939418b83ae062a912c39d24d146168079184a43316549645215806249aa8fec5f123f9481e1b59228a3db48b491551c786ea4c2a8e0c59d25c946ae2ca92e0a2671134899519388a64a8249ac757243124ce04291c092630dc4955492f8b364a22496c36b24fd24960f9929492470e4494c491f8722497248ec64124cd246e2ca923892330e4c8e34913807a47b2485c5f1240d23a63e8922491bb00fc90a429b83f20a6a1c3c36b070d09b61b8826c848f07dc123424b83ee092a124c1f7049110a61ca842891a307648d545ab8b2616aa1e1c39307850f261c983c885f70dbc17d426f86e209ba134c37104d110961ca842485ef0dbc17b426b86e209aa122c1f704890a7e0fc829e90fb0dac8c9438386d60e0a1c0c36b07010dfe1b5837e874f0e441d343ab87220eaa253c397094d0f161c983c4878f0e4c1e343cb87260f2a251c397094512ae1cb84aa894b0e5c25245238b2a148a293c5950a4d11f62cc847c8a431654290482190fa208243dc87d10f521a643e886890bf21f442f484990fa2122407c87d101d06ce47481b2903b23a440e48af91d222ba437c8e911a12036474880c801b21bc006483390de20ca401c86f1005214643788508fe323743f8480191ba200245dc8dd117524264858908915b242c45648979216225a422c90b108922f648d88bc90a7246c42948c19236230244ac91b1129240e4928922919b249446648a5924a2292431c92510c523be49788ee8feb24bc3fa48cb925e232a453c92f114d2186497886090ab24bc42a48f59206244a46dc90311b5231e48188c690db240c43648d99232236244ec919113921ae48c886a8fff24643ff48c5923e2312476c91d11d91f9e48e87e69167247445947a5926a1e92479c9330f4923c649887a491df24b43d2460b91ea182a2dfc8ef0b7d23b647685be904f23cc2df482591e216fa0d9c8250365208e41181b29043209c0d947f5904206ca006c7f500191fc63f8800c8fdb1fb400647e78fce003240dc1d70b2616ac4708925103605840c689230e961ddc46f892f10c20b2c19e520583e617a4902433b86da0cea19ec36d06790cfe1b6833e8a53165429445258b2a1492279c59709e513de2cb84f689f7165c27d44f58b2e13d227cc59709f111ee2cc847a88ff166423f4423872a108a213c395084d10861ca842089530e5c25445a98b2616a22d2c5930b49169e2c985a6a32f136c8cb48f7873223da978c1dd25e14b7e1ba92de87770e641dd51df8b3a477a2dac59b0b690e361b9838ca57f07ec95f43bd87320ef2951c59f25454b1e0fe92c6a56b0dd495a52ad86524ab292dc61d24b54a6e0ed927ca4471f4491142198c824a6a072c0e5043149561ce9254a4af0e7492b525f8dc2497a918c39d246147ce1c891f2a62317b4101521d86da4872921c39d2485484e1c99212a3e3011c8f851e1873247828ebc37523ad46b62be91ac84ff0de413f448f8b42123a8cac39d23290ee61cc83b88a77167429d43b587320ed221fc39d087d10e61ce8438886f0e7421b44898b421222243c5a1090d12362d0848c861b0ddc186431186ee0c42189c377062512d61cf84b4869f0dd41a7434986ea0d221a3c375068d08860fd8220843b07ec10e422383f6088a85ac1fd21690abe0ff82ae856707fc15944bd873e12f225bc39f096d086e0fd821a87bf0e6c1ef45098b3e1422283c59f0a0d14162cf850486170ddc185430f86ee0c3a15bc1ff056d0ac60ff82b0856b07fc15a425783fa095a1f0c39b07c10f761cd83dc87b30e6c1ec43db87360f6a21dc39d087510f61ce843c89770e7c25d45018b3e1402281c59f0a05150e2ce85428a7f167429f453d8b3a14f22a0c59d0a8146861ce91a08b63166c2d845af8b3616ba2d9c59b0b654be61cd92f8a5e70c9c97952bd873e4af28f5c59f23d5068e0ff81a2a3f30ddc8fc466783f6199a987c03f07514c3694683a8906b246c41a4859923621628e9d1d305394c2e1268346a61305ac0cc53078dea0ea4982c88712294c0e08392d4902b237440a812ea60306640b68586a5ff4a4448a52fd8c36184c39c48f78bfa23da97dc6690ce6177297cc0630c3a0f8297bc0e501c200aa1d4c39107514bd62e7801f043d4bce1bb871d027a0c3a978c5930fa216a2977d2dd0d89403e80792ed8986137426c8f20a5970d4c965500fa01e13442668f22a01f3d1427291229de71d642be878c89730e7c25c4eef9dde3bcc272900e9ddf13442668eeea597157c96552cf827e4b3a975c1d506a64ba60b0818ca5cf134489252e582ea03640e752e383ae23ac0c6881f90fa)) (q (ReplayFast.packedGroup 6 0x535e2fe8467076953562ff83baa9a71b3c08884a6a9a34a4409554c7880e531aa67c12b102620bc8fb54cd8dea245ca65c83323ed532618d8bdca98f17e41dd54c5839206ec0a854c386ee0de4a60c057043552fe34786b2a97b0d7c49654bb86da1d2c477545983720704a2c54b9a9722f5c1aa8bc6a9730d641af8c3c90ab0d5409b871505220c5c17c892d10aa21c2a5bc7cf272307649c854b5961e2fd41ad8bc6896312c42845155873e289c5178a39148228d424984170a9e455236dc6df0db552ce3a58778a9633c2c85982df1f1952be05381d3031d52b60f5813f0b661ea428354498c42512420753dd81ae4f72a55c13f02a152a60d680f8a8b7076c069945b0b59529e05e81e1033d1036310840ca94b05dc3b2853e90bf1f2442f40db8fba1cea06cc0d901b600aa99ac7dd2669528e03a80710055505e3eb9416a9434d341c3549f82c252763a5833c925f15fca4e41ef83de24baa4ec7d729371a0c3c754998f92152c2d554978a92105c8a6549583da4772a49c7d1291d52460ed9406a91f076c2d6548d8e2a04dc17d548b8aca063a432c85910c952262b6938aa90f17cc1d4538b86b64e2a151c14100560a8c18754858ab2154c67e5347a68e16a2732c185030e39928aec1490a11444674e91332222114c8ae5483823204540e75481a2b63b44223912ea8ff18a41fe547d8ac2158c2a48b7aa3134624895547b8ac2158c2ad8b74a8f30dd40b581cea8ef05ac1a654758d4e03a4246535b81c64d6aa26c137289951ce19f886390c621ca9a4c1dd269151c63a99386a88305ac95a53c18ada19743e381d7278251049bf53c983a61f1c05393c8a7e323bc9f8546f8f8e076c2ae93e4a47b074c406881d247951a60539468a8db074c3e6855f27c951ae069946983a64f04a33d1b301ed51960b593fca8c709341a64823904603daa2ed45d02e20abaa2ec1a328ba0ac2a30c1d72781517e3a48778a8bb1b7c29f53178aba4c5aa2dc47d115b22b44725459818e0662a2bc29124395156148833ca8a705242835317a54a4c5c94d5451827e141a42fc5a9262e1dda3d2c2f910be1e929bfc7c926fd513e1cf839d0a79513638a82f8a88b10aca2253b1a76222aa410c8211161512e0b881cea893019c07c5447a64e03e2a22c7a70f56510e2a081c123714e2e0b0874b2716063aa20c8e50f3e49aa40dc565103550fe09f9294a87b0a3c187543b82c61492a1cc1c10a8150de23f847d0c064f54213543590062222a19c7f110794e6e08f939a83cb07949dd54318ec609541a653db86ea4f6aa17d0fd1e2a1394864542da62e16a2a15c045076d50a633c86c4a84f1f842d7542587a21222a11d00b044e3e8a135d25104d5508609e8152a83f151496c541d8fae4c2aa0dc8c111c550667268dfd04523822a0bc57f0b6550562d591b32785504e11f8260a82305b4a06540f919a2382a06c1df033d502e1c2818f2813207443c535f8fae4d7aa03c0d301ed50161268260a8074eac1d453c98cba4f229a5c7d72695500620a848aa7ff059c0cc53fd849a3b4a9dec16127794fee347923310821aca9fcc16702d200aa9dec35b27794fde0b6819ea7eb149426187729047202c41153f3919a22a29f8c9050d654fbe314806d26414fb60b58ed2a7d70efc23f47f782ca1d4c3fb53e98f521ec43c753e7900624029f2d3bf25354f8e3e5835527214f8638f87c2a7bf105c9eec69508f94f6e3af834b0db71b6c3e153d98d2a09b29ebc87911ce16b29eac7f310494f4e01d80aea7a3194412b53cf8ec60d329e6c7590aea1e3a9e5c82923ed4f26068868f25614dde1b09376a78f4c9c07b53c591c622541fe429d86b60a729e1c0d101ed4f062b287c90b554efe47289091016237c92880d10d1e48d4498822f01f14e7e1b0939ea77b1d2c19f53bb8fc216ca822c59f20894ee63e593b7870a4ed63bc93b3920621ca44bc89711c94ec646084f8a75f07749725337a66e1aca98cc7cd26324a6a9d6c047076d4e363e7938ca75720cc44453a9a36616b29d3d25110094e963a984170a4d4e8e1288654a743035c23f539f83aa1594972539d8eca150a9cdc15d031902e633a85dc816702e4059802aa7331c5409b84f8853b1d2c0b0836d0aca1f240eb859311be2384430924b12060cfc19e818d031e1de43bb925d010218fc3668107014e198447c91c9109623b4124829d0e261a4c4775397827a0c3a9a2c68d26894e56069847f07de1ad29c9c0d127230e149a680f6a71f1a3c9c6d35326761aca9c5c779103f207c495538982ca1d4c19f538782ca149a9c2c1b9038e05429c1c6132703015c10f537fa63216aa91ed23d031d4df634e86c4a6f7184c10f53798bfa0ed244cc81f11314dde3e58384a6eb1f84985537382da15029b8c1ad26df1a3423e536d80da03e29b5c61d07bd4da60e08102a6cf07ac2d8536582c615649b1c7490a4d4d8611a8e4ea6bf15fc2d7535d8bda4c449078664a6b710bc04c53598856122a9abc3cd09111ade3dc85068d631adc3cc86b0a6ab075c2d5535383aa4d463e78384a69f1de43cf86b2a69b203443c534b8b064cd29a4c7d107094d1e926818ea5cb1f44972534581a611f29a1c9090d694d0634180bf08ed4cfe0c7924d0b554cf634683c108fd4cee43d890ea67307b42d95337a65216b299ac1e50b65) (q (ReplayFast.packedGroup 6 0x42401691031acf06040924d5f9abe3cfa6b0c397021e01fc3f34d5f9abe37a2699c58702da16422efc16d0a85028669980a10bbe357e11a8ee09a870b247804425810618f421245df9be237846f98ddd0d96177c988882f11ea47f46f245df85b63792050c02d001e350c05089251bf902862ef8d5f1ace08d436581090bbe17041cb8f7f03f20b2c6bf9291117647bc6b083ef009e32bc05087f09aff245436586f49acf170411a8237045e359c7c98d7d1ed1359e11782370bbe35fc6b385c104423d726bfc2dd23f6060448a929123dd359e7ae82fd1f11358625384e907be3eca6afc2351abe39cc6b08d669afb0bf41104d67922e47ec7364d619abe04246964d5f85be0b747364d439ca208d47e14425889a109269ac2fd056534ce79f8d3323223f4c76a8d351a6f0b648814d35821200b46954d1f83e6347a699c9251f7d34b640b812a9a574a4c9884d1faa2a244a68dc13f0a05346622983a68e0f1c1c3c54d178e4e45725ddc3d907c201642094b81810618f422691bd084921ae8fb836710d620b2427c25302e60d1a106c11105820a7c10691f6907700f41998107049620ec8e4884f10520a7c2dd91f696131f442d5420f8be601048fb420d909620a20fac1f5041a083c9624827888a34b240ac1d52815012e0258d82848b1e1c108c5fb0e11012e6a7804b1ab606ec0e182451a3e346c68b8199008217cc16091f7105220c4419929104220ba41768733045234aa109c4450c7a1992108c10707222c2414d82130666084468c42139ab60dd46be42119ab607d41ba837906e60a641a98b830426084441387e70c7201f412b429b820e0492122cd4f0096091469b803d1ace0b0412f8da10bda47dc41491c91096357c0838d5b066618fc5c0829a848b20546b480410be60ae48fb8829109647245dd824504b234ca122c3331a6a091c12285bd1a77002c14f4d358666097c6a1863f1a6a092c005829a9a6b081c6ad4bbb808217cc15c91f71052212c8e48d5b020e3584199829b053e16f45c0c207048d20561ba8b81102a34d41608bcb06662eea40ac5f300820dd41b982d917962f741a991f7102a20c25c0cd6905822e045dd84db1a7535964189291024935162fd94da9a7709646b24bbb8be60104699951f2a8a552469d8d430c72170c2e9844523ee20b447d92790cca53846a24b818582356c1ba837706f20ccc5c08207177535f61bc8207170135ee232950c90a30a7c42888269ae714ac6cc84ba9a63113c4914b0986ea0ddc1b98bbb177a0d4c5844c1f9642308c1a98c1e9a53034468ec1d927c534461ad8c428097012c6a74d09a8662472682c25f0f15012e1478d5b009617cc2f88d728097356caa38d091a0a012c6888d311afe089468e4d119a12551c682804b1a2e010416f94f91a52356c0fa8d908097012c69e4d07844a35ea025c04129f2356c6d98d111b4a35f411282271a0e012c8fb4d7d85b235f46bf8d8c9b6753e416f84e51ab607d4489882f11ea1bd43658db29b4b136c2678dd69b33004c01080c89afb0dd41bb82b905a60ac436b8d7c8097010c418888707520f8c03d804b1b31367e6ad82251ae936661c88d5b03ea0dd41bb882910621f9c948888700fa04ac09383ab057205ec22082af00260322682cd5b044a3412688c1051bb5341668495471ab6089c6888d1701fe3412688cd5b008253e40fa8d111a5234746bf8d3105be36466cc89129aff0dd41bb8d149a23356c1138d7f05be34426bfc0ff1a0d345636b82e70561341e6838d150e66344a688cd5b044e0104a7c91f701fe36646884d09851e356c68f8d371b2235fc1138d089b33134408492929ae754946d282e7044a35ca684c0ff1a11364615c82df2a4935fe12f8da11afe00f4a7c8d9906ea0ddc8fb8829106220bc41691c9252223d447d91fb1b4a1b5c15b8013004255340bd81850192367c22084651b22553c6afc2591abd553e31f866506b60862aa6c109024947ee26886cb23f5552e1458636aa930dd41bc9522aa8f08a46ad4d6184b23582aa2c37506f21924a91554386f20dcc14655418a3e109a907d20f0cc154fe05f828caa7b020c212484d86662132a9dc6c5051954e61bc953786e6493c14655358daa4acaa99c6d50bb954c62e982569bb704241ba837729f20adc36b8ddaa98b13a49594891912220926add4c51ab554be2e58684aa5b52fc4208930aa5714ac25a530389ca4c0aa94c7af0f7a1cdaa62d4c32989549e1ba837706f2086c00d82b70b9a0872a92c37506ee3694a728d66aa47022c12b5521810202aaa8fc37506f25476329809704ad546e00783b8aa33004c4455503a5fe48522f1c5e30596540aa8bc7ef111d540e3669502aa2b22ec418551380320322a65c3ab29962222a04d409031954464188801015d543e30183c2aa1b14ac918550b80b20f7aa84c0850c82109aa83c083015d54161a9836118bd540e26e86f4aa0317fc1de46f1905e23d437854ff88d6222aa7ec03d025553ee2fc83b4a9f30dd41bb94f782361b8415b54f58c8e1a12a79c40729e301141dc54ef8bf2011c44554ed91f6197aa75c46b0771213600180050496213414f54e98d9a041ca73c12b25fe1bd2a72c6d705612f561a98bd4a9c7020405754e18ed21c22a6fc63f1d4953763ff882ca9b71b543c38708a9b32c345858355163d) (ReplayFast.packedGroup 6 0x48a61659228a44b0de4912559b89b2566aabec60d2af937560ed8dd49b1317cc6c45555807655522f1c2cb0bc5084e2f58212a90b1534a4253df81ae4f7a9d2c16527494f0e0ec93c2a5cb076c97253318aa64cc290cc553243148ce1b89232aac717ccad2549f8ad2558a258c71f09614dde1ad949e925f1d6c49752ad83aa4dda8c9c391232524760fb891c90fb1f4443e47d98fb24ab28d6c59d2359569e05d95a2ab4b01041d346058c06181480a55a3ab46569450b8353132d56961aa836112e1568e4fe8a5306b625d2ad0c5f309c23622acfc0812b3b18fc124559b8bde0fcc1d455998a5610f2a29c72728a5565e306860f0f8535fe3098d7ea9e717e4a795595849a4642ac9c57703c9560e2d588ad08fd0f6e03083daaafb190c2fa85dcaa8f15ec25d405d80ba073aa8cd5191e060b04772551985b20b0c7c0525386fe494c4984e339c665464aa383ef22395466a8c8e349c6755f4a8c8e32aafb551c883557b87ce3ecaaaece131bbe393c93b8dfc9a87350c16382df2109350e6a18f42aa8f0fd41f49144aa3339341f38e3c9a0f356c1148d06a9971b6c15a544b8b42037c0e7544583f60e6c30e9244a72b236445b50dfa72a113c22290dea72b432c22490c2a6d737fc70e82c11c5d4b561a883531635481e1a88353162d47be34680d310f221dc40688af12124e5407c51c18d3e17726ecc573085651142d981b5037215043d991b89bab0344a33929a9b4f1f449034d9d81a61a3423f4d9b812a14cc21e4d898082532a6c0c7d30e6d35e60f391c1294635de2ce944a9ae3078c91f4d6f8d1a502a6b6c32d02a5355626284dd09b6366c6d34d498a1646aca0785a696db075c0c647bb83b65262195c4b70b8a54620e5cdbd257a36dc310958d03960fac5b684eb1a920e841df87ad0b36167c3dd8d411baa35542338cbb19de560c2088cf10f9a1cfc18a92071aa6323c6bb832b180d35565b68dc29a934dac6e14b6dab1a35546ae84bf09d615142cf81bd038a35240cd8b6c9a9312fc275859b0b3e35242a68cee9abb4af46db4d5583964af46de958d2a0255f46e18d551b6e147c6d74d559b6e35262cf859d09d612fc67641cb9a823674ac6957b1aba561c6a495470dae072c08281091aaa08cc6bc82fd1aaf0b9c15941cb9baa17946ae92d50572072c0de8d809a9356346ce8dd52af617946ab92d51a920b1c6b64d57820a47bc6b74d49ab1a355c6ce8dd52af6179401f83a910fe22cc6a48107257a55726abcdd51b3a1794ac6957b1b1235c408392d5058e355a6c4cd9d1baa5634abd85e52a8e37646ab81091b124b526c0cd8102a555761638d5509d655726b7c109020e35baaacc107058e4b52a64c32302a547be2cf859d0daa12f26cecd9d1b374af46cd4d9d9a8256346ce84eb1baa55ec2cf8cbb2b1a0efc31084089be347bc5b84bc1a9922f026f2c51f1bca37c28e9c0010751363ea8095588bc7041c36691d30bc5244e0f9891324ea24726c0c7b5038a015c17e8d7d04361734ac982b09aef0b7c16c8d8f05b236041698d770bfe0b1c15c8d6d0dae1c246ae82b9038a015c17e82b127fa086aac9c2710699362616c8d889b43006c6d04dd59b7a13742628db7257a3752ac8c78b0b155636ac68daaab1f35948fb558d8b42167c97c8d5cab170424262812aab13010c07f807aab0f072c0de8150ab0b0bf4159801b1af9560e3df87ad0d89369626384431b49560617e82b0a9d717f402394eaaaff011c8e1557d8b3a16842309256aaf70fac1f38d9ca36b076c8da557985660d3aabbc1110d9e2142abac187015d55ce2ac95718aca33d2ab7c2fd043555b64019520aad7026c1305435875650d4057554982f65522ab4c1dd0fa20e1c91392f0aacf50d41d344a18fce1284476556583b64dfa410c82108f94ea606981db275203e2ab1c59b0b3a154c2af8cdcaac34ca435942038bce080a9b5d5010b3606f40e2859d26d5557e0288609078d557636784a6a9ff011c2fe94feaab3011c47b9558aab71fb444e8424aab31ed43d6859b0b3a11a43c58586aaaf167c2d0805908060f6aaaac447075534b66968888aaa7166c2ce8b7519f2153467e55518dae0ad2aa6c03702120e5c267928d232555263b4858a887316742d08439086e00442e1888aaa8f167c2ce925eaa8b04acaa0d2ff0ded549636b8708a7b3035c9ec55158cf61b12a86c1d727c616aa946d28d024d53e628a8881918a2202a70c7cf0d1a0764a6dd343070d502e3e6929b27c74ca435a47ff8ffe1fb29dbc7cf07014d0e9a18876a7674ecc3bb52bd8daa4af29b5c1990b11497e1cf925ea6d316742d093398c8e10da949c05907b549c63e4877aa3df2dd48f4c54b16dd46463b28177069945763e58749276d440e031936a9fa71f6c39f429f820e1b34165812b24e20a7a7c9d48325653b560da93689ce71f7499c4df78c2635f26f8c083089655026f0cdf105920b2c6f04df19bc60b7c6fb4de58b7a12a26eec61107b9376e3ed87371baf1ee43624db38eb214ea6d2c51f19a936862e682209b230b640c091e923ed357e323843a9a6f197431543b383e6244a1d8c6530879028602380450bfe17f41d983b10bf202846af84d11a6e39426bfc271043d34de6af84d11f86357c268823523223f4c76a8d371afd3636041844d015535fe98888312522)))) (q (q (ReplayFast.packedGroup 6 0x89c7fe4e0d84563daa702c20f0be60104a014e01841e4eacab14d058e061ecc3d58d048e830bbc17e82ec80df00cc037874123ed37e63c595010f1d37d6b548e051c0237d41168df89c0b381411982251c1938167028e269fa317ac2f28fd0ad6f179c2f685f3226d5ad630b821ead673f042228fb49c0b08a470256b18d961bda6fdd6b11c6237ec1148e06ad635ac47d0822f1eb95ac6113823520114d0e3149342ad5f1834b56c5f50c6d5a4e1a99692ad57392411a8fbaad4b39247dd822720395a86b5096a4ad535aa411b822b20415aa6857822f1ff15a86b5396a11bf95a9e11582311ec55a967fc8f8d044e388ab51c69f24625882a0cd69f28315a861128e089fc71c0c6c04f759eea08bc11a8f589eeb3dd41138fe2ad3f5a7c11782351ec55a7e7df822720415a7671690eb07ea4312b4dc6cb2d3300fc27292a0ac8b1b84b22404d809e013480a46ff8f661eac3c587070dfe4702b4bc7cd27c54d0e3e7934326a55a562a68cd4829f079cb3b814ead27058440a56918ea6149ab47d483096d586e3dc8615028e586a7a3cf47099a3c92b46c1630a9a2db2b45c7cf070d5a263e786b2ad0f571c994d3290d614f5e9eb9222a66f1f3499b568583ba1f442d6922726915a0e3e786aead031eac3dc967f8e061ce2b3ec7030e7559ee3e786af2cf34cec9a85677836e071c081567587360e642055673ace60d541b08b30ace7318c1a98b7cace302fc238566f849a51da40fc74b02c2207ab36c74902c61564292481f903e1de2b35c8a511c121a6a308869277959a622390a6ab7b1854ade5667957e2bcab32c12305c94cfe0df81c7013246ba899c7c10f7e193412b961f011e073a889c1ab067944460ed933e9d3b3a74888913308aa1144889566386b230fab30c873120652ca99fc0a70ac64cfab2fc4171d655976579836315a559361af964c957f2afc560835b15bd596e32e94b28ff31fe49de565986ae0d645a34baf81a603445d756578086032255fc35506c22afab2ac2d91e85594e3218684aca3152c5a04f099e12416c1638f88ac9f07742d652878d064a1ab26c3591891592e33f85dcac93240c3b9487d8fa221f2b23c0f30b55584e3d996130cf21c1c96e5645823612ea8a4d12122920fa472856438f92560ab20d64106be0d8455e564195960d7456d563f836a16ca8eac64d23a958f688c916f088a452ab1dc01500460322a89c00f2a2558e61ab8c3ca85b1594a1655bb8f821efc08995baac3f024cb0f40ad815a0ff2b1bc041007a3c8ab1ac5d10bae1aa2b11c39b2c4558ce5a18c4706b632a2b18c54d18f558be1aa8b2a98b30d4c62c562d9d26437422390c8ac570d545945629888e3ca2b13c65d26fd589636b82b2ac470e74afc962181be1222b06d60d17ca31241ab8b44ac3f193412b51419c9244641f49140ac3b392488c83f522d9586e30a83d8ac3332ac5a2835b1891585e7988f41088a3c7ab0acb470a9a3292b09c6ff25a146c6af991b0966b0d441ae835f16695846a268291188d583e2b6855919b95836b068b1d06a62f4ab06c35d06a22ccaafcc5cf2bf1582e325843a92f7287c4bd835d1391021e0448087039d5826148944c8ff31fe4a5956078ac2152c5fd5605882e45425ddcbbb0811580e103948cac03183431b55ff803a0f72152c31f054957f62e685d30d5157ee33b846c828b0c3c1868145043d576e2b595daabf31754354557583f255d2afbc16106ae4a2aafac1fb03fe0c328e0c6a323813d267a484c11e51051e2828501028e0f72af9c39f07361402af8c1ff073e1b842ee55ef874211c2152c2a5272d57b616e8fcaa97b1d4c0b28524a763034c9d851b1a362141a970c1dd0fa21584970831d2979579e3e495e6abd703ac0e755e983ae2b0243ec1dd06ba21f2af3c5610b49579622a8ea2aba7141cae98500abc74acc2a155e1a2da44641f39140a7e74e949f993deabbf035c9d8c137276157763a481632bb71ddc40fc81f031950b6a1694b28ef7159c377877aa7630f0438a93b0abb342bc85283e7212d4dce2be93728fff1ffc057414982920c4aaebc13709ed4b8e97185aaa277350c7e18ee105963dfa0c9c193227557564819270a7634ec423f55d1aba23efaae9c14309755746abd8fa6ab9f06fc18955cd8a8214ec0b892b290fb158c43e55cb8fa221f6970887cab931f342d655c78f9a1692ae2c5750a81570e42c82faab8337f47d383f51f7d56fe02083aaa28f451c72755bd879a1aa2addc117039d56e60bb816f097553b60a48310a31b53b44165147a23e0fa48a340f3a36603ca767c29120c538861b0892c9be746347678453225937864668872832737846f982c71c4106460c881a503251c1e3d987ab0e0d56de16f95b589ca362240dc7c9103556ce02f8220ab6315e43c455af9f763e9c1f98dfcab5b05dc1a7515f80c6087a89dcde11c05225e8ff892281630f947d940ad912e16b2001c0b1000602b26eec40500b23772356c8e512121ab276bd13b22be111c76b55ab83c20662ad4c05907b956960969577801602baabac3972aed0836367820c9a5700e46954f93a57a3e4a41dc2c3107553a616b94e8a4a707649294d498a8e3522a96c0812ae947ee16e91fa9b2300e46c854c38d1e54b2a45c1d729154e3e3e7938ea72707649c9481b86b2206a915d4c32455) (ReplayFast.packedGroup 6 0x1f0abdfc1e10176067a9a3c1d7268d5ef630883d8af631f5cbd8579982ea5e62bb1c0432ec55eee1968708af7304fcbdbc1df02a15eaebd5877487871fa41e157b58bf61a12bd9d7810bba10cc2a057b18aea16babd6c177273a12e4bd657af82ee5eb63b2834aaf5724ac43d8384af531844a8557a78e364a52bd2c5fb0bee1b12bd1c5ff07695e862ff91c3002a1772951c6d525455e7e231971eaee70e742fd9772ae531eac3d49728af3b0cbc146579b879a50fc3dc8486af3305c40155797865a0552bcac7d3065a1ceabc9c7db0f865c1cbc057918d365802bc7c1e124c54ed69da8382ae3f5c7c2ee578d8cba4ee2bc5c3cf0d461232bc4c69b2dce1f0abc3c6830f15142624384890f72071c28457858eb2150aa1cc48709121ecca1c5783817a11ba9cec177273958fe32b8470ab8b1f5c2ba963f2b895e063ae87610bb95dfe34d91b8aefb1d643c6577b81be1232307c60f0e3e1772bbcc27110a15dde46d8570aeeb1914323853aaee7191c2ee57718072242abb7c5990b2a165c2c98d01079a33aa46ac42111aa4e52bb6c7db0d895dae3ed97698e361cda663c5950b2615ec2c08cc6aecf23e48ed4b8197021bbc98844238b32165421157658c7e091abb0c4e505be00129cac5950b265d82251c5950b2e1b2c251456f8b2a165c36584c90ade4e54251456f8b2a164c3b584c90add5d8e046802aa63f022c01549238b2a165c26686cb263e248abb0c76b0add4c7e98f84a2aebf165c2c984c50a2a1294baec8b311855d6e07f80c8911f231c44744218b32165431e8420aa1f16642cb950eaeb30114203807a8847020c2115757830615c2252c5950b2e04242525755884623568e688d4aea71f8494c5751809e0f12b77c5852ddd5d3e31e8426a8371a342af950c89f35724a0d84f8ae9b1db42f4865eab970774ae5574baa3a46e2ba4c6fb0e024702ba3c3770e3a1f0a05cc66b01710ec63e79718812f025c1d843dd80c60f72ba2c6310c5a17727bec7e10d3616cc0dc848c9dff3df416f82c91dfd0f7630e83dcae871c8c2834f7d9dbe0b2c7be57418db60ac2a66c5f129995cfe0b194ae8db31b7436c87c2ae7b1c7c3e186dd0a115cee6578ccf0782334a368c6d30da21f0ab9cc75b069d5cde31a86c4a6db07649b6532581ae4c92b46c3612d195cd634a820712614f5e0ee93d6ae671c6438b85dcac9719bcb255731877e51d2b97c7d3247f07a4197923e86531f7c194572d8d1a1acaa50c1d929414c860ec80d30f9e1a34990572b864e48b2b94c3cd252a071c24657278c6a3f4ab92cd8d23ca1092a50d4a101f10a4e14982f8ae4318bcb9057238eb21d543d88d810e02574c1e99244a91f1f34a4757218c6649123c4c7d30f115c7e011843cae3b1bec6c044ff89fe01841ef571b8e36141aaa0c361102912ce259854291bb17bc46e86cd2a815c6634780d127dd5c5e02397158bf2470a0a3c5c10b8a051cae984bb00360f72b89c647087d5c4630c87c2adff52e4b7f570fa53e066a239c47308de5c362fe91c2ae17076442a570983f609fab83c015003a01eab82c1d927555c0e1ac835f18855c060ec8384adff31cc1a88c50adfb031c2c081a0adf7528407b56f98daa12d2affc5d12bfd5bde36b82b6adeb01ec029805909194ec634693b0ade701b456d56f180b201eab77c6830f2110de327843686530ca46b8511390ea21c442c886122260be2b76c7b30f4e1b12b75c1e907195ba63818790adcf18c431692448397072c6e4412f83d604a63ee91dc800b04bc0028128adcb30345ee8ad729c2300ab71c611080a18dab70c64524d954363e6950ca2b30e6c8ac56d7967631041ad8c8c96ff0d545bf5633ace658ca13ec27d2d7d5b2e3e687c919555abe2af854716815a5e2728e04ad03332c637836116a1588e31486b0829f053cb6596232d0158d609f8152a3f717a48fd52c184a64b027e8c5f31fa157163ac95c4a7431a549d0559b806a566aa76c7dd29290a9639082a4a6e71d649b9515f8e4e53b2428c61d22bd12c60a184b089430e5c25048218b3220820fcc1f910a1534608494d0a2ab0e748aa53fb86e24feab11c7b30f564754381878aabf35a5cae451d58d725aba8acc6150bb942fe8578ff904523e327fdd0b11d16114c84b4f91a2563b3422391588f7f40841128fbe8e0f08b41198f668dff3fec85f82291f21053e145814f0f661eacb6b87070f16052c37f87ab00e201d40f387c10f7e1ee407f80fd050609840e795f92c6a1fec8ea46ff8d4e588c0a786ff01fe5b7e0fe8260adbb08ecb6dc83510e9315663f8c5506a62d82b6cc2291d895b46b68910707d64472b6bc7b92d965abc7f156d59f764074114916cada7052c0e756d187ca0fc48a256cf9d82452c22391188c1b183435456cda4a248cab65c079029d5b268c2900f09b613047a55005a1f240141148f9cad8f324c59e854d19215b1626a84d322415b0680196c11f355b0e02288f6ad8308a487556bf80ae5ad2b5ec4431d655aee2ab856319e95ae629b8178a19b3ffc7cb82292199571e01f80411dc134167d3900d045244720a7c32d1a0a053aab0c7cd2ac2571a30bc61704394cae3e6932b0d653dae7b5968a8d5b1f3435685aaa483408c9208e4ead53190441d54039daa56aa9d5cf6b26a13ff626f83aa9ed74cecb444e278462)) (q (ReplayFast.packedGroup 6 0x2954c368a4130e229249a581eb282e25dc51381d3082e03e4993936eb0e361b452081db01f2202c472929b30df151c51a586d873a0e7c9b9875912ee14ec2a285790aea289c5249867814e46d2c2fca51284e617c51754278d4e509ac2fc0670f7604bc52455fb93fe1d249ce8a408f77034c0ed80f91016239494d87bb28c21514520986312ed509e1cd839d01d2123a4c0d42730be2604c3495fb30cd61ae1cf9818b0d30e7c288850d30322a82c33c399073e45fc89584cf1e9957eec318399073a619c555854f0aa229d4afd8ab8b0cf618c1cc839d0ab615742a38a712bf62ac24c0d42730be264c4c0839930ce446a4c0c399073a156c2ae89812bf62662c33c39f1e7a133c8b1586382da513ac2fc98730bb06843fbd2fd02da2a340b58a090382056cc318a9530be28d43fb80bb12b11fde3e881dd0ea61fdc53d97f530b91fde1cd839d091e1a9c34d89ad152e1fdcc2e585f8512617ac32c69b090d4f66a4893a727b1617e97e81c101762564c2f9863152a076c04d816d151a0e641cd839d152e1f342448a7b292e1a34535846d0cae4ac2c31c0bb25fa026c0b58a09038225640f78a3530be4d2c0f28a9b152e0d54a5b585f87360e7406880d330bd1e4e0748792b0c30a84beb585f94f61e4c4d6585d818e29aa97ec1df03390c3616d8f80828b1c7418692fd0289616e36e84b4b0b318d4bb55421864e5082c2bc65d265551e60ef947897ab0d845934b35964e2cd45ea58558ad62d7ac29d3bd188d6146005812a9f0f04fc6b64ee98eb212ea76dcedb05b63c1a76dcf871dd20b1476d4f8785860b747c3584f8f8614d46c8584d8f0a1e043e1584b8e0a1cf2393c6190e4e542ac24c32325b5611e88c917109ca3ceac22c1d70a9a4b8ac21c35529655f862a485630ab62dba6d8c453088e36c2aeac6190e36542a77fceff2fc138862b28e2106c25754439553387360f4ca999816b083190c32287c2b07f035c34a9582abd7021caf5583d8bf660ee36a87089e073d4c77282c91e0560e634086710bb960de8b88f3b22963eec489904eac3343a486284511d1d31963e9873e96ff14ac2c547f98f9215943fc4b33ac322dfc599836118c92dfe1a98b7ea14f111485358358fba4c1ac19cfab1f8a133c77258318286605ab5bc6d509753f463dc87ab0e7d3ebeb5b8fd11f5e17847d6582f8df61c042ee582d8a8612e4beb542f83b6215278dd42f305a3c3c26c8f1ab05b136c26e90d0b05748a4840582986c6312ac13c1430a09428e84c84c321454c7e30c871b07c144e60fe80590736010c98f4f279e4e137489c5825810602aa773cee71f0b0b0c7c25823807e0e9ac10c44522dd534626294d09a770ccc69d824ab03f118ca7a581d8f0e5ed2c0dc7d30f161ec46c040a1876e02841da5819827e605e38d8504b02b093413f580582c66012c09c1d70a9a16aabc4cf9b046238b2ae4c56326554f169e295c8a8ff1f4cbc45281ab92238c44a947e8d5f4a043575811827a56ca986d30d000905263938148afc35f847d8580f8a56591283cc3590522515c432944ca0ef0e241464d3788a634dc8364e178c9e14c421e4d918db212ea21bc531086d34de69b8f0080df01bc41880a725220012695c2df1a5534de2208d910026222c2fc8d371efe08d48404d91a0ee385c7bf907b0bda3642834c5ff0e11385e83c8e17089a41a283cc45520fd41de83e8e17089a1154262907b20fe41a670d90789c2f110422684550ba61714445801120fa385c262907f20f2566483d4e178882171444580110ba6113422a8f7f0bda41fc83c959920f636460848d9120c534de220844d08aa385c8348e1907c61104a79804508063dfc8409077114217b4301913b210a4c44417882b11ea1fac69b86f8a0d33864022907d114213748424e1f8daa386e29584ba9c2f0ed4a1583b70b86387c70b80110142566470d4efd85920b6c16f8efc9e0f3c1c16382d920d13c1e78d82c11e0d5cae38e972ab01b157c6d3534da69a03d2c05c2a125e560261a99352906f199441b8218b00f05841ad818ea47f1f7c91f580583ae153493e940f0a49600e2e185d30e1153660ce950103312c9ea6c8b352cb22c9ac00c0c7033d34b601f8d2ca7c3174c25d459f8b3e4f82bffc6db056d5ff62e286848677058419d54e78d960424a7357fb84ee087a07ac0f5034e03eabfcc7cb02c6156440a57f781a652dabfac549082e5fcaa23c0d3288e3672bf9c5ab281e149aa39c35326a60584a3957f18f3a0cf2b2dc7c72cb55fbe2e085cd0e1135c63ef8d70a6534ca494d57eda48e4f7abf5c20701a21a3c49893a701f15fa6381873ca7c71f349f1948eafcb5f9476457e7944e288c015531ba6363ed2bf2d12108a645f2bf1c647087959a67459669212d5c4e237971308ed5f8677f9075058e3caabefc4531f81537601c91f729ba02a2beec5d70b921a12bedc5d50b8e1a12b84c1fd2e115f66a29885122bd5f5e38e830eafab1c7491657d3a7f20662be8c037030202ba8c0c35b187d3d267a48f51225e133c8c04f499e92136c2629126abbf1a54aef57cfac961e2abcac7032f295f365ac8cdb0aca335a254c10909a21b2c25457cb8bfa53d2be4c461008e0322be3d1c904915f162b281d710bd489ea4792272d155f0e2a891aaa877154ca1d48bf919a22fabe0c3790d4a) (q (ReplayFast.packedGroup 6 0x88c4bb93731482105c27b910a8447181c51382f3149216a41cd810f073a5884517840d134a035c34a8e3b0b26043452a83710bb200a400f83990b9e0e7c0eb85630b4e237c453847f27be0f045208a39273a11d468b82b7146a056c11189eb07461fd480682f520d9181e1798a490b520e6c087839d2c4228bc20689a501ae1a5471d8593021a29541b8839f09e2181c33b8a4112ee15340eb85a711be229c3fa847f02620f042818a388cef13c401283990b0a02f4b894607821a29542788a41021e056c0b189770b0a529a2d4ca1f021e15fe03c967489e315e46d944ab87360e74b1042f3821e043452a87d72929043e206828d021a2954014801f004a0e6400b839d021e5f9c33b847112a6043452a801f002e00a4012810f2fce0bcc2bf8a490b0a25dc0e98545146a10344d280d10136266451780f7100a202c92888e52e6a169c27889ea85e7043452a801f002e00a4012810f2fce19dc777410f85e6043a23ac39d073e5e12179c95308ea29240ed82f30a8a043452a87d5081a26942ec80290cf212ac52093df082e4fcc45488a713fe233446f875b0b56169c3c58795123625dc3819441146a0acc278c71d09e112ae0868a5503b615141ce839f273a46b43ac8977146a029ca4889ff021a2954403924b2bee271438192d088eb11040868a5513321eec51742f38882043452a8db3148226642558a2f0f7629220a2c1db01ed04360868ab114920bcc4bb85450a963912087c999145d04360868657156229243e4840d134a11d45588a490f9210344d2814512a603440ed85ab11ca202c087809b01ed043e55882f312ee1da42d4858703be043a2d4c10d0cae4dba0a2c10d0cae00a400f80250732005c1ce81450516294432e84712fcd11d623a809b028a11f44a9414585e602ec4bb410d946a2ac452482f312ee0434c318a410a9616a43e4859310be10344d28371028a23cc47788e710de24842d585a50ee606942618524828b2ac452482f312ee0434c318a410a96241c52887c910be1c2c27885a511be238446589030ee61b943778981138a287c0a298591471043608685a9120e29445588a490f92164c179897710be10344d28371073e15142bd8a41146a181c3b986e50dde271436488df119623bca0781458fb6103438a97c313d627fc19082a102891b262a2885f156229243e486070ee628d41cc839f25da1692303ca350a8a16a45588a490f92164c42f840d134a0dc4494892111ce23bc2d2870b09e3142caf98a38821b2ac45248a27120e29441798977021a618c52084ab873a2664a4b8a2e821b2ac43b4810d0a3a161a23ec0d10833076c19ad4670b5504361798977148228d41ce839f0bbe1ecc5588a49144e241c528885f081a269449c839b090e28bc19a810d03b60a2c4a9410f85e625dc0b68198821b035c34a85610f92164c1b8838f07320e7c2d5983f11be238445388ef120611f4303877308321b2437588251176043488b84471d7d043627884ab021a043c3fa4335881a26941798977073a0e7c2ef87b30736121c51780d7146a1edc9ce89ff004a175412b816d0b3a2ac45248a270ac21f242c9885f06e2007c04d81970176254caf581db026216ac9bf88df11c21fd4452833508b641342678efa920f2ac452482f312ee1da41cc839d0d5657ec2a295c5120e289cbed80bb246d241e5588a492bf6151420689a50d1e1f24179897710be15ec5208a350d664cacab0890d120e0694437890327e957ee3558ab114920bcc4bb876930c629042a595c507320e748ba97832fb5571620689a50d1e254ca56c1db26554266063846e9ddf0e641ce846c95634dd417989772dfa28d4513849514821da41cd839d073e2944bed865d2c0a28bc2848a390926459a42fc39d073e1d2cafd45a9881a26941cd839d0d0e1a542438a2e85e704bc524856503ae1f24206801f0732173c1ce839f146a2ac49ce89ff02c20d6c3a5880f138a61ac51c850b0b52217c46f88e110c2492c9bb8b6d051e134427292f3065a426411189eb05e63bba558ca35025e29241cf8a411562503ec0c8a38956315940eb87c90a164cc4a0785a893330e6c1ce9864881b0a0c206498f931e2ac44cc536f87320e74238447587320e7423a8e9d144d297640588e50b55280e1ce839f14064e7452e438d83c60e3299bc44522991036140840c95632ae42a68ab09b670e741cf8db290371a3499b429da8c2206c14e498f931e15642b28aaa931f264c2a5898ea2ab45542b58565152945564c3855d13253916c318a40881b0a142064e3b8a2228d2407c1230dde576a3ddca2712a6009400b839d269657144bb80c91482029cb2f44f7874628d224ac57730c504d609a849509ed1036a138a2f14a21a344a980d307320e6cc2f880f14aa1f1c8aa87bb149238ec72280f927de203450f890d081a1ad2722c1d32dfa25da71dca5114aa1f1c1cc839d2fb6289c32e8e3b1c8a5cb4223890d101a03d28aad85f22aa254a407d85f14a2254c4078a4130da45560369675143d203ec2f8a5112a6509c51783990736203c0368a1f283a2924207862130de35ba407c51d14a2509c51780d3073661c4524987326de22c440780f903a625dc2c196fd295a4552c39c029003e009400b84172fce15fc1cc839f1c6a391c72584c71469617e5288953284e28bc069806730be) (ReplayFast.packedGroup 6 0x4bc1ce839f088219dc255897b0a16161c55c939d247e14ec509497b8956254c097867712ee2a6c4b6c1df12d914ee1aa810c89570e744a9812f12ee4dcc2a28399073e148cc34850b14c22aac249923f021a13dc55a897b082e2a0c25589630a7611342228ea08a7707641ce93731556105c5419427136a034434787cf0bb200a41cc839f2562530c7b58447040a0c5429d91272faa1e1c17782b292f70e641ce839f221a136c79944f787320e6c27b452387320e6c54a8a8d0a1e296491f84f7021a1f440ee850f14b22a5c93e88df11ca229c465880b121225ec4c08a7b26e2148a4c0c10d03ba2a5c93e88e510160e641cd9427095626b44ac868f01a25124a05497b882e29eca1384ab135a2564a5f844d278525de4c9850b130d25b691f810d06aa4c24504477387360e741cf915709d644fa33bc6770ee6111c3fb4947a47e043245dc3991176251c7874953825e254a4a3c39f128d254ec358545073e248448387f71272251e45d893b89823c4a49cc39907362a542878a59247e0434205807925ca2562483c17b073a0e7c49c923f021a0d4c1b0835d14122a6c48389d2927305ec1ce839f0a1648fc086835306c20d745098ab9120e277a490c17b0a8a0e741cf8a89154248fc08688f306a60d841ae8a0d154e2754483d39d0eb61f4c38197870b1123ce91f810d0fa222ec4798a9d02c66112479c1d7073a0e7c9ce8a0d02c24b8a45dc399073e218e26284db218d217e88684eb22091fde1cc839b073e431c27590c08f770e6c1ce92e52c4225723b9c39b073e3a342758e908dd75024b8046c980f2102a33bc39b073a0e7c86984eb21b5148e29385230f3e13ac23d45a98e921f2c3bb453b87320e6c1cf906f09d641aa278c86326ed0bd60e287c2857b102452c4025862a4b6a00fc16b068d005e01283990736578401283e3057a007c2e385cf002e0bd224ec2cd041d0e3e00688a308510bd6aa5807a848b161453541ef873a0e7c5468db3289e618c29d8a9b036a1e9c2d99154804b07bc012838f048a45acc3182f50a92156c54642f5b0c60bd499a8ab90aaa2aaa17ad86326962aac2a787f6848b0e3c04d80250b520af40338545048a02ec4a3849d01e6277c9a582f513a503ce0ed80f30b4d1276069849d13a2509c4ce424583de3eec2d485d907320e7487382d90c0e3c8c79a8445048a3d4217ac5d90b8e1c2417a438f83de0e641ce96ce804b0e3c0f784411f7616a415e8025002e0bd44e98a590c0e13c403c80c88c0f0b6c16c8f52871f07bc2d485d907320e74303838f048a11d2303c441057a009400b975a89e30e641ce962c893f2f5459a4475a90211d4887844d1d450e3e7c8849f221e112c75141ef9f7616a41cc81ef2192558c4448883106623ec1c784f1073a43741cc90c90bb2171c384876904261a0c87d44f1a1fa0ecc78a438f87324324ab1888311f60e7c878838f21fa1334535438f8bb2171c384839f21e20e7486e839921921da410990fb0f0e43dc6d9919c83df3eec2d4838f03de13c416d82d90c0e558c44188fb0d920b6416d85d90b8e19da364c39d0ed23d4c79a878704263d42278c399073e273436484f10d06275c4e996371e9217b4c3591f713aa20c424988872ac6448a364c96d073a0e7c4f2835b06c226fc086939d24ca162a24ec0d101ae251c25589d083df0e3c7dd85a907320e741cf849d139a25b436489e506b60d844df810d273a07bc4c78e0122551b261cc839d0d0611b2303c3991e4512767dd82d9059a16a42ec80292a323c3420ec32705650e3e7dd8399073a10741c7910f2ac62224419820f05b23cd220ec399073e448cab188891066083c16c8f44871f3eec2d48607071e27342bd89d313ae124cc3589d4871f07cc2ec8029071e0e641cd839d073e0b3416d82d90d923c8ca8c8f0d1e5e17ccab182b5056621fc443939d1a2e0bf43f48a7114de3bd424e86092abe107441246c98bb2171c2c286778e123d4a303c399073a618c303851f213229c2303c3992256558c4448833041e0b647a645a98b520ae47dd8e05073e45842678f3a88eb111423a45a98732446227bc6350811127e22184511d6d11d62298eb6864b18f42228660857b0e641cd9141057a39241968324883f08d41178f64864b42ac1188fba857b59d41cc82bd1c723eac1928399046a11d48964325873227242ec8029056641c41638f22857b59d44e485d900520af419282b32a323e72192d675057a2724192831d243e0432192cf8f073e3f141ce8fb713923e741928351083e147c5014325864a043220fc9c906f60d7cab4897b14ca4d2c53042bdacea0af44e4841f093e41f4160823508ea43e224fd675057a107c11a8231044e11d485e82fd205511d62e385cf0c6e0a1497a972a883f176401482b320fa272416082c71e290af6b3a89c90bb200a415e82b326d50af66ff82bd1c4a17cc23a967513924dacb3a839b073e345c52d839d1c86394c71f893b0bb200a41c782fd056a382c19880511406127c24983a910fe1fa43f3841f2abd0af61cf8e532cea27242ec802907360af470e82b3056a345c1988a5b1406124c52c4475806a01046ff43c18f621e9c39d43a38fa659f217ac399073e403c89882f39ea6133c8c142238f621e2a087c54927e504362d4810f021a29541cc839b073a58845178607144e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1430f86570cea5e04ad1896312b21b9439b4963928226444ba897112d6265c4b7942f131125664ac8a73148a2adc0ea856d277125664ac895d94a6288ca34894e92b3075c7108a7910fa278a4a9c0170d7e5d14b1d96de928f251c1af835d16e9251e6078361162924e63e794da924317d43424907a3de5a2a479c5ef075122ee197838c91030884a0c485f8ab6369a3fbc7d127ad173e38a85ce8f77077c0cc40298d1e5fb4b4440178052005a3b9c7d32cfd19de46893a71261177e8d988d08bb30964a3b45d59dae3af488a844d1d5514ee74f853b1d7d173e24995d68aff076c9df453b899a3b2227bc1db26250e7e9d992ac873b0d6c9744399818e0682086d64911c100a6c35802926ce04341cc839f15710e66086802926ce2a541ce89931b662aac2a98398873f00a49b3810d152a0e744c984f7073e45544a987f7098243ca0f7c3192c05043627b850b073a261c27b850b0b4600a40f78953247e04341ae83530a761f4c4e98a090e061d6c3c6453b92f613da0f7c1ef0a9a13dc28585a3127107be27b850b0b4600a40f7893889ef2a2401484f726ce2a8227bc39d1316157c1ccc02907320e7c255439d80520e641cf9863266a0e7454e8a891542151c255d1971e4a1314892440d863a369a1cec029266a618c1cc839f073a142c8cb8aab09263c8426b9124873b00a4c2e439b8d1a4eaa06ec4bf1e4100a6c3580dd005223cc09785cf01bb04bcc35802901ba13dc2558ab501360e641cd839d0afe258c206899303a648fc204840b021a188403393211506509c24489b525ea032cb9580f113ee5b34402440d917610342cb839d073e065429d923f13ee043438a87cf03b20c6c1c3887510e22164477944d0e860a3c2ef834b15561d4c50944ab89ee61ac014850b152e61ac014850b01ba026c2a283990736102c0338079236a2562194c3612ff100a64a3812f15420ca44ea80dd0a8a176401485d50cee0acc4f884ab06a20d745069441131519de06e853b1242262a2eacaa113aa15142ec8029073a0e7c553835f095627c497982b5273a162c29dc197284112ae18b95ca865304bc06e8399073e0ca4544832d0a760e8c381871d09560c6c4f8453b865a2a8404d85450bb200a41ce839f154e14ec4c5819705d2508415b939d0b8f031c2c3453b86c21eecb3a8a7d00f251ac4ae44aba146136426090b8894f077c0cc83a5837e054a088cea909d60444367975d094d0ca6544986914b50af628d824591020e9206ec399073e0914194812f01ba110429d82bd09562a542e387872d91171e14792f313ee0e741cf97db0b22161c31a939d0bbe284c9538291065a277a291c7cb294112ae15e812f0b9d0af6194850b0a1e2964194850b01ba14ec220812f0a8a171c2ea839f057a1a1429184ab12ed148e06e83290cee04bc48342bd87320e6c15e8408895746b429142bd8652037435f853a81bb0e641cd839d0ee60374255832911e604bc2e784f701bb04bc1cc839b10be037415e84090b9f173c530495386c2251a206c36b06e210344da48f38a1e142c52c42bd8652143c285839907360af242fc12f06522ad42858a968d931f3c35a40dd825e217c06e89b50c421dcc194839907360e7423888f32c422a0c06b86c9121a254a364c39b073a58845418399115e4cf43648a6092a7195c45d895291e7195c31083990736258c06885cf14c2102c03388f292a75a0c4a348f38a8a1ac4486880d10de03e40d281d3132626042bd897b152a4cbc55545cfb0d22a5206ec12f10be22ec3108329284e103454187cf01ba258c06986b52642243403388af2cea4cf453040dd81ba171c2e781e7020601e431b48bb8d1a1a3c54194271369217e3108773065215141cc839d10be22ecb1f93289177142c4ac485f8652143c285857f14b11dce097832914ea142c535453b87320e6c1cf87730a76217c22688f31d411dce1cd839f11761dcc2238ecb09d63ac2479c4eb1d35217e1cc839b073a0e7c42f453b88a6111429d48bb87320e6c1cf912709d6442229dc39b073a0e7c75684eb1d690ca6c3583288957102435f847086530ca40978aa086532a24122828f0a8a0ca44c588f3247e04341b0835d154e2754381832d05d50ca654485c70bb2091414783290956263c384832d05d10ca65448245051e4bcc4f8851114b615141ce839f0a764e742ef8a0d0f620a444ea8329065a5e5c08692a72e4e01e43dd8621154625746b78a7c8a772a242888a5b0b4615141cc839b073a2a744b68aa71176161a24ac44721c50916c358953048a262c4b68aa70bb2171c5448495131e1c24194810d06aa14ec506498f87320e7cb644495a47e0434544896d154e15141cc839b073a125453785810af62a84c348a9d14b622ee3a48409081611c431a80790cae2a8c98c895c892b2a2445d896d154e15144c784950fba2a743a4841714fa52544cc895d15460764bc648bb87320e741cf88ba931f11040ef930112db15141cc839d073e4d2c2c2937315122a845378a9d247e043425587bb14fa105c45dd0db0982430a255d23f021a077c1cc839f2d920664381816b13aa0d44506424592a604bc2558545048a25ec4b688bb127109164c0850b048a261a4c0c9930b0a29d24bdcab90a162a6a4b6d23f021a0d544bd850b12da261a4bdc993142614ee0ef93088957) (ReplayFast.packedGroup 6 0x26dc4f58a1f13721b9491f89a30f9e0e7c4b48a13134228343a58775125621ec9db89f183fe0c54174439f93d626e4372923f13460e7c4d88a390b510e7e91f89a3136e27ac4dc86e50f9e258c4d0874b13e20e7a51cc92b144f21ec9564a1f8bb6172438445a98ab216a2496d23f13460d7c0ff81fb125a0c5418b92db133d284e0ff81fd003d27ae5138969136e287c509923f134607fc0fe92df145e27ac13086830f0e1e0c4d38a350b6626ca51ac563275d289e5138a2e92bb1a0c4ae4a2fa47e0a32513c1fd017609843c392d8943f48fc4d181ff03fa4b7c4d083510e06266a509d23f134607fc0fe81b52e72268450989b3144e0d4c50f4a27a47e268c4d581df12d2157c97281e71285287e0ef8968942748fc0f6828c941b07f432b865d04c2031c4d34a0985d6266a501d7f105f128060ff8f071f49258e0bb896293ff0d842b281d7073a5a345b689a11362056c4b149f783fe07f496f49f18ad626aa4f5c7cf013602fc14189a712d226841a98161102a15a44d549e593ce60244b749df8b92176cbdd49d78d4209fa4eac0172dce4a3a2efc5df2925274e353960a93a300fc2f794e8939b077434689389393005c3ed863525dd1c9e8818727245910ce01f8432938f0b7c1d9803d1ac927163dc87ab0e6d256e38c861e890700fc0848433a51a0ea21dcccbd189a330c65d907918550bce80791852d920bca061c01708660ee42e685db0b4207343ed869b0da21b6436d87170dc6171492280e701c6071c0e0811d0056120cbc0812f0372161c0618198890706e40e080c103350ee6219848312b60ee24dfcbf11b4e2f5a4dac04500f526663e593b307010ee6097869b0fb60cbc19681b903820ee4362825f03310ee600b869b01be039c0e685a10e5a49b431a862d0c620f7c243864f2e3e5d143ac9793002a0ee44da898ba28226644c583e51c7926d64e38a5f14ae286c9708a6292b7005c24184330d361f6ca8a862d12b610b4ba286bf12bb031cb6f448381be071c0dc97a709065c1ca5547618d7e48da241c017038e5c6c1eb98190fb616840e6869b0e361f0cbd380df037202e431894ab2f025bd400984ba88671a6c3ed80df039a071c0dc85a108661c6cc0c97a72e361b641eb8761090626d44ae80c52dea52aa4dac0270975120e0e384332e360f5c2d0869b0fb60734c0c86d92f4e1c6c097832f062a037c07181b9019626fc241895d14e625545118a5700da26b63e894a092bb005c3ed85a1039a1a6c3e180b92e8a191432882608173005c05c86c48ec3005c0e384332e360f5c2d0869b0fb60734c0c86d90e361f0c0e0895d0a5a1d84bd997452f4a5daa241c0170372038c06f8433137e1a6c0e397a70b421f6c0e698190db25c6c1eb89b509060c9c19681a30e361f0c09781c1246e27144d6895d0171271691b86bf285126b62c689ac937f032402194aa936b1f6c4df89b50d8926fea7994aa936b005c05c8675002a0ee24d6ce9d04b619ac1a38766934b0d7c5b14987802e1d7c3b197448867005c34d87db01be07340e381b90b4210cca14872d0c6a2694a3f4979929601b45004953928201b44bc44338d361f6c4a99515002e254c09784330d36037c0e681c70372168493686350c5a256c21689870ebe5d144d2d70702a1267616494cc933338d44c5c3ed07e6441a4c3c42d0ece176c36e86df0d7e005c074951d01ce038c0e381c104c2031408e802a897f135426984bf225125de2a9856b0abe340a4a9c12f08661a6c07380e3039a16844a9926d0c6a18b41ef84870c9e10f24a9c017025e10cc34d87db01c6070436286750cd6096c21e89770f625ccc1a6895292ef005c34d80e30fb61b1406f866b087a121c12d8675064e0cb40e681c7037207042d087c312ee1d7c1a381ff0566177400983cf2dea05424bbc7c30ece1b4439b4433802e25744c387610eba5d1434d87db2a2a005c219895d12ee261c3d887610eba5d14196876501d2038c12b87db0e6e16444c5499386b62f9a4c7c50f2009262e06f80e3038e06e40a8898b2cae09824c5c1c1307a14f24c4ce8f21d2060c7884987886625744bb869b0fb607340dc81c10b4215043e1871912b616d42c8498183ae07540e98aee92ef005c34d87db039a07042d087590a8649b43e186d90e324bec362495d8866070401385db12ba258c4a987592bc5258e0ff81fd0eca0d3a4a9c32f065a0c9c06f8953128225d44b8896b132e25bcb85898892bb005406f81c703725e9cb8d96f12955254e06f832f12b2174407480e701c6256c4a9495983aa074c4a74953ac760cbcad1832d0bb6175c193821b12b226040538e791cda254c1148e9692b71a6c3ed80e7090e0f7c33d973692b325244a7894512ce252c42a895a8867005c34d87db01d20c9c073821b065e0cb418a80df01c607340e380cb0b4210ac2198483025e5c6c4ac926d0f861b1438c87170e56195c33a867904be096c2ee91912b46258c4bb81d71bf625740338795130225ec4b3874b12952606013801513965f9c5368a0514f221544f6497b83ae158c053964692ef07fc4ed8a7312c2029c82f495d92ba1f44911887510e62164481896d1372278c4fd81ef154925b62b2877892b3005c0e384832e3604bc219842b0d361f6c074832701ce086c197832d062a037c06587b10e861d743ac876512a6)) (q (ReplayFast.packedGroup 6 0x29544b74a3983f63d740ff8fe914720b1c7764a5583aa1564bfc89ff277128e691f896303fe07f41a48743068e05ac51c897512d6263418d8a411332294637282ec948315444c24a39802e07ec7ae81fd1fae07fc1a381c106921ecc3a18963066248fc2ed85c90bae174451c900b1482401c5248a3d14a2288cb8f9001082e46e45154a5188c6119c8008fff043249d41074a4983aa4ee2520c963148128e64b18a39148315ac2ac8a8a947348fc4b181ff03fa0d1c32b82610136056c51c8a3d0f96550251cc1fb200e48fc4b181ff03fa0d1c0b5865704c228e404d815b031e25642c7c0bf0b1d28e604d97f903fa07fc1a381c106921ecc07d881924a2232c99292891456287e20a91b8942707fc0fd81fd06920d1c3d895ce8d5f1abca2f4a0d82c2203a504c9f712dd28060f193f693ff195cab549f783fe07ecc2449ef83f607f47eb82271edd27ae2e485d703fa1a14b1d826093cb0c541bf49df86364b6c4fa49cf863e26e60ff81fb25b526de18d89ba86db04fcb8d40fb81f60a141b649a79cfa5b64737499b8fb65cda4b2c70b0625255e3e594b322ba28444b18aa886db03ec141836c917f07ec920436d83fe0db48cc88bf12ad1efe4b281fb0f7e42fa4abc1ff247e0ba44e147bf83f61efa45fc36d12ca22fc4ab496583f6188485f822d04663d8a4abc36d03f607fc96d89f90636255a45fc1fb03fe5a8496d806701f6079445f831b12924c844f748bf86f603ec4cd81e503fe07f4847905d206e22fc19994e1140d0db6193831512ae03ec4cd836d03ca07ec14089652d3e26a44db89b9065a269a4dcc32d138526de15c89a713fa0a444f449a983fe07ec7f78f7f045242024d3c1ff0f9e26a44d5894b128a269c4a449ab81a652824d4c1ff140e27bc4e789a786a23b3a4b2c31501f6079431088bf065a25940ec94e12d1624e450389ef139e1e843cf83510522444a4b2c12f01f607945158a23148a35bc2ad8a3292af03ec140812f15660db453b80fb1336175c0f28023087626ac5268da70ac615244ca9373155922fe09780fb03ca25844ab89cd129d0db607d8281134e04bc07d81e5117e0db44b28a85156629344ca80d30fa2266c4d58a150d060d4cb6f809b27210db645f89a706d9250e2af8a3286db110409780fb03ca266c4d495a30d065b7c04d89b106da2914411c99106a628421b6d5a30b26076c4a18a2b12ea27f4069949102c20db4402880b1046229c47281311b3a4a6ca4783bf09de151451b93e90a0d250e0ff81fb136e0d4c4a18982936f07fc0fd8a07128752444058877244600944a149b1929e252c1a98940935307fc00e81fb002a3e6c80182270452089471690eb211e01ec203873322763c4419690c52b4226a245fc9a7025e03ec0f281fd018e284c13086570d0626ac45f8a451502284455b89610d1a0d54b8248bf917e255c4a7894b12ce1a340ee8355275522fe0ff81db136226dc18a919905d222fa4dbc9b7137228ac529868d2656157451949b99ed60d543468a86936f281c4fe89b38d1a3daa4d8c1fb1f36400c1149329135f15140d049ab825e03ec0f281fb12ca2a145598a4d142a2aec06983551f36400c1138225135926a60ff89a9275e44ec4e149a9825e07fc89d89da934f0a0c07d49a3ad064cec9db490783b21f3c48349a183b25a2a4cdc1ff03fa0d1c1a481c10f665c224b4c573087d250e18d89e492570ba40ff89df05d922fe4e189e306aa26f21cdc1d907351dee1aa97008707195c13041e581d21a9cb84418d917e46aa07dc0fb13664dd40c640fb81f625a40c6923f134607f43e881e5137227dc3ea86791342098404d96930a8a15343c787591361079691f89a30fa203ec4b481d503fe07f41b0856503ca26844b1834913621d0cbfc93b90136195cb6f41e5a47e268c07d896903aa0e0c04d969281f706343bd89b301f615140f2477b81f615140c6839f134e15842a489b913621f5433c87590f1d0e7e063867b2dbd03ee50989a1031a48fc4d1828b128607649ba89b30706026c91f89a303b21f442d588e5101607ec6d396a701f50e0e0c6923f13465b7c32b867913720d543a593b8831b06341c18969073e4d2c4d9439fa47e268c1cf892b0ef6369a496d1011f3e0b24832492b83fe28223bdc39f031a0e0c4b496ef134e26ac2ad854f136626c43eb8ef287070e7c0ff82ed13360e0c09189aa870706344fb89a1247e268c4cd835d03aa26dc3e789eb070621e440e92eb0a8a06341cf923f13461e4434189a7146a155c4d989b10fae5df20c6c39f136e48fc4d189b90ef625a40ea83611256266c496887910e221dc40e8861121206344d8896313424ddc4cf89ff135226ca4cfc2cb1401063691f89a303aa24b4439890310f221bc40e887510b227ac1b081fb02c615643a485a9031a149416584912e5660644cf944d135d26a691f89a306c207543e7816125d606242b685590136269c4d896df1bb2195cb9689a88ef70e7c0ff877b14130c5450489eba47e268c0fd83172e56267a3bdca0d10e6240c4db89b91256266c91f89a3142626841aa87cf13d6269c32e877b135527ae4cd96fd136627ac3a5923f13460d54952855d135528364dc923f1346284c4d08355276e26da4f5c6ef135524ae1cf81ff05d90e7e91f89a313d626e41cf836106aa25a450989a0873f) (q (ReplayFast.packedGroup 6 0x52cc494886f270e28f40b68381200e3e7cbdf8229051a1afc87f43818cae48fc529857b2fba0a2cab2894e84cf03ec04d80bb08fa253a0c8c1310156064450b8997156e4ebc9a488710a8a099c04d81a086732abc2a38a9884cf1f442c980fb06e207fc0fd81fd04de469473c8e811d0a081c133833913f62594477426f8fa203ec05d939312cd064609880ab0f96082c4398903032209bc04d8381018e02ec10485610aba299a104c0fb041228422dfc1fb284509be09887cb041621cc481819104de0e064c8855d130909be3e5820b10e6240c4d78190841707fc0fd838126920c544ef41918f9604c405580fb03fa06443bc865704c2026c9d78a11132202ec104cd2912c106463a593af14210576a53828c826302ac91f80fb03e205ecad181310d22260c0d6816102be05744fe893714224ab42b2887510f221c44398853103a494448181910f3e1d1c3a2826f04da081c10582090496279c41e88391372273c3f885bf062a26f410086ed02420b920c8c7cb03fe07f452487770cae1b94130809b131a06424c1d23f015605ecad181310d22260c43c8929255a29144cf924b11c251824cfc1fd13fa29143a587c9291627fc4b6498391ce48fc055817b2b4604c4348898328c229124c1c81d03fe07f495688731206260c508856529162db404d82610cae49c4372898d85da26f477e899f1ef5260e10985650ad62a42348c131247e02ac9ba869101f6098c739828c8d234dd491f817b2b461a443a5854502f648fc07d85c903f607f4410857312c6195cc0f8a4920023e6481d8a4d147a099c11489698f8e1aba4b1c0fb04c607f4a9f8260904353b44f546918a8a48fc0bd95a301f607ec4fe8a1503aa1a3c9a9887910de4a245078573140a5f7432e900b1f4608a4b3d45b98d7e09822dac56b1465163e3f082130a8a16ba294c1fb03fa098435f8dfa84274ab443989030f9605840fe984313fe2052098d23f015605ecad18a17026248fc5298213275e2ada109c131042608641458161247e294c2e485d703fa2aec3e79353102a21e404d886f04c21a146ec9691155d086607d923f04c64dd414642138046175c1068ab721b243a44b4843a841b48fc9d78a528263058491f8a5303aa151410689fb26ce2adc2a68563155e29e41098131150d084e21590d8826303ec06b869506e207fc0fd93dd104222c4098887b13ca0c2a106d23f14a6075407d81fb040e0c6c800837f10e249449928a87041a2abc2158a790ad22a62106c553153102ae91f81ff03fa258c1a4834714261d0c3d3815b036a05ac1068a5313f62abc4cb831b03aa02ac109858f0a4d084e469887b24465a2c55b85b5157502ae07d820d142627ec103923f14a60c6c0ff81fd068e05ac4cb8963155e06d40ad83490f4e0cc40fd84150156098404d852906ba278c2c78a6504323d9c53d91c911f2084c7af950105d9086653281ff066208645288a60843317b407d826303f6086432091c9105223e432f91f70d5600cc14680ff1c11163e2a2854d0b662ada294c1d503f607f41bf8fd71eba402c43c82190bda20748e49767031d02ae198820d142627ec0ff81fd068e05ac4cb841501f6081c91f81fb04be14a47eb8f5d1cf2086495480aa8a53083450989fb03fe07f41a3816b132e097c20a80fb040e48fc52981fb06ba14a47ac8e75030e02ac7f0880114ea20c41078fd88a53083491f81ff03fa0d1c0b589970662284c4fd825f082a03ec10381fb04321904042883d100214a40558a6d1ced02ae2e485d7007202ac3428a790516029c4b3452983f639ac0c08ed8841b07fc0fe834702d606d40ad83490f4e284c91f80fb147229541038a5912ea0c6c106852904be07fc0fe83490f660d1c0b5923f12ea1f2c20a8963038229042dc80fb0b1e0e1c4389251264a46e44c1458f83b2163c4a045b983fe07ec0fe8ff11fc23d9c532863f010a20ec77b452986be03ec4b1898d040e097c2dc8a5b0a5116e64b183310bb607fc01381fb03fa406c7b08fdb1fda17b431f86cf09764062106d23f03fe07f41a3816b1472284c52a8a5912ea03ec4b1898d040e06d40ad83490f4e1d0c1988261041a105453585298b6626442a588e91bc24d8a106c1ff03f607f41068a6f1cd508364ba835f01f626340ff81fb03fa29c453d803914fa3f6c7f680811d4a16e4348820d29ba14a4498884911a529f601c81fb03fa08640418a411fc229d47ec820f088e5442520ca41131929ee0fd81fd1eb208647b04a71931a07ec41e91c9100220a45388a7514f629047b34a7b8b92175c0fd8039040602ac342897d0d7e15548164a71a39220a441e88010b92175c0fd8a710072083c10180ab20221afc3424a7183f607f47ac8f6114e23d7a53ac01511ed29c6223803b29c5296652c8a3894df39dc73a8e7b0c820214536c83b1cb902ae07d826303f607f4220867b051a03b4a9080ab01063f6a535c0170bb617242eb85d12f3d29964b181ff03f607f47b48ff31fca40bc52d901b0c82021441d8ef894b30d841b18a5894c3258c19885db03fe009c0fd81fd1eb23f547f08fe70bda54047ec8041041a12ec7ef4a5b802e176c2e485d70ba21194b8f4a59a47e270c0ff892a8d9f1b3c426820c94ab27a41b0896e947348fc07d8a55040e28e252ac1ff03fa0d1c0b583490e86284c4b189e913e6) (ReplayFast.packedGroup 6 0x221c0fe8f6f03f63f5c00e801513de08a4708903f00f65d641f19563207104c634795c8804b07fc0fe808525be28440ff81fd010a4b7c4b8813113fa03ec131828d03fe07f404292df01f6252c068897103ae1f5433c826101364f64503869b032209a410389e7004a21e440680f113de089c115835d1eda0c7c4de402583fe07ec0129222832303ec4a580d1108e2034078973712f104c60ff81fd010a4b7c4fe80fb051628540988a0502bb1a0c4b141318d1e075c2b1927d2a1a369c46f822d04d502ae10380fa810b02140c88131015648fc0ae817b2b46082414580fb12c6195c10589fd149a1a3c3e3820d0ab24a0ca2f420d81da110451e820d148a15940eb87f9103e4e2ca8480372ada228a106c1ed0ae616c2105c9630cae110410594ed255a21cc481887110c207543e5839501f607c45088ab312ae1d2c9bb93bd0d1e59ec2ac87750d9a1904a8486250c464f52105d2ad10e6240c3e5896d0aca1d2c3484209a47e02ac0ae817b2b4602140c880fb03f6294c0ea828b12c62aec32b868f2cf618843148dfb00f2298a0aec085032248fc0ae8a53132e0a2c4b1838106722aec32b8aaf156e2a640ee80fb0d1e151c995415d83220214055923f03fe0574ad1838106720a2c4b18657041227f41ac892b138508261aa8a0f1422152c348415d8322021405f8131082a02ac91f828b12c6195c1048381067205744fe8a0f14221d240ee88d3277105761c0828b12c6195c0ae8621041a151410987cb2cc2082a109c0fb149a28f43478968841b5efc23794c71da905763a583810516258c32b8015041a057410993b90a8a11ca0aec0fb149a291451e8a1b0d1e1f1c0ae86290d5d084e07d87cb03ba082c5598a5f10ee1a3c31489092d0508360fd80791bf5082691f828b12c6195c07d8975132a53b4347899103ba4eaa042c191015648fc07d826303f607f4146839f0cf6568c130809b010a25d44cb89410f9603440ec838510f22034078806712a618d46fd4085815603ec131923f051a06441cf81fd0cf6098404d95a30d5611040988959010a259c0688209041a03c44f785bf2a1246ec331420da47e294c0ff880b10ee0dfc18a831d05d2278a104c0ab010a03ec131923f051a06441cf95a326ea2adc2a6820c810b48fc05580fb04c60a340c8839f2b4602144a7820901f6253c06889fd12b2098c0fe828d0cf6098404d80f1100e492c2da9806841307ec033806d1bf618d450d4085a47e256405580fb04c60a340c8839f03fa19ec130809b2b46110409892ad2ff221e440682091296034407889ef0c820214a8491bf04950826956887110c221e4406881d2ff248fc4ac839501f607c410981610b1e4ddc9de856503120214a848961020e227406880f100d601a43f64191815609bc91f80fb04c61bb414685290412294c51e894f0aaa0644ad189752c764dd42c680a71d29064607d8263051a07f43f08a450f920642104c0ab0dda03ec131923f051a14a413781310ef2568c41c87e104122adc12f86bf0fa209923f0c7e1260d20e60ff835f06aa26f4507855505d20c546d3937514211de605586ed01f6098c91f828d0a5220840984529a47e03ec53c8a05144620e44aa87cb0ef64e4c43c809b101a14a403388d08ddb04c4055923f0dda288c14587788ddb04c4055828b247e17242eb81fd0d0a0984ad386ec84df04c4055923f0b92175c0fe826f14a6288c467828b149a1a1432e826101fe22fa467d23f1446294c07d826303fa0a3441095a32b2629143e4815d032306441338260904307ec8018f9b0452089c8758e2d0d7e53cc8768445218909be09880ab04de1de691f80fb04c60a340fe85c90bae1a1413080bb2b462084376923f2b4629e45028a7312fa159410946ed83f643b48018f9b089a089c74780ff1c5909be09880ab051609bc376825f0d7e09949ba87d1156d1bb614581fd0dd909be055828b03fa09bc376c2612c76564c104426f8f9602ac098828b04be1afc132c0fb03f607f4b4f87bf13520c5413780830dda3dc47b18f9b04ca0ccca50894a8ddb26a40fd81fd0dda08a47ee90032d523bc2376d0eb20a65aa479f426f83f6269a104c1fd0516098404d963b04122adc13788cf0dd9082604d80fb0f96082437688cf0ac24e4c4aa46ed8ef24eba098c219026111f60fd81fd04c21afca0c43398b92175c0fe80bb05160ce210cd4ed04310ce613096fd0d0904c6055813108fa0ce455b835514210ce623e923f2b4603ec13186ed0a8a233c14697bf02da234c1aa833891a7285c2a58a0e919f151491f95a3073e20e42a48561155e05b497e483994f20d5450246ed88fa07f4376828b0ef2098435f8da7062a1efa3bcc7d103ba03ec04d877906aa50544a5477981f650544b346ed88fa48fc07d8263051a48fcad185c90bae07f405d82610cae1a141c0869106aa0d4455789e306aa1d4c9c388d310f623a44e789fa8d23077407d8a150d1e4caa23ed23f2b4603ec2e485d703fa294c4fe8a450e961f240ae826704c2195c0c8828b0d0a29343478381147a4e1c93588ce870305b42bd97be832303ec13181fb129e0a3406881db0d7e16acb4f9312826304c4055923f0322294c4ba89fd148a0e040aec0fb04c615142a58561147a288c0b6839f02b90e0691f8a530f921d2c07d826303f607f413382610cae)))) (q (q (ReplayFast.packedGroup 6 0x74014941f275d02ae8398d371d0d00a60148191003a02ac05d808503fa09843418657051603b40ff92df01f628141218a7706a21a3c7b589f1139500a600e8085269602ac0d39373032202ec0fe82610cae0a2c14381e103fe4b7c2e480290432498cb1082092dc61a1c0a787bf062a043c50a8a4d06a22782087cf6b148a043c51e421981f62a145408a7f0d1e043e2a4932a805307fc0fe808525be03ec34a80d7021e086452280291551086600e80fb03fe07ec3e6932b27f615142a491a5147a27cc7b583150615043e07d8a151566043c556420981be46e20d3c017010a07f400e80bb04c21a0c2ed85c90bae17448d0971f0afa5efa0c8c0fb01560a1c1458191149a069c00e80bb03fa098432b81fb04121f349fd972b13d108260558287043229120c8c0fb03ba064434782088323007405580bb051602140c88ab284130df40d3801d015602ec04281fd04c2195c0ff92df01f64fec9a581a701f65a24482925104da0df40ee81a906e207fc0fd8a1113ea0cdc09e83130e164fc20c8c583034104c610c8a45146e352451940ab832202ac04280230faa007407d81fd0262082c4f482070cf20e7c130923b144628f41048265813603ec06881db0a9203dc13388050f3249444984209a6962912098c13103fe07ec1a88209062a4b6c18a81ff05d226da104c19101f60344104922310f220349e189ad0136019c23e80228413064407d8085004607f41048265040e19e4130809b278609a60ec88051016494443b89310f320e1a132c01d010a4d2c4fa420982620d44104420d843229ca104c219139e276a0c8c0ab026203ec4a78351128a064410389cf129106460ff81fb03220ccc7f7419183f607f47ee413180460a240ff81fd010a4b7c4a5802301ab27f4042801d03fe07f496f80d5101621dc0989223009d04c60ff81fb062a0c6c96d89e681ab07f404280fb0cf2098404d93c281570a24011404fa6962842011d23f00450076042941d003900963eb93cc804703ec131828c803b48fc00e804f12ea07fc0fe808525be291406a8023149a03ec0128261013602ac05f89b112863752055c1fd010a0354012826101f61a3c4ba81fb041a58eca8680ff0c425062012c0fb0d1e195c341820d26550076011804f003a07fc0fe808525be03ec1b888230b2603543e8802504c2195c34180ab12e2265419b83510d1e25ac9f8870b2f2902ae07d8353142a04c4502402583fe07f404292df009e208c011802501f6026c055835306ba28544de81911362097c6ea85452dd106460ff81fd010a4b7c05f8a050ac6057618d8da6815707fc0fe808525be013c012801d12e20ccc07d81ff03f6081c7f74023804a013c00e81ff03fa021496f80fb051219e414582611362026cb1d8023104602ac4b88333040e0c6c474887510e2216492882f70f4224c2055c1d9088203ec0688353040e0c6c474887510f221c442c880d10de4944a4680f1292224c45058979140e24cc3cf979b04120992011c28b03fa021433c82612c76110414486ab004a013c00e81ff25be1da407d802303f629144ba89fd06660d5c1038ff31eb6198c47c8901239a20cc1078feb2f9211a47f68ff10a9a5422012c04f03fe07f404292df01560574012828913d225d44fe835713860c7c4dc89e882bb02ac91f8a44804b02ac012923f14990096055815d009e00740ff81fd010a4b7c07d868f004a27f41998191041a543431089a8804b013c0ff81fd010a4b7c4fb89e70fb200920aeca0912e902ae0fe8085009e07fc96f80ab12e225bc1a889cf12d502ae0fe8085009e07fc96f835306ba279c4e789bc809f07fc0fe808525be082c02780ab13ce25bc13489e90fa205743ea867904c2026cb4985450a9a1e3c3ac89f282bb27a40428a3502ba27b2134c1ff03fa021496f89e712de058406a80fb050e0a244a489f90f9a4efc2d59813222215144f989ed0eb24a1a132c42b141d090e511828712a902ae0fd80ab200503560ee81db03ae25d41438940809f082c4fa801d01f607fc0fe808525be2844120899104ca09a4121893f0ed207c40fd825f040e3fa47ae900b05320a5c14885ed13b6013c70380ff2c7625843ec8441148a482c18d869324a5013e2f680fb040e07c411a803323ee20a441687e711da23ec06a804f0d261c4c32f92331092182a134c0fb03f6081c73c4265810a03ec0fe809b04c2195c341867914e62acc053868f12c20a1c9c68a448457222c7ff421391f61fb2106c9750ac6288a105c1fb2e5508262a6891a803b48fc00e402592de0d5c4dd401d81f6098c0fd81fd003a25d452281d7004a0a340c88a4d14461a3c2b1950d2656188432b8f7504c203fc7094025810a03ec0fe80150faa0a2c33c894f04c2026c9ec8a2b0d365cdcb7a8a1b00da384a00ec02503fe07f404292df003a0d4c4c881dd0fa2082414586791362098404d80fb01a207ec0fe80f71ee23f74405822510ee0e1a104c025003a0d4c1a8896b01f6098c0fd81fd051a2654104865704c203fc7ee8e13044e3dc2104c0fb0d1e26440ee8f6b0636273c4b7401d83fa3dbc0ff903103f63f5c07d8263003a0a340c889ef044a08a47089035207e03fca7987331d0240e48218039207a0b2436684d9299906460ae8084803b07f404287690d560a2c33c8261208258ec220866311fe) (ReplayFast.packedGroup 6 0x54a2cec6410e7510e6a3e896e83971f74bb441bd9b7a06f40e58dc92b1a08a46a941cbab0e16846ee8daa837b06f41f281bd1346072c7028d52839706f41d0859d098235720ded5870872370c6cb804511ee365c0e584391b86363c0de499b8b9a171431b47b5985a081c5d341cb9b2e4af46db8dbd2b0e555c6d595870872370ca639501008a17fc8e18d271a8200dc0e583e31346260c44988172b151eb613882608b3b35546a38d5509b234e22cdc5ef13350716341858a837b06f40e281990872370c3da87ad0b361674ac849a9830255324d1cd531b0e0b646a0499f80ae37da4cac4c507d626524cec88f1d51266e1659302932f47344598de4932b13ac4c1951729a5263630986368d9f0ccc3674985807e4c324c1c4eb242525d601c94cc92e31bdc2de927891bb0b2c46e467d8cfa2d524b2cd2d23e510e621c89650a8a1ed43d6949a92cb25944ba89712aa525d62cd859d12ee25d42a3855116f925d62ce859b12ee2dec2ae8b7892e325942cd859d12e247a45b849718b361674ab94965887215140de81c5300110e62a287b50f5a16742d084390f1e1e3499c8965257a25d44b84979ac622ce24bac1bd038a53fc0cd496d98f6152c64044398872166c2ce896d19ba33842a88cd692e336bc6db8da51b2d25b64b6855d0a8e337a4b7c96b16c6152c5ae496d99b6152c66a496b8a9a159466f496992a630024b2c4390b3a25944b3c9670abe5a524b3cb5d0a8e2d6221cc4391b5e110c6cb8967087236bc22594ff1a4d10e69b48438929f253c60d49678872373c2248dae887316742d092570872259c6d184551a41259e22784511a5d25962cd859d12ca2dc45af854f16f125962cd859d293e013c66b496383de4e84457885c92c30c9c38e972b0e7e184c9c0815486270c44189831f0569257e3dc87ab0d461a7c4ab873a8533341c14c495d9ab6362c1148d4c8cfb58ac59b466d8cda19f4320495981260534b6949578e0a1bf42594955a3220ada004c0090286140a4a9d60717fa155460a494f9636156460a494b82b61d0c1a749498ac24eba4a2c7592b61250e38d873a92833d348cb8f24927f1f3435a493d81a204aa49bc52902a124ae2fb870880bb018402e491b8c6618bc25949018f9a4d52469c0a7247911ce0d681af08e5233e033809b117f077c94b8198912315f40ce484781ce00aa420c74b141920e6adc92b49047214424583dc8e3f058c0eb97f28257076c98a40098a02514c38f82b280030004004812a90430a14a8e481f91220f1a403c7590f151fe65c18bd717b62ef4aef8bde8fdb1ee43d587388fcf142cb4247e18ac2615a2e7c6152e2106360c685ce802f005cc1747d9802e60e23dfc0172c951dee00b97a08ef3005cbb14775802e5f3a389c0172f01183e00b860e8e17005cbcc46ed802e5f4a364c01727f11abe00b97208d27005cb914691802e5b9a320c0172e65182e00b97488bbb005cba245db802e4cfa2ebc0172c2516fe00b91c08b6b005c6bc45b1802e55f22d4c0172945036600b80d88547005c151458f802e3ae2059c0170165163600b92dc8b07005c9374159802e056229fc0172489050600b81408a53005c8d7402b802e00aa259c0170bb9127eb94930a88fb0d64a2b447390ea21c442c886114050ec601e94ce873f00f41c0c6cd13390df626d8e0486e31f54a144339908248d219bc69b13350bde114917885eb14fcb8942999ab635641168d4a852f18d438d8fd285271aec360826f83860bd2085c1d7021509ae0ec838684cf1f2c3bd426586c216a2121c68f0d9109061bd849e84570774913421983b20ec2099c1330525084e069936c841b0c84c30420b8fa2593a0f8c08d2f91069e22f97ca82e305c425941918e2e5c720a7c7d12d95052600b826301f64bda098c1d725c5043e0ed964682171f24a1640f78ab2577206ad6a32ef5021636a8f92809f15a4b5d402986a25962011cfdd044e384a00ec10f0a8a013c04280230faa007433c923b02164d2c554875302ca0a2c4b08289148a076407d80d101aa08340fe8261013600a407b880511962084293410f802e042c0118085003a035410685db0ba217242eb87d50cf248ecb8f80291042043a085c08500461f5400e8679247607f4130809b05120a2c014814f0216152409893af129d04c62a481fd0046021433c82610512013c014801d01f607fc0fd81db275e04c40a48265040e27a2085c04f0052035404280230faa007433c923b05160a240fe82610136053c3a981650b261aac3b480fb06e207c44aa8a23127a03440ed934910f221c440681b310c203c490e833f00d601a42df810b0482084c331414f81f628f44af87d12725043e01490e10b92005444590de804700a40fd900300523e6c00e8023017607f41308657029e043c01482250452082c07d89e913f21a3c4d1414f809e03ec0a78241004603b4014801d02f607fc2e481fb002a02ec06a82071fd23d7473c829129ba17cc115414f805203ec0fd81fd040e3f5a087c2870045035600e895d0109013e0ff81fd010a4b7c027894b021e0a2406a410f83fa07fc04292df029e026c07d804f129603440148a15296e043a0a7c1ff03fa021496f804f129600a407d82610cae19e450a868f2e0a043e91f89fc809f07fc0fe808525be007402781ff03fa021496f828713fa)) (q (ReplayFast.packedGroup 6 0x14121a7c253069d2a1e00e8a8706993a7608b81ce854f0a9c1a44e9ba12e3a5e1f290a49d2b00840b995789d2304fca2887bd13c12cc65988e9117c60d5c6234e91a5aa0d745e84b3196864b545984e8d8ad215b467e4e8783aa1f2c9da4e8599fa31741aa8c92950f0954543834a9327264c5e24e81805260a273dc35318a139e600e86910e664b42610cb91040e30826a9c6911aa539de0498256989b44d462692e713f539ce2d1947b1ce539d65878bd706c22fd21dcc3b917d927b64dd89ec9ce75f342ae855f16c539b62b08563168d04363e4810d0b5539ae2b0855b192d39a638d8c648b3f167c3e1410b86b6042a730d5bb055d39768018f9b044e38b272dc69d0c2d36063208d809c8b1904697877d0f8530b661682b69413282410f41038f661e3a05ec1e1017a040a1eac3d51f123d741168fa087ab0f541198225201138c64dd84ba9c5738c41f58e2a9c8705bc2d44e3fa1ce43541f290c49c7702542d44e39ae1a2dea712d18d23ed3876a5284b91a553846102821d136f356c4db4db79b2636dc0254e0b9b66364a704c7010b19381e6ed87011391297e6e88d3d09ba297a6fcc7db0d7a1cb44c349998e96266255cc06102a10f567fa822921210f4e1e983d5157114f6385853c9bef5abcb634de585da375e25c82f29b7b1cac6de4dcf868a045c15b4dc9869a05bc53083489b8b1c2c50b4dc3856e0ba26dfc565169936f64f8895680bb3b54927926300b90a861508d0699bb259c66e8cd70aa62d7a4b3d7e112cd36de2288dbe985330a45d14db387e237124f0c9e12e8612ca6d7c03f1cb51c8e391861e9b573fdc7c58229213d369611682331ebd368e98d8e6e9b2f17f4a784d918b165c4a6c7c375039d362e00e80170f15361e3ea86c50f6637e25bdc7af0f821b121f0c54716f50186030813f07c135e63d48dd6887f0254385843e9853081c6144d698a52054a058c0b11f4d35963668fc29abb393c1188fc09ab3087410d85c12a3535566598cb71692159465993af18cd354e3ea878a951b335c6d38c7694db2a3453682d51e85064e5208eff07e6064a6a6c721272d352e0e381b902a5199e333815092cb13944b247638ec61d7c48d4d478c26282454b4d418f721eac39d4d398c225d0a616c3750f8625bc6164d378ebe0d3a697c6410e6d34b62b296509a571d94ad64d298c3e12ca02ec05d07c110be21791b89a4f01741ef4d219412086a68bc7d31395341e18f939699bf26dc11040098346002265dc4e113f531364fd84e5226930b63af84b28b3f167c39184b297ab1594588497b835a25ea5d3c5470aba32925b6c9bb25652cd6b148f369577397c73484451cc11c86392872109652ae638985418e16150255bc7d304c603ec3958ab593ca005a559c64f0f852ac639587310f852abe7d58ee509c23f1a556c9f302392aae08e8148954f023c0754997932e3a3a552d19721ee138478a4997a1d24364788899721c92a8e32087389543476491b477395361ec43b94a9d840a356c36d830913e212ca54dc70315331f4c3c54a9784421b240a081ce950707045414a95832e06540e74a91820a049a546ca6d1dc12a2e26d84329513077c8224a87855a12ca532ca6521dd2a1686a8e2d07d24312541c1b903392a06320858294ff05340a5808694fb05340a581ce94f757f42d84a799fa61cf42fd86408f3b1b240e744f391c6237c46088cb09e613d43ce81ab0a4929de2ff983a94eb1c4c52c4a738a524802537ca6f106129c604c802a94df00dc94888012b4929b616982d71f8529ae3b8876f22f9223e01c98248a27223c2894a4194823eea533c34104c1299616f8f1094c70b7c87e4a49a2e23cec8b08ec122de29247dd4a618db60aca52fcdd11ad2353c1cf8d3c94b71af4b004a598c9e10fa29cc53904dd20de31f883694ab3f047de87711f35294eb6e8386941f0c6c1038a0e949b09a4109498786ea261c3e149978212060c01b8997102204b2524c1091a5510c638584310131288e51194b4948b03f40e74a419e060b7c163908a947b3ef40c18e6e947310c429e4a379e763eec163907c946705cc515c16f0055288e76d96330482286e2878bde942f025421e4a158bea607a509d6d12bc109a618d820704d1055e0dc815692c30c9c38e87d318ca1cec3178633002e160c350896094234644b224a0f84765b6c91145b3a58e192423845758fae15d42d94a0d8be656fa505c14904fd282602f805b039d1a7e0e0925523421a7c2464a0782361b8469a4a058be65562501d2db13ff457c25c49fd8bde4c3a3dac37906ee1ed46ad49fb93f627f47a584df1e4127f626384c91e5527ee7a38f5493f3024c0e749f78e960d6cbe249f581a61a349f741bd85be5a5a02ec1bd00b9173e0de85ce92b306f44ac49d5837a27524f9c1bd2e8127c60de984093df06f4c2749ed837a36424f5c1bd28f127a60de984c93cf06f4bff49e5837a5f024f1c1bd2d1d27860de973c93bf06f4a654087837a021a36cc1bd0db11b460de86d093b706f499949cf837a5b824e5c1bd2e8d270e0de9596937b06f494746db837a1b6a4ddc1bd290526e60de93da80ab06f402a4935837a24d24dbc1bd257526c60de922a935f06f49364583837a160a4d1c1bd23c525be0de921a8f8706f43e141cf837a073a47bc16d0afa50322d0c1df234a) (q (ReplayFast.packedGroup 6 0x2d429492b693f3023c4fc506f937241ba869cb3d1922156464b50c78fb6007437d87010b1a1b12861c4150f2543063e597aa93bf1f6c00e898713bd42f686290d9088a43b2848c63f212140aeb20965d158139d68158e74a173158408650a7a3fe0e9a2ebc01d0faa175a852c091039d428e35f866b14f1427e1428850a1330adca7b98268c1f021c06445059a7212cc3078504a12317b490791f68db31b6425a508784aa12ca32fc5eb0cbe0ea2765cecb212d41e62c597af1a2128264db8a0886230f7418846b7827e167c35b87b925464562832c55f275d349e09f94532e86088230cd14309d6458a0fec1fd20ca255c28143db8c22349a1ecc51f1dd10c468af83d907b6186418850758d4e41c6074827ea0df4f3c259506b811a2962122c2450a31419e0c08004a0cb193432889a293ff27fca7b461ba8a6186a830ca9b0f620e8a37cc1c104fd1bce08982b68b771be42dd86f29db73b6c97c505fae5a491c6ce4e23a15e388c11a8f8ca0a3367406993c69f2b389c7ca461ba35256ccb8d45038e5e1ca48284501a20647ac8d485010a06186cad950518b061b4449550438c2218da820c113056940fe15981a3306140f62df8486a0772dc4649835318b90f864bb855d07c140e6b318c80a06b2f441aa8c1a98af0d441af8c569d47251c7518bdca05740ac6398363166d3f6e0838109210d3d36a3a828c9b97364c02584531b953d16163906089571c0c7958a9a81bb465c25584d701b93c8e39886d11fb5131e7918f45098e3d32552caa5219140c62659122a05f11dc238853114b13c7665b8c6706c22d22786cc5719020d4c5b14d119e3a3c346888c96a0570d7c1ae8b54a03732ac2a58ca2a03331cc637854b18d9403e65f8da718d1402e2889632a01338845a6500787e23efa800cc4706b232a27ffd4b92dfe2fd27fbc9552c893fd683182c71e210bde17b90229f130b6cb2a4a6594ca3e6a014c0290482310a3c6c46f12421abc3c64f1daa0a3c32758c6c52532582a694ceb11e3a3e22390c58f04fe09443908d2892eb3a7c89089751f4d175e33c85d70d893fce8b9901f04523ef27f8c04f16e13fb626b84d51e853fae812822922f53f9e39b86d9123535966b28f7e9fcb172c95f89d69fc33bc479f82291dc131661b08c589cff3e7c73f822921fd3f7eb0686ad166126964d28bd916220d846004fdb8ece2ac23dfc7bf29422f8c0958be48f7f2b4c6d38ad88c2b1efc30a8e449fb30b0483a4e8797ba2f2c6078c0b162a09043a585651d0d3f5e42792171b213d463378f50934b26946408363167126961ae89a49277136c49d4fa19dfa3e827eac09709153c7622896bc9d3b3ef479e914d20a2244c8bb4cf3879e10b42594cbb99e6152c67641b7837e06da34fc0c70d3d2cd616c820e8227044c74e49fb989a27ec2718cba82b31df44db815895772aec59a844d08a63c7270dc21712b527b6acc85d31c3514e629c89ec9f4b589436b8d8f822e044c6c782b0887b2acc21e4fa3a4fe4aacb96464f8f9e26aa325c64b0c9e26ba7cccfa72fbe39ba39cc7d30e713e4e16a8d889f2317d48ea96e32ef52ace3258ab29f1f5adcc0b4f8b895e605a7c4ce9f0896442a7c2cefd1f0a3e827c1cf8d14da425c85995b51e153d4e88e8f53229d0826949950b0d4608227bad8032f69337e4e58cde9edf06442c78e449edb1c042c14f699dc23f0cb4c8fa69ecf19443268ab093c31704a9746b78d6e278272fc0411cbd3d962b18b549ec33cd44904f5f8f3e4ee27adc7d315453d663e9878c9eab43a476181811e793d4e2238ec48f7f06443df4f518cfe39127a7cecd03023d327a5c85108113d1e1a08f37aa620ada151c71d054516ce2e585c30ba616ca392c72527013cd62e585c30c6d3cce8968f4f09ca463a797c55f0aba2d526d7c03b1b5d397e01c803d1cbd3cae3d887a70e6d3c9679d8ec10302439a790c4c723053c661b08c3c9e2712e41744f0fa19238047ce4e458fa63912786cb2f16ea0d5459e41bb837606626dec7311b793c1e8958e011f8d3c1688c8e011f7514d62df848c8a5b14d4296846e9e07174cbfe4effa1fa3c5427190f69dfb3bf416c82c11e093bf683382c71e313ba648e91bf2a1106de0db8198930f1f6c4c3496186ee258238fc54d0e3d0c4e09e831290830d644204483899e120a746c7551dd11bb600e86ec94f7158c74646b98d7229ea4b5c56312d5274636b895491bb13944e846938d5e1a4a3afc4e511b90a9e3af82a69df3075c9394d578dae355a51cc17514713bde02094869b9f1b7c6e7475d880a5ea20b8c75d02e13bd6295845d0b8610f401085c5097526de10289b6871f0e541c746eb83a61baa779d5332e35203e1b1880e9ddf1344a734e2183ae38824e7c1df2e1d190e32189ce854757d41514edb8916214276ccb93040e308a76bc56716f93b567398e8d16e13b3e8fc82172be12a862208aa09d97429c8584a8782de2a1a75ec1df25a629ca75cd19124bd2566047895894db29b4a5840b181623eea755ceab1d5b3ab41af836116353ade16d82c51f050c3e64085651671050618795f50281115e22b966b0b553ad643f83a89d6345347618447223532ee2658cbb22513ab65f1836316853aae5be8ca906ba306a752c9471d47325c1b18b3c9d431b84adc92668cbf47fc32f45058db2) (ReplayFast.packedGroup 6 0x317e49691ea987734cc3dd4b019b2636e41f983e51a1529865b98b3d03b23daa487cae916020d8456246f18be21bc48fb4559a2d645c426f9118868b073c1a2904087372dcc59e8ac507362d9225fcb1517f2155c604430d8eb2616a00fd367003d0b1611a8e2c805339ec639401f84be068412d832d0ab224b4147801f061a48fc18a819f058a00a4c0c8327121e434c65d922310ea2164a268c350a9630ea014c029097d0b1600f830d0d060b144b387591eb1156612f81a10ab125d6607854b1811217eb818c9706a2317a2acc01f065a0c3489d819e897f0c546498cfb19fa2dc49db855910e233d4430919118ba4ddc1488327186d0b165b88cd71eb21d64027419f98162c542b1856517f21a0c607401f865a0c3491f825b003e24b425f819f09be25d20cfc4bf1e4244c200fc85f04b6097c1628569003e077c0cf816d14c21a0c4fd8bfb8a8e157460b4a6194c22fec2a38bfc858b0b1426984d51fb23ec2630c35118c1337613f828c93f727ec631d00106be0d4463147bd8f7a5a2a5a6c9671fe2337242fc85f09a61354868485fa1fa137c864430da47e097c18a885f065a36441868b4d1f3e440416f8f16969b0684752430d862a364418683270fa62d347ac4d9197ba369c6054c4d99262dc41b08cfc90bf097c0d0885e93f740d45f1485f84b6313436e8d91247e217c196892d164e0904186899290bf31346c8923f003a096c12f83150ed21a0c6d989fb125a0c346db851110be3d643ac869330b536de76690591f8e462cab490892ee20ccc417886d06c936ce12d8c4d0dba364491f89fb16611b768c896450db9364687b910109b2432a2b4c5690ab6157c2ae8b110d062c7a2b4cb1b0ad615a460d868317f91b761a483470dba56e24fdc31f13f60bb22a7ccdd0a9e15a45bc4d8f92a6306a37ccb7d0aa22de2153c01d054e0d1c2c786f89447549c5114d819daa5f325a6c7b30f6e2aae3ad89f2805300a47558947232234b464b49fb927627ea530c55b0a9e3052496d6452322499a186c30d1259288e10e8d211b9e26da487d19128b921f605380f48f7b4cec35847b9ac8a56549334209825e082230ad0071f4d167e2cf86148f1b190c49046159dfa1e3430a459f9dfa0b642cf478d858e08a47f446159dda08a476e459f858208a4775430d9d6e3f3c160908c858b167c162830c8b3f422c1608fca84130c9c196820885eb1ec43dc87bd0b3d082643e832f029a052c17a801d062a288c10485fb0e661e34509866f0c2a1fe66c98db31b71082603a825f00e21bb407e828307c6007412d8657041244ec53087d30cfe19bc96f8d8114b65b8c7c88e911c7e58345989623121e21ec91187f914cb14445ee4a6187c63d844f08a132a522714ad485b5039e46e450bc647142d288e197814d10fa01d412f80710dda03f40a582f507c6007412d8657062a1a0c34086710f1a1904104913b14c21cd452d96e31f223f5c7488e871c7e288cc234a6180ea01c4376801d2a523cac2da81cf0692162c743846f05e602544dd96b884130f8c0d198190412266c508cd8f056508261f18a132a5208240e781131c7521f6196832f051a0de417a83e3003a096c18a8a110cfe19bc7b7873314b64c8c39b907110f9284618a878d0e6e21f4483d475235241d243ec87d308e14446028be315b2241c60c487d97ba303456b8c0303b21f3c4fa478d87c61cccc1e97ef14266064a8545439ce23eac2238fb685eb0c9c19682f504be0c54197814b029a284403a828301fa01c4a6086ed0a861e3442fcbed17d22fc442f8bd68f1b097c376801d062a1cdc3998f750f0e19bc3c6887d1a5237146db81ce90fb319c6598b490abe0d7473f478d997e32bc634887d1699150e32b83150d0639d42a18bed17e22f5c5fa8b0f1e361b9471045439cea195c18a8a611e361cccc1e82110dae1e342a14a61974a32fc6618c2b18d22d341038e211eba0b7c7764a11865e0bd400e825b04be0a341bc8a110cfe1a0c3378f6f0c821ccc52d93230e6e48944f48d2917d1284618a8a110e6e2fb45f88bd717ea15746d34a118e665fbc10892bf253a3ffcb6049758992448a49dca1129ed1f1622097e30b1234a217ac32f05e91cde39b8a648f7f2714530913a8f1b24ec8664543aa32401221fc543087e1cde7c48fc305ba3b8221fcf051ed238048908f1f09ba25d217ac01d04b6097c0a58077029a01e403986ed051a0de478e907505ea1cd439687330c86246c39b827b039e10fc385878d0b161a0c2c4473786f209fc7f386db03822aaa2a1cf1b218a3e6c5328e0485eb096c03c828d1e3a41d41bc807700e6097c0a686ed065a052c00e8409263e150c3d587d305ea09fc22080e10b22357c6944543881227c439b85fb1de618542a142f5829601e4196807700e6097c0a686ed1e3a102412d828d20ea4c7c0338657062a1f143d387ab0fa61cc413f80cb03820d343df8a6505ea26923dfc7bf1e0a5b1474342f584b641d400e825f0d061a0433882f50e6e3bcc2a1d7ef17750bd683a87a70f561cc413f913b038203840d18d9105ea118c2a14f1da64646a42044d559e3a3552330d0a70cc1438ea8f8260a1c31c4c2a150df95e6159456050879ce66154670506f8ea61c7a4dcc9b9210e41ba86dd0db117d1d96a7b87652c89437629f878a912f225c33150db8182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d020cfd0e91e223e6c83182c7033d10be2178bfb1836154460a4997aa262c9a4b5c96b132d024e0498f468d471a9470d42a386420a8a073c0e728490176351805c9be3050c7c54d8b8f9a4efa6a3c1fb1a8d2a5e0fd8a96903f0e4c40f4a9d83fe2a72367c2c10d9d1dd600e877492eb3b3c8af46f98fa6362a1f0cdf107c21be2476c6890d1623b2217c97518150f46353842f07a22f1a324c93b0c9257c271dc08129c64aa41244e219bbe08d4762498993123d526e7cfd520e9285e50b90a52fc5371626696b09b7b01cc3764c5f98be4b4c0608a729b6f30045ec83551791317e0ef90db25a64ffc594c07715c301cc01542f58f520bd2565c1db15a52afe97f85ba9573158cc334a6383b657a2530c2b3150e0ac2520cc5f23f1271608982ae8c0f298c30395ed1dc9265eb078ab88d0b599c55f8ae106a62b2a265d379003d069e097801f034e096c2fe83b508be119c1cc832d051a098c26541a7865a007c4e281a704b6097c32b83150d0a119c1cc8a41125a0a34131848b132d2906342801f08ce0e6419689c5034e096c89d819f051a098c74e4685865a007c4e2825b04be17f418a86851e06222c0098a610342290449697751b6d290612f81a104b6195c8eb913b048229047434a61938a2ca24cbd8371d3a26247f68997121e2dcc5b2868d14c10f3e1e786a3090d290612f81a12276067c5208f1709ba4402520ca41033e43da6dbc4bb0a9e3cf48bb9163124a3ef2594c25f00c127164e2828c94c73c545318f9c938b19bc00e801f0bfa0de44e28f590d5e3dba4e2c32d003e1a0c2fe866f003a19041bc89e90e6e09e4343854504b6097c18a89c50c4253cc94f8ed30f763974598960d1b4e543458644cb96523a72264c4cb09c6132479c49978e6e265a689c19f21d126d602b89b48913122c42884889a1716fc8dc4d039e2213148724a7194e200dc01e8e6e94e33b8401c8e62931329c44c44ce18996458c2688f3c9977067c74e4bcd979a481c5ef418d978a2f845de818d17bd132e7a19169099645da5e3c0e309192d3638590e0885f00ac071842e830f3e6c0c38e6e96531cdc0cf4b27803a36643bc4b019e3e3cfc1fa8de8957333842ab8d0295031d8c1a54a71830a061c73149bf9fea0b641608f008ad31e7c995419f8ad2067a0f1c1e30dd9264e25a82f2892b1254868498b9e3644ec5f6484785723ffa3c6c9e11b791e1605a8781818200aa3b3c0b50182077c49b4723978e2f5c1a98b0e8a9f259c2a78b4c861f39b418746e3970e0d445c7467d97ba310c1ab8b3c8913122424380e72d690d160e081b903310bfeb0e82ff07e20fdc71a42ffa23a0fcc726426f85fe0c041a2826f039d00a633e80291e320cc41ad867c8dbf31c4666836116a51ae61df8d9c8a5b0b0c77042418a5a2c9c1208e808c8743ac71682351f35173e2fa898c8a5b09044c98b2681c7038c42343d797b22ce41ab8c3e854f3944104c227204907861a88b2883a3123407197e282e33ae4933412998ce0d745a4401fa47e097c104801f03c20f5c338873308261cc42fd825b062a0744b4e817113165874094983d04224a74368961b090211bc2a2812f13f6144442f8d908253262c39981710e62007417386fd12ae45642e782a726ce04a42b981b5068e3c8a153c52d13160c848d4961d2d3a190c1538cba8c871d9c321857b201641e2321c0dd03423442296c6dd0a5a1d9a0e8c25f0412007c0f085fb04b6190cc0f832d2fde60f40978049003a1ae40ef81d08d7300742c5929f21c1190e12f8209003e078439984130dca096c32b831526ce0cb4c1e8211253a3ffc0d086430d5303745524643997e31a48048cc287af1cac39897b52a7227c20f0c01f0efa1cc400e866f002e26dc3998209283107462ed8150817b27ec2858bdf179a0d54609405d87ae1c8a00fc25b04120cb4193805d017a262c00f825f03a246a46d989c52d3a587465d828104fe04bc0e087bb1a15074600e867f0cde1e14697864114b618dc4f48611160105c66c98db907e60fc468940bda47e0174196801f0a8a0c540978737137d018661d859080bb0c9c00f820900ba0184205812f04b646a483a825f017a077c209862f157102f61f1801d0b221104338841312361b1c21f406180ba0cb41408379003e082400e825b0cae0c5433f86830cde1e043c28f6f0c8227944d786a700c2077c55c840a80c31a1c09786210a8a1624205919100c205440e887371b223f7c78d405d825e0c9c196801f0412007412d825f0826102c2fa87350e5a18bca9b8643096605c4354878d00ba1b6c36f945928ee02f483b8e6080bb007c10484130816097ca9b85f50c5e007432184b302e20cb419387350e5a1aa43c6857b00ba1eccade86b9090a1b8cbc7907713c5017600e84132a6e18bc39a840b145e0784b3b850500b91aa612f9537003a2a0435495bd2f1e41dc6db41718c5e1cb42fa8327065a007c104801d04b6097c53885910b1628548c8871302e226bc15786b90dc60f44297935b009200aa538c01f0e5a1cd4104825f009229c224ac4951d3136de4f8801d04b619fc3c0857d13d21aa49f69159090a39844f186e294e327c400e825b04be19fc34189e90d52162424284810b7e0f440b8870b14e136ce2fa90429a173a8c2888eaa997738cc42894188d531e044f485cf0d51) (ReplayFast.packedGroup 6 0xf3c1d68712948b13741c04a3992be1232507c6af153126a631f824a931700ecab393d29283397c6d744f189e24ab2413d67904851eae6d888271a4516a62d491888e4b447c885844922351c8e22793368bab426c84e90b7098242ea081c7ab020516a62d495e5225d174692c916e8b6b46cc07a45a988a2113c76844c98b0a0682235c013003601ea218c679003d0fbe02980ea860b0c1410e43df87da0fdc89e434f869e39947a7434f9e2a3a4c0c190f684a71f4c06c8aab1531079e23584690f2107862648ce082e70fbc75740fd89be3cf203ccf350ba217d48ea8f610c8227a203ad3af17b101c65d580ff175601d4038807903ce1bb206cc7ab1c3502ce1418da28157175455d84e5015501e60f380b30392054c14580d9175601e4059899b1b7207341bb81e7065a1ccc5088a5e81b302cc14c8bab00f202cc6dc8d5b06ee0de4145952929aa382c025809b003e372c61490e32ce102ce14181e10166531c5d540b3975605cc14581e100f20a1c07e81e7133601d42e883d501b216d45b685a900e202cc9c1972b29da3cd4177870304a6096c490834f147226241f08fbd215a089480f43d58272054a07ec1e1175605cc9c1828b00f25caca7685d1133618840f380fd01fe16d43ae8b6d07be17dc49587290e5e580429a87c312c61df43ac934123da153c1ea872287bf019c1798bc107be3a6c855417383c22eac14580790ba23cd40f3814b003e03f407f817287bf32fc5d28c2b141e31a20f0c28303c10f567a480dd12822a948bf8ecd135244aa0f0c98b03c22eac03a81e7003a35a439e8021254e4b0437e81e72842370a1a7c58b08621642185c30b0e4a4e5a0f0c98b175601e403881e703c21cf4a6a8a132baa31940a997ef027e0f7a0f0c2871756262c39e81e700ea29140a9813d1f4a4a9ca6081bf003a07841a78d6883c3262c5d5807903c20f52522c0fd175505ce0b981ce93172eac03c898b285602fc14180752e1a0eec2e185c9148a05ce0b98da293172eac07f832d050e00740f382830516007c5d5814b1316284c07e81cf02e632ec130961f2e95262e00e81e705060a2c00f8bab00f20c9c52281c102e627140f0826113163d9c73b4cbb80f24a4cad495ff0b9a16d2522cbab03ce052c5224bab83ce054409c813b197659da2dac13f0b6a605a384c73d18ca1c224b1c92b0efe268a391cccf17f22eac6188cd32e76258a0f0c7231a5e0d740f047c5ad663e9a2c4c5890f8a47b270dc7b30f152f065e0831d063230926d1ce7704c104a60948be89b1f020cba745d18ba2172431b4d459e16425c26790a88b6b079c2da8e30858b0b148754d3385b23812697d639166d0d061a089c487d30fa47964c578bd219948ff91f2980347ec7234bd59e8a3e5a22bcbd508ae315a5eacc0117aa2ff2129c26105d2094c15b4d2d844a4042689cefd1dce3e824bcc9790dfd32ee00e80b298af2c7c2b18c1a97f72f946d38c188d9f18fc3674a1b94362f5a5bec1cf0226024a4bccfcd044a40b2296c9bf1efe14b47cd417382e6390a2a8ce2b07ee0fb486b42cb8b4625e42b1855081570b2c0554b4198ae40e2593caed15de152c5794acb9a5a585255acf5708a6399a004d45300112a8e082812c94830f3481e4a2b8e9232824b6c54b174e3242427c96d0ac2213a4f2ce6f1d9225ee16f8e628f1b1e346c7496b92f644424b4c073126d257600b864113c9254e2608ee2909f25b42a48ca48f1b25a44a98549182d19265658be2887325ac21c8b5f16fa15545bc4347868e213c51545fda53e1eea22bc5610ada2c6a21fc1db08ad08565ec95cb17f9067e0cf8c0b1836159c5fe419f833e2fe42ae8c00833f156c2b08c0e813302641968215013219ec00f84670d0610fc9b3832f04b6084494e86d704be0684120819e887f026410a867b052748fc0d34215a47e085404c825f04b61cc4399872b087e19e435d832d04221b4c94e86d105261eec120895c887f1cac3998731003a0a3452083791fc61e3210ac099003a069c36086750cd61afc6974099825e085404c86710cf61a0c21f825f04b6007491f89570dfa0a3431792cf0d4a4a9c6a5827f0c3a1024233845f034257344c483e1054b42b47de823322e5085e0e38152842b0bbc21f4099813217f4445807702a9026600e90a3247e0a341bc843f04b6026417785fb0e065ed44f0965329ea19144d18aa30c920ba204cc01d214648fc146843f04be096cb9582a504ee085c10a82ef2ee60554a108077036a02641514a79845a3efa3c1ce230f0639341198dfc8f0708dc1188fbe8bb759a46d182331ea510fe91f801d0f0610fc2ed825f094e04bc341825b14f1176e0aa807300ee1a04341825f04b6351423185db02a606d40dc80990056549408e4a7984221b5c94e82412332344a21fc7830ce2110412f83e3003a1cf448d86c702aa101c21f4783a47e00748518782942b1afc53c4783942a17ec00e8ab50cde1e0c3208a40956b3dd450a4aa389162eec209981723d6071c7f24a41803a3dd4146866f0efa2ad250ac01d142a1b0433a866b0d7e2a8a50ad23f003a2854337867f0fa6167250aca15051a097c53681a126ce1cf431994f504c6096c65d4a15851a1cf450a801d1e06246c12f825b148205546a58fe494830f0438e8a4101b616442c38d33036e60b22a8cb430a92)) (q (ReplayFast.packedGroup 6 0x743b3416580e25e72070c0710132023c0ef9421038e0cb4a7280e107c605ec00e92d3011205941569501018224dc0398faf146e00ac08289bf1f4e2a2c77042ad83be00743dd93ff16524a7a0b2c1c70e624c2c04781c7062a0cb4197872b011201c40ef86e50a8a059424282ad275e306c4cc8bd0855b2f8c1568be682cb1514038934b0afa16146c88bfb0bb22f145f1864917b22f843ea87cd02ca1d4ca1f97f517b517660388da717fa2b6460a8bd1134221e443793a523563014a1f8c10890b02242a281c70e620cbc1968315011e01c42428be7183a2b6c4d0887911ce4a6c98589fa890b071c398930b03be071c18a832d065e02242a28071011e27ec6d382ad8a8a1b945e28be50c922f743a5810d0cba2f64063857b27fe06dc7c787d48113077c00e819d03424a7c044816700862b8212ec9533065073ebf792be80eb01d45fe41c7803a077c62f40e181c21ccc253801d03be0384399815302aa01dc05a852881c30074070876701c217f20b5cc1b1b4e2f9a075d07504b206da070c0e103be508499180eb003a077c03b8d691a8235c4038828d049e09fa075c071003a01dc03986c903be052caa181ce81c301c46a5832f01c203a414640e183be07040e6938500aa01c400e8077011e50846a5832d065e038401581c7080a5c6c39a862f0c6603ac13d89af0e262502070c0e10519023e0ef8071003a0dd40b59421011e0ab412e815113d6054c02a872d090a176431987630c5e01dc4d78a87029200ac07189592bfa3a522ecc07103be05ac1ba89db00864c22242c01d0c6a261c34d869d23ea03aa1a1c0770c6d0ab60ef832d0559023e0ef808f055b054c12ec1df003a4c2496980c10a51023e12e807103be26dc0a589eb011e05aca2c819d233e5ebc985858684bb077c4db816b06ea015400e825d055a4c24969878084471174111425d83be05ac0cc825d1e56176212ec1df02d653644db807128420cb4159846b033a00840a589eb011e516412e9191306a161a12ec3750686093455883ef090a1022047c16b06ea00743e9875b27da0664047825d0f165194558860b07dd2d7657e93af15d126de0ef801d0ece4c22403c7db05191dce6d28daa8de7026c07a46db851e4bca306c2750c1909be36d826e89771c2c25d42218442173437943058f621ea44db830487af142c249854709e64bc21d1c3d719763c341d1832d20c10e8e65d8f0d07ae0cb400e867f0cde19041d145d78132090a255c6790995090e38180b30ee503b60768071158503b61eb8cbb1e1a03b433c85d7003a1c0c6a940ed96720f5c65d8f0d01da0c5418d8c1f0e3a0e8a076cb3918aa2cac1eb8cbb1e1a03b412186210c5212ac5a44243934253845ab87d30e0621dc484887910de090c3588b050cae122cb748807082a1514a388b5c87af0f5c5e48b2b06a22c425e4c35306ba2f22255c0990955337604d9412997732ecb178b3899770d848c04c65a54e3f4466f4427a62220c44008829239a00e431e8083084e4d74057851d2a912f1e6a5827e83a3074499c49fd89ca27f2556d577024d259626b818500090b5e16b8964954301c420296f09423015cac4499393260902507c6bd178d01ee038807a92c719ec00f48f789b60fcc4c247b789b62cd48f3800486cf21b41b34755a69a2682264c757274505660719356828f1f4c0ac8f5a817713240a3809901764b64b61940289931be426485ff1325132637c84c90bfe222c02285fc8df30124c0d4223890e46e42019384828f1a0c9bc40498092097c02480c1028e02d400e873314e5078e12c8cdc828f012405d80c10f2206540cb801d016a14a40a341c98f52088a0a3ca9901661edc4ed815081670074507407984ee351a032c1df00ee36f2024c0790bea170c2e086f90eb6012405995aa809306dc03c85f504c2170c2e086f90eb642d431985f70f22151491796ef012e036450881c9269646e402495a903be35b43aa4049836e01e42fa85f7245e5bbc1308a1103924d2c02480650032093c0f1828c80cb18cc2fb85f504c2170c2e086f90eb642d404b80d9237248dc3d885c504ae0a041388065028e5ef2032c0490f221514032875505460bbc17683152132379454648bf80e202623eacbe3178a19245f08d4917bd01e650881c9269613240d088f7068a06ec2a287d500f201c4b718aad04c2025c3aa8733094d1d5631080d9091e2a8439b86af97fe2ff45fb8d6f15a901e60dd81a1099207243aa866f303a1abc03c47558faa284445f872d00921f4c0d08545036e0d1447b801d26960c543998a9921ba1d54309861112c6019439b81e31b2106ee0e181ba8d5f1f4c00e86ae955b026403c4a118bf2264ca6388bf0bf200743e987332dde53cca7d89930d5f1abca0180990f15264e06380c11115258eae9899287971fa41e541c983921f56196870305dd072633c8e79003a072406c86970d32005a0e4c9790c6225e43168aad0faa00744bc8a110c5a43740ef85d312c607240a94aad8faa007400b90dc942325e43ea801d0d221e3a4bcc7d50d89250636c8aac8e0f25041d546ff8dfe1c1c4bc426f84de2842615c5c50b8256124a9cc2b09b6254a615cfa9098a3b7a5d5c24d120d2aee0b1932c83f708146ad81fb1ed92aae20b8805114e4d12552c4172689297e3e3865d2e590eb6215846f2886) (q (ReplayFast.packedGroup 6 0x3dfa025c04b060532ce0258cb293e3012c4f84a7d809629f2110c04b044129fe0258a7e98cb012c6324079809601e2129c04b04a509be025826e8683012c1a049c5809627125bec04b16f9285e0258a168c1f012c30747bf80961efa670c04b1ea1141602585048db3012c36c4a9580962a52504c04b14111ade02586b68a07012c28143db80960f6a0fec04b03f910f6025843c8227012c089464b8096192a66fc04b1ecd2db60258b6c9567012c5594cbb8096337a61dc04b1c892ac60258ab09843012c6904a8980962a2254bc04b152d2566025895893ab012c4ea49f3809627ca4f7c04b13dd27a602589e893cf012c4f349e38096278a043c04b010d1b4602586d093b7012c4ed4bbf8096512a5d1c04b1aed2dee02590449387012c4e149bd809626f2042c04b010926ee02589ba80ab012c02a4935809624d24d7c04b135d160e02585829347012c4d147c380961f0a572c2792d7d293602c9588941f1044abf4977825e162a1f0c3e1290a25dcab88cf893f315940eb9461249a601a4f6c04b13f2095a4efc75b1535261e097896304be19e433d8c3a92c7097c0d04937809629fcb2b486b80961af44ef484380e22b923cec04b03be1e723fcc13d24010aa61878c7c8283004c15481408f8301144214433820a10ca3dac42b091d1ebe6798d0a8f57007475e476797b22ffc5fb864f15a91c8e26c84db1e851bde0838d66886705ec21946ed83be1bb216ec2dd08a61db437b440185b200f443543798e464544221917486ef012c79143758d861af435f801d141e61942468043038209844ae8820868f17e430884010c6d0a660388099136906ee13c937a818b007412c80c5068d012e1ba8767053206ec71c804a86eb353c0258045130d0a666a78d5b0532089c6864373872a020caad4299a98e012a0e6c07103c506ee0dd804b1a1a01c4203876701322dea0e1c45d13d9012e02581bb99c2353a025cd0d1b2607340dd82991aea007c14580990862258c12f8d5b06ea1ebc0e1837706f20dcc5d187f90f76012c6148c210f6a00a422893ae8533073418a82988377360c6c9804b06f20dd404d82612a3a1eac23881ba85d70bbc12041cd9a9e07343998d9e839b32ec6c98d5b06ea1f040e6837706f20dcc49b8a6d130e01c43b386bf04c2547491b84712372380476c83e323ea11ac79b82eb17ee2b545df8a4d1709261e6708d0c926f364c4c38dcb126d33861138d5a9977026c0254311a4ce0c44a7b41bb86e606ec1d14cb393861cfa0b8c00902e132c63ed937c995b1b5c8344b6b889a2daa62fc52b012d036606c8978968313944c2403189ba00c45a04b6b8c7a020c93c93e72fa12cb65b583551659315e7178e590eda395a4b8c76d0bd225c229bceff09ba135c880416782ce14dc9f091a08def1bdc2de8c5697c317ac2ec4ba3829a47721f4c3e91bd11bde2f486f7260a464a425d1c910962e8a41bc333106d2e8e3668d3a81fb03f478f484380b2100c03d430386063482019c0331dc200c46fe42e5ab86210a171c2e505c60c54a1e4999808a26624f8c4b30a7e27c43c743ed91ea47f2037c3ed00dd295e17e8d5693db3bd44458011002627b24e3c5ed23ed1b3e2f686ce92a70244071843a9103254c224d14f088a44748b684492a0245ec7df8441275a0ef42e08f3f007a271c7268411044e40840318783110235f4178982a938f1124a80917b08823efc9d691f11e7e00f41de85c107c601c4201914514ae45944e384e928a643ac8bd920510521fa490992bf2041271e5f092b31b3205ec4e3451b8b46146a52bca57076511268a7844922e52d0608386cd2a892bd62be96449577042416e950323f501be26e83b305be01ba540c11b05fa1b847fb47b785b21eda531d1c90662092a254cd1f0951295e418803d05be53424a9c9531d8914e60e185388c1b193430643258bd60c922a9c553157504a63418128822f016cbfd4093822e024a500c1dd00e2298a3dfc2b90f7d26e60ed8d8a8a0717dc2814721803a1c82330c5eb0cc1257600e89b891e70dd46e44539836a14e23f2c01d1501131e06e84c683fb17dc0fe45218e92152c29044ab968236da188c3212fb10a1e1889452828f06b4888410f8136043a094c8bf0956051c1438a570cfe19bc3f28f5b00920bbc09447e58fa60a1c52b86790cfe19bc3be895d0d39132e3e9895d1eb5051e1438c670fca2d240ea8679196a195c9d584cb04b60a1c6338679196a1f3c3f28b4903aa0e1443b890914ae19fc3378657271e1ac45d18621028e41d23f2c28718ce4d2c05d8cb300e22bd497290c52d0a134c65744cb8d1a32b21c6c87f11e50a1e144828715ea195c65a84cb18be097c2a287e5196632ec5a4838d140232dc2a58cb099771f94659855f195d317e3f28cb30f9a076c93e88e5121252fc1408ba298ab53ac00f4c1f81320cda608c0f9255624fa5f0c10502124acc8b24033806600f46f443f79c260fdc8294bc99a5a3eb2570cae11f7e17947d34ae18bce17cc88e4a8ba10e3602543c0c3051926fe01b97d10302002c09349b78cf6365a4ccc05700f5261e35f801e82e7377c0b98ec492a711348a74941928215b42b08b5092833d9466549379a7a56dc6e847d58666091a264c6a109911e063ed873a8ecf0de41b9869d80e20a322fec57b0341176601d9434890b) (ReplayFast.packedGroup 6 0x165c2c98cc708ba15ec2c083af155233ac680976f02b212c4520432b8b6e0f0c46142c987e217941d441ed913a10820e5c6451345037e2cc85972ea103562cc85970b260f9428a88c3118e1fa444283c48143374c0508d3f09ba36ea050c7a51b9a374c0508db5094622cc48886cb1aa247f46c240a18592028469280d51b2a11a402385990b2a165c2c981c311160edc2e480df19ce33d467784af02b1037e06a8d95059202846928469008e222c2fc85990b2e037c0e58ce281bf47c42348047076e127c19592b3096a14bc08a81ed177d03561648dd30f4a37342f480a11a4a16546a88041095236d406a83ab10fe47342bb8dad08ca285a06ac4a91b6a34fc0de83b307c620c444380d50ebe11146d68d7b0ba611046b940d5888a36b46bd85cb088214ac92b80d501be13fc6dd8a952b361ea468744a98b2a12a469f475f82f634fc6c2876d0ebe35ac370811b15ea551cc078cdb088a36b23d4c441088a36b4289c0ff132d0b266e987a51b9a370416485131b2a113c9ca88db110a15be5068d508a27370416487a51b9a374c0508d25008e15bc44583b71aa217e46e38dbb0a2608d46d484031a1d15be220846111aa36b2164cdd309c634fa050c7a51ba637340508dc11aa2115469f84e303060ecc16f8a6e8143374c3d28dcd1b7635442b78d9509b200ec2f4845307562224419809b12d236b40508db526220b243d4456f814236d40e18dad1aa2166421288a310660ecc69f40a1924636544af8dad0ade37046dd84c3094622d4462845d0b2e164c05083e30a2915be22a856e92bf1664212889f0fde128c4af8d50924700ec4914a178a5633524afc425114620cc2f48b809247114c49147ab810616642ca844b2eaa257a289c5970b260fac289950e8eeb1eac3ba43c5a3a60f124b4cd251b2a36ec2f784d9100d257e2ca859308965d5a44dc8c70a2d217e44281832eed201e2238423113655523dfcd251b8211446ca47aba41a543a3d2c25f1a4a36146e9807104be1e9404c93791aa236ecbb8883125220b6c6ca8d3f09b2419a3d4d80f1ad51e96220825b1a4a358c6a88d8500725dc44148831239a2004211952d1b5a118c6e04781884a46ec192477b80761dd62f58d188aef111421044b5896a4acc2bb8d988e8b229c465847f0f3e1492172c2e512610a5614a87450f491c5e7cc82250dc72f2480646d3894e18ee06087aa8aa301dc53945378a6e3c42195c32b096914e6b7692108a47217c5ee8bcb06aa303a19bc7b31c2e46e2188d1ed142e34a217cc00f003225a2156cf3f22f23efc14fc5ed047700f4ac7421783b25bea109c32d038d05a63dd816905590806021819513b507d60ef821683334a7c0ef8485033105de30587c282670efc31080670821048643b890910ea216441a806d0c521f3c35894a10d6a08f411d85ed035e03343d0863b04020be4099829503e902e60388acf01720cbc5cb81d9065a2e1c18a8337174a0c440478b0706ba0dfc43c880d04262eb409086870d364d0c5db412181720cb45c3832f172e0c440478b0706ba0cdc5d28071159e01b407d81211c5e5e746fc855110a237ea090c337174a01c456780b9065e2e5c0ec8315065a2e1c188808f160e0d741bf8879101a084c5d6832708d605dc09087a90e5a1cac3df4177865e2a1c53e412181720cb45c3832f172e0c440478b0706ba3c440a58071100e05dc5d981c1011e2c1c05c832d170e04840388acf065e2e5c0ec831506ba0dfc439890310ea21641988327171a1f0c29c875b302e2ee45d88265053e5132188c337174a01c456780b900da0cbc5cb81d9065a2e1c1938b8d062a2e3c371829106fe21d443c8859101a51341098bb1175a606438d83111c2a5e7406187db0d3614e453e40b9a47e2e5c3ba8bb90f9601c456781d9066e2e9403680b90c42148c1c3877b10ea21e45c38835101a08ec1098205175a5cac369871702aa11ac159919a8e2f266c38b87808da71ca449585f70e5e1b4cbc887c28a472e5c18d8523171a4e0cb95477b817218845cb877517721f2c0388acf03b20cdc5d2806d01f60e1c43a887910e620d440689030476084c1028bad2e56257c17786e50dfa268c3a1877b160e023c0ef83d51b851dee3e583610eee15142b29367176902e63ba8071066e03ec7e8873d0ef62e1c37e8d1f0f521c6405c828c9a3f01c468f477b80e22e5c5d282b9063a1dec68fcfd305191dee39e97ef30064a9c3d4871d0e2e38443bd8df52baa57623bac07101f61f4c3ba8fd119c254ea3bac7d300e22b3c5cb81d9066e2e9407d8049160e347c5c3831d06ba0dfc43c880d04262eb43ba873b0c16268c348828c8eeb1f4c3d887190e2e1ca43ba4d1f8e065e5483083c125a230ee38c96ac8d3304fc900452386360c745c68b870e3a4bcc8d182a12f2a0a3c5838b8f09e22ee219bc071145e30ec5dc87db0c6a01c456788bf066e35e43628bad0e7e1a640698315065e0c9c10e8b972d3e148a61dc63501f6346c35d86730cd230ea68dc6350322381a4f8ca0f081d1e4e3e3948882871c6c3539295079a1e4c0a189ef1a35187e9f4861f13e134360b0833c9a172f6c5eb8be5177a4ec45ef4cf995ae30345ee97f718051dce3b98daa979339f422990228ee71dcc5e44cf3a17e29e653c82250466408253cca791ec50c0eb608f710666)))) (q (q (ReplayFast.packedGroup 6 0x2ce41458ac309aa0a14582806d0bbd0a5e14b84bd16ad12b63348a1488730a5c5ab8b39051612b421c8c1f169110e626a850f08722d6a256c29716ae2ce426a8315244621e447384bd1692143c2608b5a852f0a2c56184d5167212b45a4829716b6142427f87f68a130c5418d97270e3a2c8227fc50b16b112b606987d100da4ea44d6850f095a2d6a26ac12f16bd132632089e8897b0a2c60f44b595862d843e789ab16ad12b618a843986f6007409f871b303212f43ed873b1fa61b542ee8d390c621a5c49a896f2c6a1f0c07681eb0e262d7c21c93ae852f2ce414b8b39095a12f214bc4b5062a0a5c25e44b580e22b0c033813f096a5e9c5ab44ada6ea2d7c09f897d02aa054494f831503d22ce43fb8da70a8a2d64739896709aa135c3ac91df095a3d0c7048ab0897b2d84097817786da0efc0388ac3027e25fc5af84c916ae5e9c5a48177062a0cb419389a116220484590417796be01c456184bd11d621ec4d0807115860db41df84c916ae25f438d813f0f9e0decb8083a309fe1f4c3ad8177128513fe1bd87cf2e020e8c4d2820d06362c8225ec13f00e22b0c1b683bf16be13245ab97a7097a2d22264c1d90f9e034c3468d9d20be4924ac188b10c4221ec4d09701062a1dc47348b62898304fcbd38b4926ea2d7c25ec20b0a222d6225ac1d901a626ac93f8799100a229c9f5836c896709341789075040a46a4a46836d16b50e960da83a4896312c495c8e3709b6394a258cde71bda13046f544ab891214c42998a088953021c252c09904c1128e0f4813d29910cfe46f88e510c2202ca54833e893f26ec25e448796da0bca233c4ab13f61e3442785490ac23182231c40f0bfe27c2225c63f0fa910f600e858d1859109e2278fbc884743b47cd8e8f084e4362210c3790e490f9e2f78ffc87a71c0437d858f1a2d0f3e2fb89c30c6d0f1600d89e6878746cca4742959602570416c969c814302843c38962836300742c640e584c603ec2c740a1811e039425381b1052a015cac480e10c6a028214ac0e5036f007486d41b181ca012467940e58e661cac3e9923b003a01c40db80c1016a031c05082590a5210f4bce84c9156e005c3bf80e5036106de0ef80710e5606dc14a979d126a27b413042958e561f4c00e86fb0e02163c3e1877f0341005600a8294876b0054961432b802a474217ac0152975088e00a88f0836700540d941ed802a1fd20e5c01511dd06c6541879c83534c8c3334159827a1e7206fc0d519962d442b58cbe81ab3cbc6df8cc28143097c86340278bee1b4425940159b76354400a8d0f1a7e028426d83f301a9005600a8dc71a7e028426d803f0b2e164c1f894f905910056013801500862a82050cd951a7e005405085970b2654042ff80471b82135c06f83e30a2a230c44594ff232a47342208dcd084236b2013c0271b5103562cb859329f23bda013cd3f1b76009c2cc85970b260f9426d851506560352013c0271b29039e0738115003a16c2073d7dd13c2039a08ac77d1345039e2d885f7039612ca013c02701bf02842ff957f0029009e00a8047014217fc1f180df080e371c013950e81bf005402380a10bfe343c06f8027a9fe22848ca888d1b9a11040f68dac802b34fc6928015007616542c981591b9a114c0138dc109c2217c6984027802a05646e685eb0142039c6da86d51a4a16642ca80271b8e04546d48dbb09b60fc44038dad1c3e54ac2958ce5079a32f208acd25002a00ec1f38774804f005401384db1b75009e05085f701ce36d4692801502b2373422985eb0daa16642ca88071b5a387ca95852b004e04546728cd5085a0bd425986110a0d056605080e71b6a005469285970b2605640d48dad088e108c6dd889f09b6226a0accd25002a0e843df81588353118c32395990042387a073cd25002a00ec05084cf094a1fbc44291931b9a17ec07387870ade111c6d6981f0d7e371c1648dba81cf005426784a5116e23641d08d250b2a164c3df97571b8100560508d950bfe00541f18d2501ce0ed4220845d1a7e05666e081830b2a165c2c98dbb09ae15c428b88c511ad039e00a83e31b2a34940738d3f1b5a3734a6b8dc11b76135c3d540e7802a34946d68d51089a166421291cd11f2228c40187a3035206c43cd85ed111e4fbc9044037a3ca541a00acd250142365469f8159002a37040c180372f4634946e08183006e4d9c0c180a10bfe16642cb859316be2da44c88b77089611546d68dcd0c8e0bd4a1f4037814217fc2cc85950b2e164c01b83af26ce2da44c88b7916ee10ac1e99438806f16642ca859316962d446ec8b4e802b34fc01b80a10b320054220845d08ce36b46e683950106108c45188031066039ca6a8d511a1e07cc98895072e4a047c034800c81cf110422e8dad0846228c41984671b9a34fc2cc85930786039c5b48ce702464c446a840e788ba02842ff80e7079a121c284801d0daa16fa073c45d01ce0f3c1d780a10bfe16542cb85931a022a7c5a686d50b7e088a1e1c0a10b2a165c2b983c3093e33b4b7c8db5098a36ea1e1c5990b2a2d9c0c08d84802b02842ff8d3f11425e8c0098015008a36ecbaf8db50daa070cb5b95351b5a29041e197b12f2e29da1e1c0a10b32164c2c88cd10f0e11346e64159814234fc0d081591142004c0228dbb2ebe36d4bdc953482b302842ff85990b2a) (ReplayFast.packedGroup 6 0x5a222dad64d0d79115622a90ee85f3007417c45a78b6a169a383c0cb035a49a413f46e187c626d48d48a1286d31db41b440bd817a148a35ecbe506aa2f4a34bccfb19ce5384649463799260c6c61b42218b8a18da0dfc357044103fe07f8936809706fc025466d8e3232ca333c63500e9050601081408c1b22fc4db43418d7a18320e0c1c10681194e1068a488b1311042c44651807e48a21e8c3a10e0d0c2e09e830a868306d41a041e583ca0f42326cee104663cfa323c42b0911191685990972b6e3e3231bc5d30dae3532188c989062203b22b3c65d0ace3d7c9d545f1a64e52422eec533252d17262b096268b73028c77743218642090a2dbd377187d0ef60d083bc8b6717c42f6917c8b6358445f142e5840e0b922ccc65d0f25165e07f9657126e47d422484070086228439e444981fe595c8fa809907c624dc4cb84490b2e16647008e050b62136c7a045b1b042456a2d7d0ab09b63c2a2ccc0ff2a26595c03e91f5013211246cc8997126e165c850912f0116412c75d85991e5200f402190cf107641cc37085af0b620adc11991371542514ca9a45b1a3225ada2d7d26105de47dc15a8a6310511666794803d224e562c40891c9044a08cc1249013226e098c9bd459781fe02642ca8f0b05b2424a224c0ff126e595c2248f0b007a17b48fa809907c6022c03e89971d9603b42cc82d91c02165c8fb459981fe24dc847844981fe595c8fa808b00fa265c22480ed0b2a17b41f18e010b2e47dc01e8f1e8b2f22e4414882d239223ec332904713520d6c862444981fe595c8fa809907c6022c03e8937132e11242cb84451e62452c1bec59506f9112607f8997046611222cbc8b90bda58f485e8f1f208e0b3401e883b23ee41b4414883123924a444d482492b160cc4131911729ee4e0c501459585a6115e1668f10870708fc1c14375812e0982175ca7b1dae3602108c6d1042108563268651135d030ea02824080eb01c48fa846b298e18c4316801d0d7e01d418a872d0e660cbc1968a5b1bf226f44ea886b025e44ec10a872d0c6218b43ed837501861d744f79818842b1c4c53a902f0ec21e346db82148187030cbbf407580e20e9435f91f5298e18c431687db0ae248fc2dc8a5b050a04bc4ae81fd27a2095ca8e8a6d05de1e2c2d9876105d6115c03a45938ca609822c7ce5f1b5e3e9a2c6c71b003a46c402c802a8b03496c97991a888df1f4c33687c2838b11bc0e284708aef17042e687190e1115ce03880e52f3915062ff86d7036111769bd96b50d890ef64c480ec876f1d2c1488359067908860b0945483e3214430b848c822f0bf41104111a98e108c1db94c7008a00740a580730ae604443ce8089077a170408b96c082230edc0398045003a01c42b98a7f005653fc0a6814b025e100ca63860f03e211a40888d872dda150422e4111a47e0534193807107c6007414696c1044209dc4dd90d521ce43948318d03022115ce1db8573029a052c1938071298e1f6c25e857700e601c400e8099094a1b14b768581154e2df41a591328b0314ccb0f4577813232c22b9c3b7247e01c4a63828d094a09c4b60453788d2183a110c073029a086c13b8a7d0a66088222ec3e121d1108e8758f9b0466423a1dbc0710f8253542b9832d064e01148e185c508d60acc89d83b708825c3429b845d08d204bc21145378ae601148e185c1064e4afca6a832d0b8a11ac159913b298e0cb41b693670a6e301c605898f17d915ce7cd94c7211e08cc87542bf9e223c2416982bf1ef515c60aa801d094e010c539456f9e223e1451b83f117a9155e1d084768a930a0412b84a48a6701cc03b8a328a631ac4955887c8a5f28044c08b428a2f1f7463240e781ce1bec781451589ba25943b78abe8a132fa45f78beb161e105c2ab914c89ff45d40f090e922c63ef48bb86cb23fa245c419927b076637ba276c7d70f0e16ba26ad717080e5e5a22ad0ed0ed643a20c1c8012522060c22a8aac89a3076c60844c184a20a3225ac4b5044a3dfc7d38fc311ba3b8225acfef201a3bc446e902489671ca4559802680c718740318a96895b0a0c0f84439a2ea1db48bb4297a03a08947dd422b86aa2522106d16122e2134479d41c9803a05dc39c84ad039105de00e86bf1aa503b60768315052e2d8426a85a300e20c9c196832f16422c4459c88e902ee21d45ad885903de582425a8b0509662caa076c4d5052e2d842d18439167205dc5ad84c1041a2c8438a831b11d221d4438885924a252349108205160a41d412680ed211d083614b8b6109aa168c21c8b3902ee2d6c09e822b063a2c4410680ed0fce2d62115c29716c213542d18439167205dc5ad8071158613fc11544c1852e2d8426a85a308722ce40bb8b5b00e22b0c0ed87cd12fa2d5c34689f5169212d4590972b098213b41028b1112c22c1418e89a524a512d614b8b6116ae1a3426a8ac303b604dc38a831b11d224e425a8875045e570a276c26300e2135456181db052e2d843e68b5713ea2d2404c80d308722ce44be972b04e213045888961063a2d8c85884b5206e085c32c806b1c75130609e871d052e2d8434684d50b462ce40bb8b5b06d601c456187cd2f2a08345b18b2b01da099c3a5968510f221c445781cb09da367221cc4d5052e2d840388ac303b61f341408b05277e5bac739929a852f0a2414b8b490872)) (q (ReplayFast.packedGroup 6 0x1426d8021041e3e02010c08b01ce00fc40b8125020a001426784db074200842588fc50462089c8558a57204d008604580e7007e205c09281050016001426d80211066200c13d826f1c3e07fa13dd6b70a3a136c1378e1f041e37fc7db8fc9074217ac222974f239a21fcad7891e84df0e8472a8aaf0462089c8559029043f0b9c503408b81ce00fc40b8125020a002c00284db1066200c41f83a104de022c1078aae8117387c04581ff8742083c738854327a5022e70f953503fe010c13d8057142200ac967808b043e098c1078fb7123a3dca13dd53500865adc0ff871b28a2016489c802b13a229fc8af426f902e00142678833041e3ee2073c833102e0014272820f1f8501e607489ea80c3114c9e9402189c20012004c12f01ce48fc03c85f70b860084021800929e601c41468aa128ea00b492190bd00c201c401080b500920a34131804304b2007404781df0a52276c1008d6d02da119c74e40798042010c0388259051a01e4508846b2c02282a03cc071051a0186010807129e6002401680b502f6010c12c801d00e618ec0ef86c90f0a29f403c810504f60184325922480c31f14b1e9617217a1edc16c829f223d00b64cb84490f89008603880e729e6002491b91ed052e018423580211c2e006c00e826f13a626bc01685510b221f4c65d871684df47b41468165003a1544137429780e210143ae8f3523ea5664c0c40e780e20264a79801f01cd0186004807129e648dc0308f3523ea10eca3a8a2e84df5bac2c8406180c253cc00491ed246e174c6cd8f9900e2007413781c7005a0894371932312c21642030d4f300123e6491b8071003a0a5c99186e31236192c0304297a9e600248f692372e564e0ca3a843715ca53cc8f683271a2e04f4900859084df01dc4a98a7c80c30894016c0991ff5004e1c4826e801300240098aa100e2019c3108cd719b22bec0308ccf28ea4e0c05c972b239e30c2004c0090e6600b415c82970012004c55094f300e21c0c159801d042647d453942b38b222a2c8a1911b1f7a0f94700402d852e00240098aa100e20074a7986210e660db4159892b1336088436a80e101da1644545802d0c32175418c8c3285670284076802d02463b8422b8f0a852f0024399829721550026004832d05de00260098aa100e2019c31082b5001251d439b8bfd17fe2b545c2868f056500265fb8aa129e644ec0048dd7199d0ad60098aa129e601c40338621056a44ec0048dd719ae33640308afa856b2ff45ff806115a90ace06884d080c3034c34684d0805b2ff45ff8ad517f2506ca368bf728ea2e12009c013008601841de4013866e352c03b802d1336004c038801d29e618843e982b30bee0f3c38180a12dc614d43ad87590a9e0ad2159c7d30e760f0438e89b105de0acc25a40e79e6a2484b5680e70fa61c6439d4337862a01dc01642b5856a14b4357402d893a5cac4cd802d002653cc19b8f0b1dc23c7c19687331e760acc7a1872307023c0219bd72b29e60cdc35c90971ff219142fb85c721565b8c74b8c288d730cdc2e38164866f5cac4cd804300260044a79807100ce1ae40b2832d0e660cbc39a872d04e609d415987c322760ef419b87668d73425c7c685af1b120b6484745c7ae56266ca6389070b8e1ccc2fb8d4b2c0209fa2e3c01300e2019c322832d065e0acc89d8766893b531c991898d064e17dc7c14297893a0a5c7dd800f0086089479d8ec1203a0b4c6bf86132706413cb56826324ee45ba24ed4c722320f8c7dd9563111220cc24e90e6852f01ec02b82968b6307542a68b088a4f058c05394af102a20643ca88cb0a4d09b69288cdd04d915c60ef808f25a63ffc19685708b332844679458d832e08022bec5d30556095a29cd32318c90c2e18594c0876b05843a583b489531e0c4c696a08763179c1d844958ada234a218c7af0a690d1652e887c828f0d8c0a342eb846e08bc17d42e59f82380488f42d19ce60bac54541ab83a6029c2cc419da55a37849b241478f92051ca3440ab849e12a2043c8a70d71018e055809b00e260d457781df010e32840ce8c6f0356329c03680f5100a229c96980c7018231f45528c89051a373c074806328e906aec1a819d18de01c4577806d0156097c3ed80871942023c04d81df003a4b4c06380c1050a14a463e8b9d01ea201445393df19121a6c94c96f5009235b44fd8e2c833b021c0559835003a02240ce825f1a36171a0ced83504262f8c070873682cf028490886910a71021ec1a808717c6077c19692d30ae1021e0b6808f03be60d415c8087112227ea043c2b902da077cc1a819d0afa324c65486ef0356021c4328166835760d40478c4703be06aca108c2683570ae4178829106324254a72905a82cf60d40478c4702da077c0ce857d19521d2c64986ef0a8a0ae40388aef062a0c9c0438c2710ae0edc48181ab0eee4a943cb8799194e0a141728b9c810f023c05581df306a0c541938c270b62326c09f8df1010e0544021858c81771244c0c40abb06a02ac5f1832d094d02ae1a280a10f7660d464983450342161463e80bb092a0bcc15c81671d4202ac21882d0892b06842c28f110142125416f84e51f2d125624a816721e90d16c1a8c9305721eec0b681df27fe4c246318f11253e044478d96b72aa2218c51b410f8196043c1a246bd8d1e211448492850706) (q (ReplayFast.packedGroup 6 0x218443c880d103a058481d81d9151e2a4c0278cfd0e964ef49bb828f0706062408382ed0dca430432c833687072dc40f58c5d247e324c0778afd301221c4430804f19fa4ddc147874b207607641c18a5121810e0e04d8b7103d6317491f8c9301de60244388861009e33f41c193bc866f1f3ca5b939301ea03340678249239650ca188d2f3186d013e91f8c9301de07ac62e8afd16e26024438886110f220740b0903b0fa61c0c02780650e0605843418a9b0e860e1c19e404fa95e1514bbe804e84330a3c4a541eb83d603bc91f801d043202e4188832d0bba518c18bc763254d0c46077923f15fa07ac10c80b9011e2dc464981d9003a302c1ae935110f2203418880d319ce0c5c43e806526b22eac2458cf512c210540ce8cfc862f07ac57e923f01de086405c831101a6339c11e8cef192607640478b7118160d749a8887510b20ad461b8317291a0c8610281208623324c0ec80ef011e2dc4605835d26a221e4457880d10ea216407c82b5186e0c5c5d5869719ce36741df836d045e523467742b580ce0c9c0aa4219811e2dc46498afd03b21a3c10c8c0b06ba4d44413887910e2203492888d1045e24c210ccc930f9e023c5b88afd065a175c67e8c4d255a4e4c43b809b0d7907ae65f80ef247e324c3e78afd03b2086431489f500da02e46738121040a294c18e831b1816602c61b417d9a821cec1e0846f25ad03be91f807115fe0ad45b981d3192a0c44606835d063a0dfc43c88e7025e33ec07785b119ed03be097807115fe0ad45b981d301de32541888c0d06ba0c741bf8879101a0c8467d87d112d601949ac88d1017103be0388aff056a2dcc0e98c95062230341ae831d06fe21e440e83bd19fe03bc0f583dc81df0ef467f807115fe01b466082b516e6074c64a8311181a0d7418e837f10f222bc438836b003a33ec1ef85450a9a158c67b80650eb21fdc1fb809b02fa03bc0f68683066e1e24674860b07590fde0388aff056a2dcc0e98c95062230341ae831d06fe21e44069491278633a49ac80b887bf325467d8311081a30321decc950622303418e83bd025e369c67d43bd856a2dcc2a2856526ce33ea188c3bd025e33ec15a8b7306224e7c67f4311865a0c421eec2b516e601c457f93670aea505c2a28cf72e7e01921e7c07101b10ad6038983519f648fc15a8c94877b48fc64a43bb818e50421c3c28f05d90cde3e9807115fe034c19b847f0d0e345c3e18c390e3604dc6784337877e13bc1b68cf0866b1f242b08334856b2bfc15a81992446369c03388790a8a203437981a086432bfc93f8ce8862301c438185d702850ad618a86d285271e543cf86b484f7007c45f84a884df2c6c58a8547163105ce120811081331c8cc23404b94660d3200fc099003e22fc02594d726cd054617e8a2281334dd4025c8bf013209bc13d8071062a315400f825b136a012c146826329ae06844c4803302a2190c9bc865708821a0c22f8823091205ccb408b53166e2d2c50089b282e705cc14995070ffa472448e83f685270f7c720415184de007c0388099136a09ec14b404b80e20264137801f136a0e24140804b02a1026604c807104de0a4a04cc5fb056a09bc03880990776007a15ac27b28310ace7da8235229d0a5eb55916c84df261c12f825b051219ec33c8071013209bc0a5814d1b2e0a5c1de83112c32464414fc32d04810a5e33d89870cf2164213dc6bf00e21ccc1494269984e1c5464d423d8e3650fa0d3c50b17b9059e94d88e51016076c93f82371add050e08a83c1153104563e981432d5a475438c81150e75050eb75801d051a19bc33f8f5b0efa132a06cc6d30286036405088bb034d050e05086f881b3007402481670142050c35d80d88287050cbb64167803a261c0b341438ce619a42644121849a41d2032d23f18ee01946578a6900e22bec03681d9025e335c3e88143050a336431489f5199e51d41df93c50a1e334c134838714a621d41028895106a5cac1fd823d186204846c442698e360c5418e869917f203b4bca939f19b5050e0328caf00da02e42ef80d111a2143c4d6826919a60c54bec8c3080cb019491f8c7680cb0dec038829f00ca0c9c38e812f2e565c9c14681c7151a09e42a782d10eb2345a032c29f06f601c457d8c3100ca1f4c0978cd7244621d443c885911ce0a5c13d84bd19b20a3494d88bf20ea050c2a296e9049a334c5fc960918a509ee14f80650fa604bc66b922310f220340388afb03b20dec66782b329222a34033809b0a8a273c2a78759117e1e3a032c12f19b6335c032806704f5019666b807115f6076414f8cdb0f960e1c43c880d11ce0acc25e8cd925361d54168809b00ca09ea159cafb24fe333a14bcc31040a0a5a14fc31d06362fe4618980b0e3a341c62988bf06420a3c66d821309e203b214bd1a9291a0db4669427b80e22bec0ec939f01da077c04782132f7250846298bf919a6215461840278e5e009a137c6bf0cf64de433d86c1050a09bc18f8679130e0a249ba82ff1aaa50643218e5b060a086c12f827b242e00642c4427b8052284c84f941884df0a244c3867b0cf20a14137832728320f746ac8643142639d2137c285064e016ca0c41f18272047202dc21b00b607c20ffc8512352440c073c97523d5022e3ef859c80c317cc988823b1062002c4008060804320cc01f88170536) (ReplayFast.packedGroup 6 0x7c130923f051a5bb46c3834903320a7a028c17f00a2531c0b9820704fa5b5429681650296007c08894c70f8235e414493752dda141c1a482611b0e0cb405e427d803e0444a638ae529824e0416a8979063e170414496ed0692264c1304207861633ca0b9d4c702e6007c0b2976d0a82376a0b9c17302220114a638cf31e163e3481b94c100ae0b5401e82d9060e01ec355828b02a6077c45f84a52162165c220909082e70114a63831514f2530402b82d506125c9c03d405182fe531c0288a7904b609f4bb682d480a305fca6387c100a23e347708fb31f7e3eec1f581731ec6081c1968337864e068c7dc84c5133a260a103c0511f1a05cc7b18ee10a5a0cb4a638fbf0f823ecc7dd8f7f132a3ee400f8111003a081c2ff94d50daa29dc66f89c900e220e414689592a461522103cfbb1f823efc7e18f2b15321db42f18207171505ce00f8045298e09f4a60938100ae0b5422e897905fa0c7c3fd82590dda5bb43f1834b02e5014608894c700a20b642968f0b06233f84049c2fd298101460888045298e0144049827d04b65db2049c01d19e63f8400f89591af209640a689a703020ab408281070056015404982eda10208a47f7409394ce024c2be8312855b08ec2f382ac80a3044402294c70f820b547f0803d05da33cc8109145003e014430491792daa17b48fb8829106220bc3f4929110da0c441f18071078e260c909828d12b211e48b284e904b20dec1c483ef137654d4762917b03020da2188c07100f60534146805504b20c8c0498ec50dee4202176c22902ca3fe216ad4c100e2128c146417f9f4e05fc82382d5223a08d41198d051c6a425c138832729810b761bd869c85ab01d48908fa705ba425c16a817f208e096c12c90c505da447a16ec01f223e0b7403a912102fe411c7d38259218a0bb674f858f0eda1bc42de86cb26ba445c220923718be47b216ec07522423e9c16f8f1e82ff0b740bf911f117e007c84b8fa7044a08cc80685cf22390b767d3817f223e007c84b86bf05d9092e366884d10964f2a0bfcfa7049638d40bf8231212d05fe78f817f223a092c71a82351f4d05fe18a82dd0c7e3e9c2f6862100ea448416f83b3105220bc41691c910da23ec12390c50eda5d3420083650d1e05fc49c424b9f4e3c7c01e82dd0c7e17b486282d923ee20a441891c92522092c005831100ea07f4a7e431185ba3e9c01e85ed218a0b648fb88292392537c74f863f048e098c68282f59e96284216ec33105ba0bd41888337222e0bbc93343379f4e44844928f1e86233c7c17a912105ba0cc4188911724ce0c7ca7b43119f4e0ecc41788f523f6431217ac2dd066201d436b82f5212e0b9cac08d0485eb3e9c03a82ed8466447216ed06d0666431215fc0812866567a136c4e505b909ae9a288ad2535099e1268d2a82fb1f4c0be41fdb08e026489084dd1e3d07ae7068f9483c3278c0f041e381a209ac10b826d10e106ee07491b880eb01c439985f7037601d40aa8d4b074a010c508846b13b6296cb9581e903c61b0c368801d0e6617dc394862d087a0ba428140758e6617dc03a81550c222a84333834280eb06ec39985f702aa07ac03a898c83d71ccc0aa94c703d6403480e90151ff23d8c77883e506f907ae3998155040a06ec03887330bee531c52d91f503d6199c4d18009205e096c91f8bc7051907ae6a5848c8377007439985f702aa01cc203862f0c6a1cbc39481c7001207ac29c981103765f5c54e89cb0966160c236871312ed07ae39981550c6a002422081c7080a101c1d28d4b00e248fc39486350c5e0f8c00e85f7051a22fca3a81eb04ce07f413f42678e6617dc1a080e50daa1b5c37e8d3704823c4415f82611e1e218c04d8cf883d71bec072858283ab17b4712419ba0fa413c8b0916f21ce1b3c7dd418f83b2075456441778506050a0adc15b07c618c452d415b82ee03c600e86911345013e02780d901e248fc6498afd03d6317467e826710e2218443c880d10ea21643a58e85009e03bc3e781d906d60cb40ef818f1f0e30dc67781370e2a0bd4343868f0172056c0d98707040a18dca46415b84ce21e440681d9035a347446780f881e348fc6498afd03d6317467e826710e6240c438886110f22034742804f03b203bc60581df01e2063c61b83b728ae056c67a819b0a8a15ecb2d8064831f4bcc09e8327051e4adca4e8067295103c602781df181607ac62e923f15fa324c04d80f1284230da078c26710e2218443c880d03b20edc42a81ad19de03c40c4c0672f71047e2bd8398809f07ac62e923f192603bc5b8980910e221840278c0b023e0bb467e411f81de2bf491f8c9303d631745b8903b301221c4430804f1816047c0538065031230dc36d8b7115fa03bc91f81eb18ba40ec027811f014e019434187d3003a324cc04887910e2218443b89091816062461b809d115e05845478a93067a48743a1879f0e9a1d4467a89cb128a182c1e98ce7175e4e3414985e1286d06260b083b728ae33f467a86830af20c4208fcc0b19266024438886110f220740b08afd03b2063c2a282ed19fa047c61b81bf06221e7c32b93aa823f60244388861181621e440e816103b2062408f880d151e2a4c979828f067a0cec3a8833686231f4c0df87430f1d0bb60b09377076e0a3c188404fa47e324c07781eb18ba2bf45b8980910e2))))) (q (q (q (ReplayFast.packedGroup 6 0xc6770826301f601c47cd852d059e011c7c6400ba98e098c07d800b00e200c401e80470a5900f60548fe08063531c005803100be3f847f9803d298e007c17b85ed23ee20c494896d50f82040408b800502f603244d3846901fd045e13180fb09ba3fac2ff82e70dae32b4072895b0e56160a080c03d298e007c17b85ed23ee20c494896d505da041c14d810109ba3faca8089a701930604088405f8f8201c400f8045298e098c07d827104ee015c0238a7d1a4e05340a586c90e16017c0648f411df649dc29b8e628193011413180fb00ae1f04038827714fa1c2c6938047298e007c0648101020a041c08484b720f5040601e94fd0762204c8bc882f138d0326022826301f6015c3e0807104ee29f4385814d1a4e011c138801f13c6066c26e84c522d2459c826950124ee3afa02fd16b22e63cf483f8107076213144f191628063002c038801f008a531c13180fb00623f8479f8f4104e209dc02b80470bce3bec53e814d02963c04364852d24ee398c30784ad08823cc40888771106d00c60058071298e098c07d803100be0b7c89d80471fd5017e005801f006216cc01e85450f8201c4022826301f6017c13b8057008e29f4693814d23ee1c2c418929103c253f4064810721050326948803d29fa060c08281071d1229fc015405f8016007c01885b3298e0bdc7f584e30ed600f48fb882f11ea16ea018c03d001601c400f94c704c603ec0548111030a00c4173804705ee5b542f6877109ae47dc200883106624a445519550808f045c4da4031803e0ab4022826301f60414083810902920bb483d8a7d00ae1b5425d400ba98e098c679827100620a6402f9501008e020400580a985b20442005c03d001608cc8bc905322da17b431f84d723ee20a441891c925226144124400b807a40dc85890af215618fc2f684d723ee0ec4414800b2f8d02063268f0a80bf531c67982990f59011e8b98233215900c6a63873c80330554007817f0032020402f8fb9008e37f400f8fc100ea3f0c7cd876d0e6e17a47dd87b90061020602f8fb9008e01d47e1801f1f823b8426a8e6f1f3606045b5876d1f6a070c7de87910342138c5ba405f808e01d400f8fc109223f0c6fe81011f35013603a8736808f37f40198263283209c47b8804700be01347dc82b90a5a496c6158151088211a42308fbd07b23ed202fcf7103ee007c7e08ee11cde567c040883d100201347dc839702121fc403480a903023e6a026c2b9140e14b2023d41904e23dc40fb8dfd003e3f04770803304c6011c737959f010220f4948804d1f72032402f810715023dfa02fc8012522017c3f840c9a8320e4c1ca8fb31f6a496c0e18f7f147a0a6a02fce6f00d204946c68a3d03863ed2026d291072e04243f88001098a0a5a023cf71003e3f047df85e1008e11a42308fbd1f6a24748e488f914aa476a023c0471f7e506414b88a11f3637f4770801f1f8217840198fc30202017c3b6893b00610066019800f02fe0134037941904e2098c141801880df37a411a8f3e8033006400f80bf0c7e17b4a0c806f0192394409691f710524724321824706660cc470c82fd1a2904b616c8e2c8193007c05f823522f6032416c90ea819317fc2f691f724ee20a471091c9123a465415940bfa6c245e2037c3b3105a23ec41892911052472416f863f24ee0924710800b00fa011c32192790882032414b817b09ba04b2026c01f001e098c0bf80750b6602fc0089241050a0d1cb529475009a008c0b882271ca20b7c489955d00de39020b8d02505be244c93b90171cfa01be046864b02e10136008803304b2397439b91f7105e20b447a88fb036a089c0269025202a39f426e806f12e106d67288ddf09ba25c45b5844123b239020b8c461087502fe309827904e217e413180fb050a26341a38735135e186c3b180bf00ea44ec07d85f90c2626bc3898735003e00cc0b881b51c3239445228e48836b44ec0b885b3006647dc4189291105247240da908520fa420c81992150c7e002c12441b5a27605c42d9803323ee20c49488829239206d482a90ef089645f20dac1070702485436c820c82e316cc77d8f411e8618fc780824b1e2102fe17e83c51af9017e17882fd24523dfa028d05304523f7200dd311040645e200cd053046a384a008cde91dc2089c778400f82fe014400d8155001e0044a0c863502c90046007815500224a7c95782fd1afe006410a87e504ad0046bbc8411001f05540089419001e1704193821c801f05540089419003e470c00796b50436487cbb6869c8023017c008971480bf00740aa821504ae37e40b2401b80a205fc00d805f00ea1e0a02fd6a10f064dec957885100be05c40da80bf2f12423a0dacd5d216105c62fc86bf04f502fe05e82ef0e6e00cc2f480bf1bd2384c6fe863f1216092c4178e1911ea24b460040bf817a0bbc39b8033017e040449697d682033b847dc8abb1f7502fe2f491f7046220bc785903711ea18fc12591fb20ba05c485440bd9f86394411890b2803701440bf801b003e098402381650bf218d48e140319dc200c47bf401b803e506442880bd05fa55bc10e801b0b82173452b82b712aa05cc13081010f4e51dc1a681b502a202fc23481e7051a4eec49d83e109fd054620891e0820305cc17e8617003e05443628101051905ce17e83890716288a05ec0710c86) (ReplayFast.packedGroup 6 0xa2c7b8803f0882265c3e2403f83a23f0431f817f007e1aac05886608017002c7df90eb00de0b6479f406f801607448bc800100de414c3558fbf008242441308441017e2202037c00b1f7e096401640618b363dfa02ac01b002237f2018c03108a9008604d841880170a14010802d0016188402a800107420bd47f0405580160084310806e8067010c1f196f11425002e3108021000208a41d0805500660b6459a800b1062427c526888707c63bdc26d96d480670bd4801400b800200841d086211426015404981d100161aac10780331055015600083a1004208d431081d100161aaca0c864310a22cd45098e3d1056180c019c7eb0c5500b60088000804300b40138621003637f403081d100163e6c770818100025f7c13683f5304608bc7e188891ec61e0c24180211f72087c296402d805a00041f18621074255ec52695c0805b3b840008fbb006637f403082591ee218fc0e8828b003a1aac1d095c70cc2136c220802d084e0b240bd8197032a222402a881715221e12019c0010c42019c019806104b23dc431f81d10d560e8433084410f8a02fe04687db1d6101860e88fc1000218840e882f700220e843108061050a0bd2030c1d126c10046013801b050a07441d08011283202fc037885108a6284c70082d90c850046008812900ea07440138061037a3d02030c45300c1004609483a100360a140e880270406114cadb83e910a20042101d14710a24902094c0750742006c14281d11ca25f94030914910a20822030c7371c01006e33381d1004e018400d8fc11dc23eec094800108a6136c3bd8889102e200c0a1c9bf1f3504a67dd812507d604a200dc1d100c2050c142801b1e8245bc00082f707e2136ca6082fd140a420a00dc01b0223009c2298000812718049c08604803701840a1828500363cec04982070001024e188852c80370744030800b028629c4142801b0a5a0b6404996c08037009c00d88311002080c7928181022205fc103c3f11c01080eabb823a80c307440138fbf22f23cfc87582d903020184000400b8bce002a0a1c1d119e62b94bb641298f823eca07dd59f1ee100f62288000804f3a3c7378001004e3b0476283f10251009e01e8e6f12f61b9401381d11d8e1aac00083a10b1e39bc74792050eda05ac06c882d0c7a18fc26f853b11f63acc7418ec30cc6110462f40d9a40a05ac41785bd07d9009e0388a2f0286009c07d8dde804f00047378e631d82009c75783e509b6281474481430dae0e8406c8e8b0e660b9c20489a71a6a05f6038846a81b3050c737823301b1050e0008e6f1d82009c75783e51cc606f476440fb9cde019c1188e210e663a2a013ce6f02863a2c01382311bbd009e0a18e8b1cde009c1198ec4804f050c7458ec104c603ec73780010c223774004848b0d4e110421680271d9213647c9414382861ccc19391a9134d050e76080011cde17cc1d0858f1d92136419683271cc62794777839f1d7e068c74441299cc6136c69940d980ea3b12023c07106f633240948bf302862d4c04780d9108e333402393ae828733241ae93af0abe03ba094c01d06f60cb40a18cb504062d4c0be83530dbe313c09489de82fb33249d785450aca3334381817c84073324038808f01b2077c6278ccd1f0e0d5466287e701dd050e664807102862d4c04780d9189e08ac6664143865a01c41bd817b146a1b7c381814283f3029ca0341e783a6076459b41d18d7e081c0f381f90d3612340dc947530ca19e445f867b0512080c0e886c104b6261c25591911efa00a46aa894121d1081e00f8cf28407079c1f19379142507e600f81f90d7e1e0a0fcc60d0cf622fc33c81e70516007c35f898704be0a2450991f526ea357c2ed8d5483cf4dd435f8987117e19ac33a801f03fe19ec33c82d10b221bfa0f0c2bb1e160b641618f78809f01c402741c3890a273a0c8c731003e00740c880e508c6187c13884a480b751d402d41b583be2a241ed419b874200020c1c4c509863d0a0b8cf330e463c9a0b5c76d03a905467e184e51dc104b61128e0e824b18547dd4119ac2e566479e41179f363b847e08f711f861db431f84e50cbd044e1d092610bd6179403a9178820f15a408641018a464c2475140c984823c42054c55f00c9017eb3c86b0808f15740774045974e325a01ec0751d9100c653584388033105c293400f8cba45d2005c5e11f81001e08382be8003003c13180fb02fe00640058007006209c413b8f7100ae1f04022807b1a4e3eec1f194c71f7e3ecc3018ee11f3600f40238fb909d6131475488c311921fa440b80010791011e789873d14ee1f4c632403d80ae1f040228d2700e2531c7df8fb30c060e4c00f8047029a29f47e08f7f0e16178431f8107066607e4aba86c7093e3ee2018c17f001e006400394c700163b846798f6300620cb4a638cf302963efc3e08fb31f763d8c7bf89951f7201c400f8a7900ce32c4097971b065e00f453e91c704e60c0c1308bc515a22f4c04d8754807b3eec7cd8fc1023254d47e18f2b15321db428a816a8063002ca63832d1f7e1f047d98fbb07d60cdc7704007a98e002c0188cf31f7600c47708045298e1f0439b852d0bfe1b5c7df8fb307d6007c7b182b9029a001c0a487212c49001e7cd8fc104c6041408d81131f7209cc4c184c51ee2224c31f8817107e001c1238357024d)) (q (ReplayFast.packedGroup 6 0x17bc00286f5122a221c1d58441001253347df40ff800a392c004917280e3001434e8277003e4fa408180ff037a295c381873303f62ac42e5861d0eb201c491882ac80fb076403e41e38d1e078a156d1b905fe14b42844191825231246ce8c40803b0074594407180e20642019c0710065063e038818e8117007404542a7803a177214fc01d062d04560388114815701c40554221803a088214dc0710dc10a66038852e852f00742ce428d803a14ca145c07109810a2600e8784850f01c42524159803a0562142c01d0aa10a0e00e879c84fb0074218427b80e22d72136c01d1471095e0388b26849701c43244249803a14f2123c071073508c603896e481c70074071422b803a3382113c01d0a09089603890de843f01c4815421d803a1ada10dc0710d09085603891f4841f00744ab420d80e2260200bc01d002d082600e87d8840f00743bc4203803a1c2a100c01d0d2507ae00e869083cf007432041d5803a182a0e2c01d0b7d06f60388d98832f007429f4195803a14a20c3c07112a105ae038894c82b701c456b415380e22b420a8c07115b5050e0388ad2825b01c456c402b803a00aa094c07115bd04660388acc822f01c457340fd80e22b8a06cc07115f102fe0388ac4817b01c457440af80e22bc2049c071157902360388adc810301c4560407d80e22b1a037c07115d5017e0388aee80ab01c4579405180e22bb2025c0750e7d01266fa8075009238a40968e028093389c0f540478eba13f42028ddd00b201c400f94c72b1211ac39a8667001211c424089ee806b01c401a404187224b243bd403f88da41ac23b403d83b6079cc1a8c6e807304bc91f804718e100d60e88a2e8063076402f402d803a010c12c804a80370374032401180e200146a58d4104fe28ba005c07108d605fc220800500161b5cae380110036007c3998d5714ae3ebc180832306260eac146833110fe098c12691c9005a3f04bb28f70805b0bdcbb28050803700440bf800b2b8e110403a8ae107562224419801b1e163e34011cb35211d006e005844102fe004400d80751dc2571c57083ab111233cc4018817088228440a180268037362411982d300ea3cfa008c01100161b5c038846b23ea1104002825d003635141d28d4b00460adc3698a2f2b2a0934a3189070f4e1ecc52c930b04fe28440e24023a3d61c9c03a817f1426380416980808037002c038846b00350046005807108d6004400dc3271aad0046a9a813f2c8a1b5c038800502a60e940f4828d26b20a1c15b876528c5002e0bf809900e211ac0bf8441000a002c4cd801106da4acc00d8a6d1b1202c47dc8fc32d363b8200dc32d08390046002817f1b6629343ae926107a26064442888311ea23ec00882b914da0c9c0d140119b123f0c7e089711f35002e03880670e7a0c540058a13065e2bdc00280ef1e9a31a43278cb88017110439e801f062a05fc526847108ee603c2a2865300160fc4197812f201d002e79f917b2b6e3efa002c0110016006c0028ee104b200fa008c00b003600c400280010742112439b844101323622005c01104b20a14018800107420744011800b1e8245f410181bc80170004018873704b2008c107882d11f6571c1d086ab064a002c01a8f111cba06f484f8a8480170a14018802d001645dc05e9153054e0c1404684651c2e26f201ac001041e20b447d882f11ea0e840e8803124c21aac3b6974d01b2371433186390c7e139407e904d1af6585a011c0310e6e0004ae380230016074414586ab1f863f047cd8dfd022e1db40ad96f280470a2400081d100620014005828b0d5600e472e801104b2008c6fe8035022e05440ad806d121d008e0088259007239740e89241057200c400086ab0082008c153863f02d500e614280310016184c3a0821c800b002c03a817b00020e8439b8039041e20c4948803d1e8607f4002403d80021cdc01c820f10624a440bd8049007a5d8478840498002074439b8039041e20c4948817b2ec23d0201ec00103a2004439b8039041e20b447d882f11ea0e8493095c7016a031c01686ab02d61db406c86391b8a198c27281191e7100e60e880390e6e000400580491f863f047cd81510eda303a008c00100160744013807500223f0c7e08f9b04da3b8201cc00b00ea0ae417780012b8e0e840e8926102f61aac0fe8039007a439c7dd916f01b245c201cc17b00020e840e89261007209640fe95c7005a0a2c35580551bfa3ef408b814d07c6080202ac17b0002083c702883107c64a44002802d05163cf42c68de8807b000447b83f31c0a3b8201cc0010022015477088f71f7500b60168000806301d4005402d807200c4020802d03a21aac7888f410ee2225c2698f3a807300c4016800b2b420b6439b85950e66423a018c02d0a8a07443558fc114aa571c77084e1112d00b60e88001089e3f040e88001089e43b42a2837907421104016800b050a01d48be84df05b638141f18203149a112434f92fc805b009c01e8027003600e40058075006200b47e14039807200bc6fe403183a215140058075006201f4037880311120f9c000407d805a061a037c06f03a2098414280272a0e02bc03e80bf066200b47cd8367012502fe0e886ab1042095c7da91510c720752049c02703a21aac41788fd2ee2480c7e0406f809a002a01fc00b0036010c0e88aa1298e) (q (ReplayFast.packedGroup 6 0x5fc87384db1e21005e91f8016804b036c02840178df61c0400b81b10131005e91f87010efe1f4c38181a9025e1c0c3bf8ab102aa019c3e987c30e3600940508bcd1396151400c807d1662142c00b8b0d028606342bc83a3014e169a00bc017003100963bf87d30f861c6455889cb0df61c043818a6103c10066380870301421f4c91f804b0032009407280bf035219f2072c04b0fa60094381923f1562272c5e0908e817f06a40f540258e0600d402587d3027e48fc37d870101ca06c407780b90142009405f812f00fa013c13d87cd277e240205fc025247e1bec38081b101de071405080bf167a2d9412381d925ca1f3c1c297f716e221e4457935f268a113403240258df61c040d880ef01ca02e491f80a1004a02fc59e81d90f9e4f940978b70804b48fc37d870101ca06c407780b90e06071401a801901420d7433e80bd190600940c0804e804b02f4497802500ca06fc6484019809648fc37d87010e0602843e98b1502b62f7400c8353179606a40e281b1006a300c077878f0a8a0684497802500ca30240dfcaab03f106a64e587c311e609540f341a19816056c07281b1017203bc0c0c9b91201006691f870317ba056c02587d30032002c60592e5027f15143c740f18df61c040d880f106e1006638180192f62302200cd23f0e062f740ad80a1162a1bec380851d027e06c4078935f0352019425f8019180504fe38180a1162a058c91f8bdd02b603bc9a98879103a04fca578065125e06045e5413f8a8a4d9a025c7030efe012c09f9367181506061a98161295e4d7c032413fa47e1c0c0258bdd01422c543ad8bcb06a61d64604815b0a9a4b92025c75b247e1c0c050804b03d619f2025d23f0142060403e804b10c221c443388e70eb204fc077804f26a202f46fb929a83031dfc9b3404ba47e1d643ad87430e0602840d081810095068633e8c431922068490e86db184906061bd80a10efe4d9c03e87590eb61d0c3818315064e0604077804f0f9a5a2c43c887111ce21840df8b15302630220dfc37b00fa06fc0f5c35106ba2cba0dfc7cd0b561f340df81a1186a153459141bf965e604c62d41a1837e515c5b741818e66068209fc1eb0341012e3d887d30095005e3fb831d0162028438181dd06f604fcb4281fb179a2c2c6a48b190b46002c3e987590f1e15e43fb83150302026c05083a30fa6066c33684750b26005a0c0c0a10e0604fc0ff820b11ca202c3fb8315042102c61bd8703027e5a1405081fb179a082c46f88cb259602c43a187590aa62f3a058c0a10e0604fcb42837b03f62f340ff820b11ca202c3fb83150dca168c00587d30f1e02c40c0821181ea0826033815481634b2c2af81ff0416238c45e96850fa20dec27380b10926029c5e78579074507fe04992cb02a507ee09f87f7062a5a1437d87010e0602840ee837b0fa61c6c0fd87c30d0e06c4b0695f90c4239a20fdc13f0416237c46587030142168c3a1875903f62c2c1378b19017652f20fdd2cb179e02eca1d413f8e021c0c05087d30a22142c0ff813f03f61ecc3ab81970402089c2bb8b0f062a60320ffc37b179a419458b41fb8e021f4c38d821d0f8624d435082dc83f3074c0fc40b3917e02ca0e8c8bf048500f60ec803c837b001434e41a983a25d4a0d0c1d12dd9064e6858142802b1c3c00a418b865a03ac18a81df2f6e4e14bdc89cf027a16142bd89e302e2023c0cd82f3077105c608081578336104a080c047033103ae18a81df07c6001419681010c421ccc193819b02ca055c4cd81a9008e4e14bdb97b9032603ac2438230820304040cd803303310406002869d306a002c1968315031606842a28bfb0c5243ac130828b04ea1eec0b681df2612066c1e7837702e204020c5c3e30336055c0bf8a3707e2344a0abc08f064e0cb40ef89c5055e05f49c24145852211ca005c00b006904261e18144801722fc005801f0f06007c081c07505dd01f61068a0100fa0a6206dc49300dd022e0e88108806b22fc06d80350bea07444c6800b0022007c6a0825b1e6a022c34e815704fd036e01a801103a2007c45f8c3b01b500d60c5801180221a0c2768102802301d400885fb03a2007c45f800b0951004600f8fd10fba0842005c1d1247e1a7401a801100ea007c7e892a70da648fc081868304b62f1c4cc829b00160d240148422806b004403a81030d0219c400f972b044200d40ff86a304110046081868104b6074400f818b131a00420c5c01f0e79045627b948e8213007c08a410383a2007c0818109117e3d8439e41098206007c337867f0fa60a5a081c01f04be129c03a801f1fa208ac2c882d1054902c60c581ad0831016e8d4805a8133039434e4061855e3684158404780ea011c39b8060808f040c3ae804730310186a63817f0206026400f9261000a002422095c7075621fc3f48d891f863b847dd80b11f66018408484e924263d8a030d4c702fe040c04c801f24c2001400484412b8e0eac43f87e91f863b847dd80b11f6604247b189831f7212e40308fc28213531c0bf899f26463dfc17886508207531c0bf8a6d000a002422080991b12531c0bf8099037a571c5368005001211043108fc31dc23eec16b8103020a042495082451f721b1ca6241bd800a002422094c71f05040e26c95c702061b94002800908820e846c483e3000a00240058d648207) (ReplayFast.packedGroup 6 0x19c0c08c2f00721f3406c8315065e0cb406a8c7317ea023c91194a118a23ffc0a2415d82ba15140e180d482bb0604617923f02b906062d1871d027a0c9c90084a318e6037c9d78e75054200a20bcc28102bb05746394177854e0a7ca31405da8ea06f2002c00500b905d600281908073001401c416f800a063a077c00501dd013e002804e82d300142da4165800a0a2a070c00501c1056600281cc829f001480d4149800a053a0a1c005166504fe0028b1c825700145cf411d800a322a057c005015d043e0028b4481ff001465340f3800a3122078c005194503960028c1c81bb001452540db800a293a05fc005193902ce0028caa816300140b2406185fa0182056c0051836197460c40a981a20334ace40a1865a1cf204cc5711ce9025600c89a48123158c1a2408b8b5e0002044c0cf01f10196232851280c7018c5a1405dab2a1a72020c44d1b1d00d6008873c801b50c41074009825e00144218c7d001a076c63f87cd001200d42d688df114e010463a868d1b3a57e41df862108210106006823d18f231f44218c7f0f9a076c01a85ad11c621640208b9300ca0cb41938021184604dc02e4065801a00240aa4035801a002463f884318fa00d463a80d300020e84209840b0c420efc9244035801a00d463e405d8e2a0c64b0482fb064230fa006c84318ce01b402e800500822e4c63f8c7d18ce210c00c8c810f92076c31489f501d631d4a3a800d01d2393494b81b480bb001463f8c6710860064154806d0c52164407f404184c606f201ac23d00b900360de8c7d18fe002463380671086076ca3a83bf25021444032400980ee0f8c63e8c7f0f9a0024033884303b628845128035074a022c00e8285032a041407680890b5646d4095893d11c6237c47080a3013a06b40d780cf01a62e4c460886124961fc400688ff1126228c04a809918f602442c880ed27fa0e8c032928b2fd2010204cc1db0f9a16ac472890911be232c38f93650f3e1d3c14994ad0c4a199204ac3732a7a1a24a564091812204748ef94a5051e16dc6404091892212bc0328c790a1613d448c9186811303b40548c7c806b01dc0398c7f00ce31f4421814b0112052c0a68c7d18fe1f34033884303b6288451280ed0122041401a80a114fa2e8c0b78c7b059630fc1d19813236a04ac49e8753014602740678d09067d0246048807718fe31f400e809514fa05240de409580ce210c0ba82cb025624f40698b93091631d2048cc7f18fa210c20a80990142007404a809114f90286076814b029a31f463f87cd00ce00d453e8ba302de31ec8378c3e806b03b463e8035108502660a5807700e6019c044c283019604ac2a28088811701dc039800918fe019c4218c7d03b60e946a581bd0002093c1d08409077e511c63a848b120e056407687cd1086105421a8c7b05961c7c49e87490ea62e4c64093fd187d017663c850b00c900d606580650abe04aa010c08b00422f740a1805d161a074c0028be500821a3406987cd0abe560c28583bf06da2f7a010c0990082050c0028be500ba2c345ee812f17c6157c13584150f9a034c01a800107420084238409980ba2c345ee812f17c6157c0028be500821a340a181d301a61f34ac183bf04d602645ec80a701e6009c03384110c4253bc356844502fd02660028be517ae01040a1805d161a074c00c8be70f8e27d2045c12f17c501065ed812f037a010402e8b0c80830014020947480bb60d402e40718cba155422c405d80ba2f5c044807100ba2f5c0ef82f917c6050c0028be50f9a151414480c1090a04e41418067021d01c602e816917ad01765f1814300e201b402e407181d60f8c0ef963514350176002814317c6092c02e8bdb17ca04540688b832e624a02020c14317ca02641df8be30f9a092c0208bdb01a61a340459582808300645f18be500e22f5c1e68bdf0f9a27045f3946111c62394460880b121201040d3807117ae0f345ef83bf17c6050c5f2824b09f24e640d78bbd056a03e2020c7a10e221c3435986b50bc21964020800081330efc5f18be5028602645ed801917ce15944fc91b51baa2f140338b83049a41d42c08154813317c46ce408b8abe2f72038cbe50c522f8c0a18be5077e1f34125806d14ca02b202ecbe300ba4ea40a1405d8f9200645f3405b80221f4cad8404b80221f4c4a28064807f001460c40198022006401f81c903a248fc0bb869c807f0cb400cc011003222fc059981a8033022c0088791033604bc2a28a9907820c541938253247e44ec0fe8d90802301d491f8010802f1f3c0f14011802e4d9c008800b0096005c38080a10fa61e3c3ac92a7003250643d69445141e00fc038401981e21a72008c1d50096004455881548023066c953832700b607543e9875b0e064a9c19389f300964a7c9c28701032e03c402e81cd061a07c400b80190e0602843e980110f1e3a3406e85a9069e11dc076404b8132012c04c86fb0e0206c42b9409983360014381807501322ac43e983270eb627cc0588703006a005c00c83e304020c3435480dd04ba131ca8c85d11e0e380481840b18032005c050870300ea026401a8faf0fa60c9c558875b13e61d640be8215065e3a340bc936702ca1aa4c0c80dd04ba131c53e951916623f6c0748193016208ea04cc7010df6005c3818709006a4fa2025c0751fa1005e00b80190336)))) (q (q (ReplayFast.packedGroup 6 0x1de09b836f00be322406980ff0d1a49fcbf58809100a2e7442c81ed0396093410c944c801b04bc0068021803232a2006c12f001a01e400b802100c5012e3e3865d0ada012a010c0ff0f8e08f4106804f10821bbc0918c4701ee3284010842b2f5900863b4817b01fe017c0048591279200845ce400d825e018c1968155065a01dc00681b907aa038a006c32d047a006465480ff00be09b4bc5875d30961cf41d286fd001a09f462381ab0011018e097806282831ac432e805515722d1a048c1db012104feb7b80a8815b2844056412d8cba14c2093d8150379049693b9048820b1a346ce9247236d03ee07581b681db1b94377873d01cb0cb400b40cf879a0172056c7ad0379004e1c5801281530ba48cc8016810b29b41778016809712544868929269d00aea0080708043093470e4017825e00ac0ad80950502008404285450056005c58a80190151005e015801700164e7c2b1854d181e012c60440a9833e0eec2174085802e0a0401092e5003200ac042808f128d024e953807507810216015852280b7026c3d6402b810a48fc010805b002e00640158151275e0d5404781528057016c00b802b247e00840ee927d11d621ec4d083150da60216042923f0042005c02d802b01264b940548b0303ba49f4475887b1342006458f88df1196016412695950dba2c64c0c8b1702ce0f5c2498b13077e430c290405b802e151c2ad855d010a002c0568b1f163203b43ac805a815b00640cf811f085d02a61318095a47e06f2042c0170abe021491f801703ae00ac93e817b00424ebc00c89b9043d021600b81d70056157c93e88eb10f60254042922300410216140972f0109025691f80a9062a008400b802b0abe05ec05692e5012a082455c40ad815a00640a840ad8042005c0eb802b0abe49f451388ea8153005c0eb802b0abe49f4475887b088202a400c8281004202b4010801703ae00ac2af927d11d621ec46f88cb02f64b94956805906a60934aca86dd182e162cc0c8c132432124c0b3893320ad02b6956815081530064042c01717164e7c042408980d20222051c41508e100ae0158085a47e0082015c017010a4ebc015801901c902161bd801901ca0d840b4808f027d01ee24984f2807f0e540188429071e47343f9887f104a126c1d44031894221fc1d48499092e4b12015c55d01dd005e91f80790032008409681d9007e005c5fe8c1b0ace302a00bc12d247e00840ec803f0f9e005c18d8bc32e5608140158b8900f20e1443c880d006208dc314808524fe2fc460293590022038403d4031a47e008409681d9007e1f3c03c838510ee242401886b4810b005c18a86210e7901ee60d8b1b004204b40ec803f0f9e0e14439890310f221bc60a894f02c61d24132966d065249742dc86ea80f30064755808f13f500c691f807910c204b401f801700420c6c5e1972b040a00ac5c492f3051e1c7418a879f0d1a301403d808502820aac05480a300323aac01840a981d2079413e83af00ee18cc20940a3802e48fc010812d007e0c6c5e1972b040a00ac5c4868d180a01ec58d80e90d0e2fc4036801918364ab443a8879106a203411c80f5262220a48e68425033a469c60a408596362f445988d0c80f7005c91f802106362f0c18a87f880f304b401f801700420c6c5e1972b040a00ac5c4813d03b21f3c438890526a21ad43468019180a3aac03c903480571f3c3478677126208dc19c4017807e04b4051807b00160cbc01081d9002e1ef472782351f81005e03d832f037a005c00c80ac802f04b401f80a30002002c089807b065e008404283e3019e01ac3e78e01074e21fc8e48017042e009c05491c4802f00fc000808507c638047cd800b025a01ec1978021002e0e84051809b00561eb4126941902022cc2067c7551bfa114c70040a380f60cbc03d8067010a0f8c01f89d913ba04b40058021037a1f3c4d08755135652840a5807700e6098c4388c050196033c141886114fa2c6c1468203014e028c5e88b31182a2ff49c4947503ca100c08282bf05c9021603d803f025a2fc40428629065e00840de80eb0f9e07643aa89ab12722c6c529809b180a1e7c1028065024208fca398bd0810b2fc4036812c80f7022c6054065803e0982011c0011f1a0f8c0458ef7111220cc0118f0a80b3006491f8240805705fc1728e0101f5006e0238ee11f7e3eec0cd817f2b8e1884092804309b618541648885118e00ac00d8fb30812166403d814d00a63aa428c8fb909d20212015c51b0015006e7e0805900363ef40cd817f2b8e136c164888311f622144638889102e21fc8e486210c2a2b84021851909d201947da87c51db63d8c1168f8d14fe3e6c0158105024e553c8e2406580ca10cc103401b833605fcae384db0592222440b801b040e041409381851f35006e0cd817f2b8e136c164887f239a188430a8ae100863ed4221801b04b23dc4a848245057a14742a684e9130a497c296401b82fe3ed422185451f72006c124851f08da22fc65e41258002011c1d081251dc23f0c4fe888511ea13940ae8fc10e6e16ec3b68f9a82bb011c00f88bf0b31051624581bc827707cc0fb8f76827309444eb40d981aa04bc66540d581b20574033803901aa24f45d4818102f230ba06ac5a301be03542a2815d0b46002c90085a1018e066c09c813b040e108465b40d582ba) (q (ReplayFast.packedGroup 6 0x4794a9e4007825e05ec002800d0292002c07e803d01aa40646368749000e00fe22080c7002900be312865b0d61005600080270226262c03f80832fe5001e80c80390016002432e858722e90016006812f00160054017800503b601b401c80d5000e05ec0478c3d0e96047c004865d0b9200047a0835902262d042b08106800f01b40ed8149007216b49df8b9111c2492c46f886101aa287450c806900d62cdc00395951879001e2b2810b073a21a49bb800713f10016097802f002a019c00680af01fa18a407d807d010257e4002868f0d1a002403c8118805f0104017805f010100be0de801500d201ac00681db0096010401783e300be043c4b9948f0212238c47081af019a034c46088a516764d6411e8009061e2cfc32e87e12d0e041c22c845b0f421a243458625012200fc27d405f81c2084c30380168097010400a806702e22d1a020c02f002a019c006814902f601040598055006e04240d680d3191a4d6400491112b2a5e5c02c4041837a0034017804128d6159400a806700964d6400481472f2e005a025c17b0292017c20c81ad268d01060bd8005001206f49ac808a805f00bc0de4037829202cc02a8ba10afe523a017c01500ce003403b804b005e39b4053810f168e1974b43862102ad00be0068149025e01dc03e8015009616b44728909005e147400493590082043c59d8037168d010600680770096010406e80db0166027614e959501e5010603b804b013a00249ac8015025e01f4017851d001a05240508c8d0d1a516c40d93e30c7a010431291bc81434d640068149025e01f42d688e512122384481924b002a012c03480670aca02849f182931ade1a2c5148a2d00be5f14bcb868924ba005c9cd86e9258902860338621046e42ac19384112352107a025c12f00fa00340578081044a001400493590095022e097807d001a02bc04082250097045c346881b0096543203bc015009f019c0b8403783b61a34a2d881b14be00dc0204015801a0524097804f01164ea40de801500ee05b405080b3023a4d6407480092bce239440580f50136122c0e3940d033629f429584b101dd0286097800d009e022c0de8077291e239440580f5013602842fe800881430034045948f11ca202c07a812f0002002c229916e80ef05249d4800b021e2cec5a3935900ed024648c881f0fd21b9c75a4015837a00340a4808b2752076c02785ad11c6239444a880b121203e407a80cb0136024459b810f167618a494086a707fe05041df801500110246045800d0292076c2d688e5101603d404d8091025e002c004811122dd0246097808b001a05240ed85ad11ca202c07a809b001615ec2ab80008117013c02a808102da022c063857b2819022e09780af001601de004865d22dd013e027800500ee002203cd359022d001602a80af02f600349e08005043501de006804f00aa3be44728909015e04bc10681bd26b2045c346881b127e012e05e80af0c46015432d8263030e012c031d5950251012e43489f7009627e2027c00d02924ea4097820d0b5a02444728009101603e4068804f191a4d645d0404f825e083400681bd0292024400493a90aca16b4472880b01f206b4484817b26b2047402f8131009e0a4cbe2800109ca320a027c09100121884027405fab2a5b5a027d3a926b2320c07689f72b2a3102025c6e724710086343940b023a1a9c0954015825e0e8400587b5190611c423b8a1316fe01d4179400d825e017c0068c6f01fe018c106801919521f1cb8c8b9d13ea32240368629009e15ac00a850d19360db41df80210096311c26e84d9073a22641fd4015825e018c00680ff18de18a402f806d041a006465487c713ea3224b8c8b9d009e01dc00a812d001205ec0058c570142531c2ac93590b1501de3728063025e017c0068c6f003232a407f820d0f8e5c645ce89f5191251d4025c063025e017c0068c6f003232a4027856b01fe08343e39719173a27d4644806d0c5205ec1df8021188e58cc0b0874b2bb61ddc493889507f6136c1fe4021849a048436e8500802b04bc0278063041a017c0068c6f01fe006465487c713ea3224b8c8b9d0c5201b4096800902f6005c75688410dde048c62380f70242191c650400d825e0084097800d00c6005400b832d191201e4027832d00be083407f800b0c42012c1df8d9d288e41444588067045e026c4249325173a1eb46fa404b865a03fc3e3805f041a0db40aa8c9b00ce022c93f8fa3045a201432e925110c2229c4659325268a4cc45ce8ca11dd25654c294015801a018c09780770096309c18c80148097012c0318363025e0034644820d00be1c74011813d00f2188411b82330e7a49fc372880910a60b8c091804e80f303fc346820d00be46dc486880d041249fa03bc04b00c60d8c097800d1912083407f805f00ee514c8fc83bf051e04146ce94470c4208dc11a88ab0e7a214c37282e080ef012c0978c270632008a025c2b9025e03fc3e3800d1912018c106805f062a0c9c00a981906da12440d183bf1b3a22a40de88cd2cda3284133804f1082311a00acc2706de017c07f836300961f1c64480d30d1a08345238a43193609a409b83b5002a311c03b807910ba216c42c88af03662424111816302be5cb435a87470cb650da03cc13706de03fc3e38c890d1a07bca2682eb173a0a3c19582671455) (ReplayFast.packedGroup 6 0x526446f88cb26ca1054b3688a709d636740a28c82804b003400280030032003c01081db029214442a3850b2536237c9df88cb004e009406c8b3718d602ecb3640258a8e4a6c470924b11be232c453850b03b605240148b3f193e2e640b180250e92203c6228017065a05da014d81906da08f424883bf1b3a3234b368b3a804f003400280030032003c01085472536237c46588a70a1614440478027297a30f4622823d0055009e24881833032038463540218a3a076c0a4814f01de14442858039017e60641b6823d09220efc08e85ab01a6237c47287451016058c93f8189021d003e006800503b600640a48003001e037406d80b301e203bc288855d0a1600e405f836d047a0efc08e85ab01a6590c4728695101604ac93f80672f720274087400f800e00240078021023e3242010c00d000600640038009001e008400281db029214442ae946f0a1616ac46f88a7023e31b401780368043047c652400f801a00140ed80190292000c0078b47192e14442af850b28da03542d58c9f005e237c1b680871919003e003800d000a076c00c81490006003c46f88e1277e229c92580210a16009c017803700622cec0148b3e8063142c00788e12496237c4538025006200aa01bcc87193200a60148d9c8063142c00788e51016237c45381db02924efc018836d077e3674aca8b948063076c642927f1b3a04cca0d402f800e00240678c9926b22e62012c55d03b60d6c012402b82ea3114014c3bf06d9009e2ae851103b631b459b8b912b2a00a461e80258e960e7426e93168043003c472880b11be229c0ed93bf0012324459e8565004a31a4036862913ea03e40108c830196469a012c5650172324400481db26b2320c93f8d9d026635ba007d29b28c2157459e4007801a00140ed8019000604bc00584411cd649f4472880b000e16440078b47192e07e4288850b191a035411e8c9e800f003400c8003000e325c288850b01aa327c07097b906da1f040fe400780320034735800503b619743f09329020e1e7c0de86210dca1724795966f0dca1cf4076832d0a450016001800d000a01bc28580bc800b0034001800500a2001c07e801900aa02bc0a4812f001602f42ae823d30320db408b83bf004a002432e800122ea0e8426d852b2c2d0096057868d0aba0144220811f00fa020493e958311be035c453811908f63ba44348062800f144405e4005800600340028081000e03f4287806f03be03acb1a4007800a020400c80550e9200342a58003000e219c04781df042604a4a10801708fa0232003c0af11ce21bc93e80bd034a14940708182800b006402a87490a3a02bc00680073009000e00c812f000600340028acb0b1645aa003c491017a60640124003800605ec002800d029204bc005800700aa014412b85a511be232c01380c700561054af78000805711043a483e326c6069400a4027801a05240978005000e095c2d288e512122384452805500a200f400580090cba1acc0de86870d1a045c0dd8415012e01c402d9074800f00f4002800d291e237c45388cb000e00dc65280270012213c5528c8d01d21a9c50f9471011e312a013c005000e329401e800d291e000c0638045004e323402e80cf192e0efc03d8c9e804f052401893a8800f0014006896d007a0034a4788e5121200bc00183e302f60014097800700561104063803b019a00044c5802680770454018c067007d00ae0ed8149291e4efc5cd88e5121200243f08a5f0d0e321c015809b016a03048da8067032a5eda015c00b06ea06ea003c03d001a523c4728909005e076c405808911c2229446f88cb0292000c1f1812f0016010400487e114be197434386890d16041c0de804b005628a400080270076001a015c0090cba523c47088a511be232c1f1802b013e02940dd84150a4210fc1cb8031099a28c2025c65d03b61f843458689013609640388335236a116c09d8395083606b4035803126390106006812f0016031c220874903b60f8c0bd8014807f071c070818a807b000c1f1817b000a00340a4812f001602bc05980f1029e076c3a4803f001a02bc0ed949911ca202c06e803d009e03d201ec009001a076ca4c88e5101602241f180a50002001ea4c88df11961d2422384530a424d8c85c8d61099a0e32001c005001a052400380030012213c00085a511be2394465880b1212010405780b301e2076c036803d01f2111c0d693628083588c32e8453007a0152001c007025e05ec002800d0882000c0a78257174e523c314806d11c6239408a88951016242406683ff007a2f84b1140038882001c0bd8005001a05242d288e311ca2254460880b1212000c0788ca500a228ec51f8629005e076c03689f5011200f4afc811525020ffc3d0868b019a00ec2ec93d30ffe1ff409a83ca800700340a4812f0b4a237c465800b000606940ed819b00aa031c051936280071104003817b0006031c013403d80da03d2001c00d02921694472880b11be232c4718895000602bc059806d0e9249fc07c811d019606b406880cd2fe6149409584150d4e123c1df83fd07f2189c3c085d9099a0432001c00d02921694472890911be232c31496232bf21a3401e818702d60154001802f0ffa473447684250a42125c05e403d8c5257e4344868d0b4a2394484829311c62254036811507fe06b406697f327a6))) (q (ReplayFast.packedGroup 5 0x1c1400b400f84e20252001c31d0005003600080e505720034007817d0022066c193832f016257440758a4d0e6e0064b1280c30add004691f800d01ca000c004835f0e6e004406c400f81ca0ae4007852d00265062007c19901ca066c14a812f001a039415c83150032000c73a8001001e21d442980d901be403c6d386ef2cca2d42006c32f02ae00340ab814b029a06f4055801d01ca1cdc130816504e609d41268ba300320dda00dc2b91d4500560de824d069a1ecc093401382e609dc13c8012801b000400d40099f36000600a80e50012350c00087330019005600480a8801b08d477e40018012000471682d90582378a004c19b001a00240268016801b0cb408180098042005c00a800900020a04001800d24b601840478019004a0d741af840f1c662d52012c001058900360068021865a00560008782801302c4004400d8042005a004c009000202140de86e5252e07a461080488013000490f81bc800f0cb40034001808e005491f81bd001205f40008093074a518c00280570a2e002c3d64005ae560012004d23f037a0054001819b00020f8c01188bf04660c74023800904c600343b94015865a48fc0008015004a06f4193828704e6070453e4025802a48fc0de800102fa0c9c032824d055d005600b873700ea48fc0de801f00021eb42cf400d84e244dc0928ea6801338047028ab509b637ca000c01500ea00240068023008601cc0a580250b2e05ec91f8283037a09dc00096d52d821edc7f04025801a0f8c22080251c020002012c00d0012008c00a82b9004a0534a108011039d0096012800d0012008c0a68073002a066c01485c10b8a06f412c9075057201d4a108011004e40fc5dd40278572031c01340298572031c03a80112a4a009e77e80c50452016406482c71fd1009600682810012008c19194c1002a01d4010d6c105b23f8200ac737001a00240728022801f0dfc9db816e801b48fc02380010742006450885992d8200cc196809880130c54119800d00125624508805321d60b3400b923f037a056409c86a5041e1fb2004c00d04660c540e38597247e0c5439e8093038e00d4039804300060c7405b8017032a0a8c875802d30961bf46a592cd04fa0022006c315000d0026b39821b0286344400489cd02ce506c18d855d1649002662c8b2c800f011c0aa4005827e0212001c12f001600340018019029200140078021000e009464b854b0e92009c59e800918d2143c07581df191e0e940fa8b7a8013002459e80c703b60f8c00a4027801a001400c800f03b6009464b949911be232cb368491004e60646474027801a00140018019001e00840ed8025192e) (q (ReplayFast.packedGroup 2 0x2001c00302a9001e0cd81fd00360022001c00300021ccc39b4003800e000691f88bf001a00d47e8873d038e024c0aa83a5004601cc00180a90026004400089ff29ee046c25c800f003a0084103865480030024688819b0001001e00380168043039c04a401d8f5a0252000c00104b9004ea3180948023) (ReplayFast.packedGroup 1 0xc91f812f001600046a58155074a05f405680150009000e00f800d065e01d400c8101000e0392000c003008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35285 : (runProg 6 (evenMask 217) (s35285,get4 s35285 0) p35285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R Z7345 u94 94),(R u1 Z3 1)⟩,⟨(R u20 Z878 20),Z4474,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1847,Z5558,Z1847,Z1847⟩,⟨Z2594,(R Z6761 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R (R Z7615 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4634,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2015,Z5724,Z2015,Z2015⟩,⟨(R u86 Z2798 86),(R Z6935 u94 94),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u88 Z393 88),Z3817,(R Z7729 u94 94),(R u88 Z393 88)⟩,⟨Z1371,(R Z4888 u106 106),Z1371,Z1371⟩,⟨(R Z2236 u108 108),Z5853,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3002 124),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z688,Z4156,(R Z7835 u108 108),Z688⟩,⟨(R Z1628 u24 24),Z5419,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2389,(R Z6496 u94 94),Z2389,Z2389⟩,⟨Z3211,(R (R Z7222 u82 82) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R (R Z7380 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z4517,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1892,Z5598,Z1892,Z1892⟩,⟨Z2647,Z6817,Z2647,Z2647⟩⟩,⟨⟨Z256,Z3668,Z7650,Z256⟩,⟨Z1262,Z4680,Z1262,Z1262⟩,⟨Z2102,Z5743,Z2102,Z2102⟩,⟨(R u127 Z2847 127),Z6995,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z476,Z3873,(R (R Z7753 u40 40) u104 104),Z476⟩,⟨(R u124 Z1424 124),Z5118,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2316,Z6064,Z2316,Z2316⟩,⟨(R u127 Z3057 127),(R Z7131 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4322,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1712,Z5463,Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6562,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R Z7442 u94 94),(R u1 Z45 1)⟩,⟨Z1037,Z4536,Z1037,Z1037⟩,⟨Z1924,Z5655,Z1924,Z1924⟩,⟨(R u49 Z2719 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3719,(R Z7688 u94 94),(R u86 Z290 86)⟩,⟨Z1293,Z4757,Z1293,Z1293⟩,⟨Z2138,(R Z5771 u106 106),Z2138,Z2138⟩,⟨(R u88 Z2900 88),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z550 79),Z3978,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u79 Z550 79)⟩,⟨Z1490,Z5143,Z1490,Z1490⟩,⟨Z2345,(R (R (R Z6144 u40 40) u74 74) u104 104),Z2345,Z2345⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4377,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,(R Z5514 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2525 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z7578 u94 94),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4576,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1957,Z5701,Z1957,Z1957⟩,⟨(R Z2776 u22 22),(R Z6893 u74 74),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,(R Z7710 u94 94),(R u79 Z340 79)⟩,⟨Z1310,Z4848,Z1310,Z1310⟩,⟨Z2154,Z5813,Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4034,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u15 Z621 15)⟩,⟨Z1516,Z5162,Z1516,Z1516⟩,⟨Z2362,(R (R Z6322 u40 40) u104 104),Z2362,Z2362⟩,⟨(R u127 Z3164 127),(R Z7180 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4410,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z5537,Z1817,Z1817⟩,⟨(R u49 Z2542 49),(R (R Z6731 u74 74) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),Z7303,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3394,(R Z7350 u94 94),(R u1 Z9 1)⟩,⟨(R u20 Z923 20),(R Z4488 u106 106),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5567 u106 106),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2610 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,(R Z7623 u108 108),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4652 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2025 u104 104),Z5728,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z6964 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3829,Z7739,(R u1 Z415 1)⟩,⟨Z1382,Z5102,Z1382,Z1382⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨(R Z3016 u106 106),(R (R Z7107 u74 74) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z692,Z4166,(R Z7844 u108 108),Z692⟩,⟨(R u88 Z1649 88),Z5427,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2396 u106 106),(R (R Z6516 u94 94) u108 108),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3224,(R (R Z7227 u82 82) u94 94),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R Z7388 u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),Z4521,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1897,Z5608,Z1897,Z1897⟩,⟨(R u20 Z2666 20),Z6828,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R Z268 u22 22),Z3682,(R (R Z7667 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1273,Z4694,Z1273,Z1273⟩,⟨Z2108,Z5749,Z2108,Z2108⟩,⟨Z2855,Z6999,Z2855,Z2855⟩⟩,⟨⟨(R Z482 u12 12),Z3878,Z7758,(R Z482 u12 12)⟩,⟨(R u76 Z1432 76),Z5128,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2321,Z6078,Z2321,Z2321⟩,⟨(R u124 Z3099 124),(R Z7135 u74 74),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z730 15),Z4338,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1736,Z5472,Z1736,Z1736⟩,⟨Z2477,(R (R Z6575 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u127 Z3249 127),(R Z7251 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3543,Z7450,(R (R Z87 u74 74) u82 82)⟩,⟨(R Z1046 u22 22),Z4540,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1932,Z5660,Z1932,Z1932⟩,⟨(R u113 Z2733 113),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z295,Z3732,(R (R Z7692 u94 94) u108 108),Z295⟩,⟨Z1297,Z4765,Z1297,Z1297⟩,⟨Z2142,Z5783,Z2142,Z2142⟩,⟨(R u49 Z2914 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3998,(R (R Z7781 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),Z5148,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2350,(R Z6184 u82 82),Z2350,Z2350⟩,⟨(R u63 Z3127 63),(R Z7161 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4384,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,Z5523,Z1789,Z1789⟩,⟨(R u113 Z2529 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R (R Z7285 u82 82) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3596,(R Z7587 u94 94),(R u20 Z147 20)⟩,⟨(R Z1150 u24 24),(R Z4595 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1968,(R Z5710 u106 106),Z1968,Z1968⟩,⟨Z2781,(R Z6899 u74 74),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z346 79),Z3763,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u79 Z346 79)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z4852 u106 106),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2189,(R Z5820 u106 106),Z2189,Z2189⟩,⟨Z2972,(R (R Z7052 u74 74) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z646 79),Z4130,(R (R Z7822 u40 40) u104 104),(R u79 Z646 79)⟩,⟨(R Z1526 u22 22),Z5168,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2366,(R (R Z6422 u40 40) u104 104),Z2366,Z2366⟩,⟨Z3177,(R Z7186 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4426,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1822,Z5542,Z1822,Z1822⟩,⟨(R u49 Z2546 49),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7321 u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z7359,(R u65 Z20 65)⟩,⟨Z934,Z4498,Z934,Z934⟩,⟨(R (R Z1869 u104 104) u108 108),Z5573,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2623 113),(R Z6782 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R Z7640 u94 94),(R u65 Z233 65)⟩,⟨Z1236,(R Z4658 u106 106),Z1236,Z1236⟩,⟨Z2083,(R Z5733 u106 106),Z2083,Z2083⟩,⟨(R u63 Z2821 63),(R Z6986 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3842,Z7744,(R u1 Z426 1)⟩,⟨Z1392,Z5106,Z1392,Z1392⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨(R u63 Z3035 63),(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z696,Z4174,Z7852,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2400 u106 106),Z6538,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R Z3228 u94 94),(R Z7234 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R Z7412 u94 94),(R u1 Z37 1)⟩,⟨(R u20 Z984 20),(R Z4525 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1906,(R Z5618 u106 106),Z1906,Z1906⟩,⟨(R u124 Z2684 124),(R Z6836 u94 94),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R Z273 u22 22),Z3688,(R (R Z7671 u40 40) u104 104),(R Z273 u22 22)⟩,⟨Z1283,Z4708,Z1283,Z1283⟩,⟨Z2125,Z5756,Z2125,Z2125⟩,⟨(R (R Z2882 u24 24) u40 40),Z7007,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z512,Z3883,(R Z7762 u108 108),Z512⟩,⟨Z1447,Z5134,Z1447,Z1447⟩,⟨Z2329,Z6098,Z2329,Z2329⟩,⟨(R u124 Z3110 124),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z739 15),Z4350,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1754,(R Z5488 u106 106),Z1754,Z1754⟩,⟨(R (R Z2502 u104 104) u108 108),Z6622,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3253 127),(R Z7256 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,(R (R Z7470 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),Z4544,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1942,Z5671,Z1942,Z1942⟩,⟨(R u113 Z2744 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,(R Z7696 u94 94),(R u15 Z308 15)⟩,⟨Z1301,Z4814,Z1301,Z1301⟩,⟨Z2146,Z5792,Z2146,Z2146⟩,⟨(R u113 Z2940 113),(R Z7029 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4007,(R (R Z7801 u40 40) u104 104),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1501,Z5153,Z1501,Z1501⟩,⟨Z2354,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2354,Z2354⟩,⟨(R u63 Z3139 63),(R (R Z7165 u74 74) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z758,Z4392,Z758,Z758⟩,⟨Z1798,Z5528,Z1798,Z1798⟩,⟨(R u113 Z2533 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),(R Z7290 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3614,(R Z7592 u108 108),(R u76 Z172 76)⟩,⟨(R u88 Z1156 88),Z4604,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1973 u104 104),Z5714,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u86 Z2789 86),(R (R Z6912 u82 82) u108 108),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3773,(R (R Z7718 u94 94) u108 108),(R Z374 u24 24)⟩,⟨Z1341,Z4856,Z1341,Z1341⟩,⟨Z2203,(R Z5840 u106 106),Z2203,Z2203⟩,⟨(R Z2987 u60 60),(R (R (R Z7061 u40 40) u74 74) u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u79 Z657 79),Z4142,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5174 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2370,(R Z6432 u108 108),Z2370,Z2370⟩,⟨Z3197,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z811,Z4448,Z811,Z811⟩,⟨Z1832,Z5547,Z1832,Z1832⟩,⟨(R u49 Z2550 49),(R Z6746 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z7328,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7371,(R u65 Z24 65)⟩,⟨Z962,Z4513,Z962,Z962⟩,⟨Z1874,Z5581,Z1874,Z1874⟩,⟨(R u113 Z2634 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3660,Z7646,Z244⟩,⟨Z1248,(R Z4670 u106 106),Z1248,Z1248⟩,⟨Z2090,Z5738,Z2090,Z2090⟩,⟨(R u127 Z2837 127),(R Z6991 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u65 Z450 65)⟩,⟨(R u20 Z1396 20),Z5110,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6042,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7125 u74 74) u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4188,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6546,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R Z7434 u94 94),(R u1 Z41 1)⟩,⟨(R (R u20 Z993 20) u24 24),Z4532,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1919,(R Z5635 u106 106),Z1919,Z1919⟩,⟨Z2700,(R Z6843 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z285 86),Z3703,Z7677,(R u86 Z285 86)⟩,⟨Z1288,Z4720,Z1288,Z1288⟩,⟨(R Z2133 u106 106),(R Z5761 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2886,Z7012,Z2886,Z2886⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3930,Z7767,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1465,Z5139,Z1465,Z1465⟩,⟨Z2340,(R Z6132 u74 74),Z2340,Z2340⟩,⟨(R u124 Z3119 124),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z744 79),Z4366,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1761,(R Z5493 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2510 49),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R Z7479 u108 108),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4564 u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1948 u40 40),Z5686,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2755,(R Z6877 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z328 79),Z3745,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u79 Z328 79)⟩,⟨Z1305,Z4822,Z1305,Z1305⟩,⟨Z2150,(R Z5799 u106 106),Z2150,Z2150⟩,⟨(R u113 Z2952 113),(R (R Z7037 u74 74) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4024 u106 106),(R Z7808 u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1507,(R Z5158 u106 106),Z1507,Z1507⟩,⟨Z2358,(R Z6222 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z7173 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4405,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1812,Z5533,Z1812,Z1812⟩,⟨(R u113 Z2537 113),(R Z6656 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z7297,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3618,(R (R Z7605 u40 40) u104 104),(R u76 Z185 76)⟩,⟨(R u88 Z1162 88),Z4618,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1977,Z5719,Z1977,Z1977⟩,⟨(R u86 Z2794 86),(R Z6921 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3810,(R (R Z7724 u94 94) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,Z4867,Z1364,Z1364⟩,⟨Z2214,(R Z5846 u106 106),Z2214,Z2214⟩,⟨(R Z2991 u60 60),(R Z7066 u74 74),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z669,Z4150,(R (R Z7830 u40 40) u104 104),Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5183,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2382,Z6472,Z2382,Z2382⟩,⟨Z3201,(R Z7215 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4458,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1840 u40 40),(R Z5552 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2570 113),(R Z6752 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3341,(R (R Z7336 u40 40) u104 104),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u1 Z4 1)⟩,⟨(R Z889 u22 22),Z4476,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1848,(R Z5559 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2597 49),(R Z6763 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3635,(R (R Z7616 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4636,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2016,(R Z5725 u106 106),Z2016,Z2016⟩,⟨(R u86 Z2799 86),(R (R Z6939 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R Z401 u104 104),Z3823,(R Z7731 u94 94),(R Z401 u104 104)⟩,⟨Z1375,Z5088,Z1375,Z1375⟩,⟨(R Z2237 u108 108),Z5865,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3004 124),(R (R Z7102 u74 74) u108 108),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z689,Z4158,(R Z7836 u108 108),Z689⟩,⟨Z1629,Z5420,Z1629,Z1629⟩,⟨Z2390,(R (R (R Z6506 u40 40) u94 94) u104 104),Z2390,Z2390⟩,⟨Z3214,(R Z7223 u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,(R (R Z7381 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z969,Z4518,Z969,Z969⟩,⟨Z1893,Z5599,Z1893,Z1893⟩,⟨(R u20 Z2654 20),(R (R Z6822 u40 40) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z258,Z3670,Z7651,Z258⟩,⟨Z1264,Z4684,Z1264,Z1264⟩,⟨Z2104,Z5744,Z2104,Z2104⟩,⟨(R u127 Z2849 127),(R Z6996 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z478,Z3874,(R Z7754 u108 108),Z478⟩,⟨(R u76 Z1426 76),(R Z5120 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2317,Z6070,Z2317,Z2317⟩,⟨(R u127 Z3061 127),(R (R Z7132 u74 74) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4326,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1723,Z5464,Z1723,Z1723⟩,⟨Z2454,Z6564,Z2454,Z2454⟩,⟨(R u63 Z3244 63),(R (R Z7246 u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,(R Z7443 u94 94),(R u65 Z62 65)⟩,⟨Z1038,Z4537,Z1038,Z1038⟩,⟨Z1929,(R Z5656 u106 106),Z1929,Z1929⟩,⟨(R u113 Z2727 113),(R Z6858 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z291,Z3725,(R Z7689 u94 94),Z291⟩,⟨Z1294,Z4759,Z1294,Z1294⟩,⟨Z2139,(R Z5773 u106 106),Z2139,Z2139⟩,⟨(R u88 Z2903 88),(R (R Z7018 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z551 79),Z3990,(R (R Z7778 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1491,Z5144,Z1491,Z1491⟩,⟨Z2347,(R Z6162 u74 74),Z2347,Z2347⟩,⟨Z3124,(R (R (R Z7157 u40 40) u74 74) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z749 79),Z4378,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,Z5517,Z1786,Z1786⟩,⟨(R u113 Z2526 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u65 Z130 65)⟩,⟨Z1129,Z4586,Z1129,Z1129⟩,⟨Z1958,Z5704,Z1958,Z1958⟩,⟨(R Z2777 u22 22),(R (R (R Z6894 u40 40) u74 74) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3760,(R Z7711 u94 94),(R u79 Z341 79)⟩,⟨Z1313,Z4849,Z1313,Z1313⟩,⟨Z2155,(R Z5817 u106 106),Z2155,Z2155⟩,⟨Z2961,(R (R Z7047 u74 74) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z622 15),Z4036,(R (R Z7819 u40 40) u104 104),(R u15 Z622 15)⟩,⟨Z1519,Z5164,Z1519,Z1519⟩,⟨Z2363,(R (R Z6323 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3165 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4418,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨(R u49 Z2543 49),(R Z6735 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),Z7304,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3395,(R Z7351 u94 94),(R u1 Z12 1)⟩,⟨(R u20 Z924 20),Z4490,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5568 u106 106),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2619,(R Z6774 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R Z7626 u108 108),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4654 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2027 u104 104),Z5729,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2811 63),(R (R Z6975 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3830,(R (R Z7741 u40 40) u104 104),(R u1 Z420 1)⟩,⟨Z1388,Z5103,Z1388,Z1388⟩,⟨Z2243,Z5994,Z2243,Z2243⟩,⟨Z3018,(R (R (R Z7111 u40 40) u74 74) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z693,Z4168,(R Z7845 u108 108),Z693⟩,⟨(R u88 Z1650 88),Z5430,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2397 u106 106),(R Z6522 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3225 u94 94),(R Z7228 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7389 u108 108),(R u65 Z34 65)⟩,⟨(R u20 Z978 20),Z4522,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1899,(R Z5610 u106 106),Z1899,Z1899⟩,⟨(R Z2668 u60 60),(R Z6830 u94 94),(R Z2668 u60 60),(R Z2668 u60 60)⟩⟩,⟨⟨(R Z270 u22 22),Z3683,(R (R (R Z7668 u40 40) u104 104) u108 108),(R Z270 u22 22)⟩,⟨Z1274,Z4696,Z1274,Z1274⟩,⟨Z2109,Z5751,Z2109,Z2109⟩,⟨Z2859,Z7000,Z2859,Z2859⟩⟩,⟨⟨(R Z483 u12 12),Z3879,(R Z7759 u108 108),(R Z483 u12 12)⟩,⟨(R u124 Z1433 124),Z5129,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2326,Z6090,Z2326,Z2326⟩,⟨(R u124 Z3101 124),(R Z7136 u74 74),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4342 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1737,(R Z5474 u106 106),Z1737,Z1737⟩,⟨(R Z2478 u40 40),(R (R Z6576 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),(R (R Z7252 u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3553,Z7451,Z88⟩,⟨(R Z1048 u22 22),Z4541,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1933,Z5662,Z1933,Z1933⟩,⟨(R u113 Z2738 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3733,(R Z7693 u94 94),Z300⟩,⟨Z1298,Z4767,Z1298,Z1298⟩,⟨Z2143,Z5785,Z2143,Z2143⟩,⟨(R u49 Z2920 49),Z7025,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z599 76),Z4002,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u76 Z599 76)⟩,⟨(R Z1496 u94 94),Z5149,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2351,(R Z6186 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3128 63),(R Z7162 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4386,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,(R Z5525 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2530 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3601,Z7588,(R u20 Z153 20)⟩,⟨(R Z1151 u24 24),(R Z4596 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1969,Z5711,Z1969,Z1969⟩,⟨(R u86 Z2783 86),(R Z6901 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z349,Z3764,(R (R (R Z7715 u40 40) u94 94) u104 104),Z349⟩,⟨(R (R Z1336 u82 82) u94 94),Z4853,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2191,Z5828,Z2191,Z2191⟩,⟨Z2982,(R Z7055 u74 74),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z647 79),Z4134,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5171,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2367,(R (R Z6423 u40 40) u104 104),Z2367,Z2367⟩,⟨Z3194,(R Z7187 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4428,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1826,Z5543,Z1826,Z1826⟩,⟨(R u49 Z2547 49),(R Z6742 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,Z7322,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7360,(R u65 Z21 65)⟩,⟨Z935,Z4500,Z935,Z935⟩,⟨(R (R Z1870 u104 104) u108 108),Z5576,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2624 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3651,(R Z7641 u94 94),(R u65 Z237 65)⟩,⟨Z1238,(R Z4659 u106 106),Z1238,Z1238⟩,⟨Z2084,(R Z5734 u106 106),Z2084,Z2084⟩,⟨(R u63 Z2824 63),(R (R Z6987 u94 94) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,Z7746,(R u65 Z446 65)⟩,⟨Z1393,Z5107,Z1393,Z1393⟩,⟨(R Z2263 u60 60),Z6018,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u63 Z3036 63),(R (R Z7122 u74 74) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z697,Z4176,Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6542 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3229 u94 94),(R Z7236 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R (R Z7416 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u20 Z985 20),(R Z4526 u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1911,Z5619,Z1911,Z1911⟩,⟨(R u124 Z2687 124),Z6839,(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨(R u86 Z276 86),Z3697,(R (R Z7672 u40 40) u104 104),(R u86 Z276 86)⟩,⟨Z1285,Z4710,Z1285,Z1285⟩,⟨Z2128,Z5757,Z2128,Z2128⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7009 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z524 15),Z3885,Z7764,(R u15 Z524 15)⟩,⟨Z1452,Z5135,Z1452,Z1452⟩,⟨Z2330,(R Z6110 u74 74),Z2330,Z2330⟩,⟨(R u124 Z3112 124),(R Z7146 u74 74),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u15 Z741 15),Z4354,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1757,(R Z5489 u106 106),Z1757,Z1757⟩,⟨(R Z2504 u104 104),(R (R Z6630 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3254 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R (R Z7471 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z4550,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1943,(R Z5673 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2745 113),(R Z6869 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3741,(R Z7697 u94 94),(R u15 Z309 15)⟩,⟨Z1302,Z4815,Z1302,Z1302⟩,⟨Z2147,(R Z5796 u106 106),Z2147,Z2147⟩,⟨(R u113 Z2943 113),Z7032,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4008,(R (R Z7802 u40 40) u104 104),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1503,Z5154,Z1503,Z1503⟩,⟨Z2355,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R (R Z7166 u74 74) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4396 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1799,Z5529,Z1799,Z1799⟩,⟨(R u113 Z2534 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7291 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3615,Z7595,(R u76 Z176 76)⟩,⟨(R u88 Z1158 88),Z4606,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1974 u104 104),Z5716,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2790,(R Z6915 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R Z375 u40 40),Z3774,(R Z7719 u94 94),(R Z375 u40 40)⟩,⟨Z1343,Z4858,Z1343,Z1343⟩,⟨Z2210,(R Z5842 u106 106),Z2210,Z2210⟩,⟨(R Z2988 u60 60),(R Z7062 u74 74),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u79 Z658 79),Z4145,(R (R Z7827 u40 40) u104 104),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2376,Z6454,Z2376,Z2376⟩,⟨Z3198,(R (R Z7197 u82 82) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4450,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1833,Z5548,Z1833,Z1833⟩,⟨(R u49 Z2551 49),(R Z6747 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z7330,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,Z7375,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4514,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1880,Z5583,Z1880,Z1880⟩,⟨(R u113 Z2635 113),Z6812,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3661,(R Z7647 u108 108),Z247⟩,⟨Z1256,(R Z4672 u106 106),Z1256,Z1256⟩,⟨Z2093,Z5739,Z2093,Z2093⟩,⟨(R u127 Z2840 127),Z6992,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R (R Z7750 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u20 Z1399 20),Z5111,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6050,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7127 u74 74) u94 94),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4314,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6548,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,(R Z7436 u94 94),(R u1 Z42 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z4533,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1920,(R Z5637 u106 106),Z1920,Z1920⟩,⟨(R u49 Z2701 49),Z6846,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3704,(R Z7678 u108 108),(R u86 Z287 86)⟩,⟨Z1289,Z4726,Z1289,Z1289⟩,⟨(R Z2134 u106 106),(R Z5768 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2889 88),Z7014,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3934,Z7768,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1468,Z5140,Z1468,Z1468⟩,⟨Z2342,(R Z6138 u74 74),Z2342,Z2342⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z745 79),Z4370,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u106 106),Z5509,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2511 49),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R Z7567 u94 94),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4568,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z1950 u40 40),(R Z5688 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2764,(R (R Z6884 u74 74) u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z331 79),Z3746,(R Z7706 u94 94),(R u79 Z331 79)⟩,⟨Z1306,Z4825,Z1306,Z1306⟩,⟨Z2151,(R Z5801 u106 106),Z2151,Z2151⟩,⟨(R u113 Z2953 113),(R (R Z7040 u74 74) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z618,Z4026,(R Z7810 u108 108),Z618⟩,⟨Z1510,Z5159,Z1510,Z1510⟩,⟨Z2359,(R (R Z6266 u40 40) u104 104),Z2359,Z2359⟩,⟨(R u127 Z3154 127),(R Z7175 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4406,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1813,Z5534,Z1813,Z1813⟩,⟨(R u113 Z2538 113),Z6670,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7299,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3619,(R (R Z7612 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R u88 Z1165 88),(R Z4624 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1998 u40 40),Z5720,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u86 Z2795 86),Z6924,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3813,(R (R Z7725 u94 94) u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,(R Z4869 u106 106),Z1366,Z1366⟩,⟨Z2215,(R Z5847 u106 106),Z2215,Z2215⟩,⟨(R u124 Z2992 124),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z671,Z4152,(R (R Z7831 u40 40) u104 104),Z671⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨Z2383,Z6482,Z2383,Z2383⟩,⟨Z3203,(R (R Z7216 u82 82) u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4466,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1841 u40 40),Z5554,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2572 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,Z7339,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R (R Z7348 u94 94) u108 108),(R u1 Z5 1)⟩,⟨Z917,Z4478,Z917,Z917⟩,⟨Z1854,Z5562,Z1854,Z1854⟩,⟨(R u49 Z2598 49),Z6767,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R (R Z7617 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4638,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2022,Z5726,Z2022,Z2022⟩,⟨Z2800,(R Z6960 u94 94),Z2800,Z2800⟩⟩,⟨⟨Z406,Z3826,Z7733,Z406⟩,⟨Z1376,Z5093,Z1376,Z1376⟩,⟨(R Z2238 u108 108),(R Z5958 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3006 124),(R Z7104 u74 74),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z690,(R Z4162 u106 106),Z7839,Z690⟩,⟨(R Z1630 u24 24),Z5422,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2394,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2394,Z2394⟩,⟨Z3217,(R Z7224 u82 82),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R (R Z7382 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z972 20),Z4519,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1894,(R Z5601 u106 106),Z1894,Z1894⟩,⟨(R u20 Z2660 20),(R Z6824 u108 108),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨Z260,Z3672,(R (R Z7653 u40 40) u104 104),Z260⟩,⟨Z1265,Z4690,Z1265,Z1265⟩,⟨Z2105,Z5746,Z2105,Z2105⟩,⟨(R u127 Z2850 127),Z6997,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z480 u12 12),Z3875,Z7755,(R Z480 u12 12)⟩,⟨(R u124 Z1427 124),Z5126,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2318,(R (R Z6075 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3062 127),(R Z7133 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4328,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1734,(R Z5466 u106 106),Z1734,Z1734⟩,⟨(R Z2475 u40 40),Z6566,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3247 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,Z7445,(R u65 Z65 65)⟩,⟨(R Z1044 u22 22),Z4538,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1930,Z5657,Z1930,Z1930⟩,⟨(R u113 Z2731 113),Z6861,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3726,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u86 Z292 86)⟩,⟨Z1295,(R Z4761 u106 106),Z1295,Z1295⟩,⟨Z2140,Z5776,Z2140,Z2140⟩,⟨(R Z2906 u104 104),(R (R Z7019 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z555 79),Z3994,(R (R Z7779 u40 40) u104 104),(R u79 Z555 79)⟩,⟨Z1492,Z5145,Z1492,Z1492⟩,⟨Z2348,(R Z6166 u74 74),Z2348,Z2348⟩,⟨(R u63 Z3125 63),(R (R Z7158 u74 74) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4380,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,Z5521,Z1787,Z1787⟩,⟨(R u113 Z2527 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R (R Z7278 u82 82) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3593,(R Z7584 u94 94),Z139⟩,⟨Z1141,Z4588,Z1141,Z1141⟩,⟨Z1959,Z5706,Z1959,Z1959⟩,⟨(R Z2778 u22 22),(R (R Z6896 u74 74) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3761,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u79 Z343 79)⟩,⟨Z1314,Z4850,Z1314,Z1314⟩,⟨Z2156,(R Z5818 u106 106),Z2156,Z2156⟩,⟨Z2965,(R (R (R Z7048 u74 74) u82 82) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z634 15),Z4038,(R (R Z7820 u40 40) u104 104),(R u15 Z634 15)⟩,⟨(R Z1522 u22 22),(R Z5165 u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2364,(R Z6330 u108 108),Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R (R Z7183 u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4420,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1820,Z5539,Z1820,Z1820⟩,⟨(R u49 Z2544 49),(R (R Z6737 u74 74) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3300 127),Z7305,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,(R (R Z7355 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u20 Z925 20),Z4492,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1867 u104 104),(R Z5569 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2621 113),Z6776,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7629,(R u65 Z227 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4656 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2028 u104 104),Z5731,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6983 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3831,Z7742,(R u1 Z421 1)⟩,⟨Z1389,Z5104,Z1389,Z1389⟩,⟨Z2244,(R (R Z6002 u40 40) u104 104),Z2244,Z2244⟩,⟨(R u63 Z3030 63),(R (R Z7113 u74 74) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z694,Z4170,(R Z7846 u108 108),Z694⟩,⟨(R Z1655 u94 94),(R Z5436 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2398,(R Z6530 u94 94),Z2398,Z2398⟩,⟨(R Z3226 u94 94),(R (R (R Z7231 u40 40) u82 82) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7392,Z35⟩,⟨(R u20 Z979 20),Z4523,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1900,Z5613,Z1900,Z1900⟩,⟨(R u124 Z2678 124),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R Z271 u22 22),Z3684,(R (R Z7669 u40 40) u104 104),(R Z271 u22 22)⟩,⟨Z1280,Z4698,Z1280,Z1280⟩,⟨Z2121,Z5753,Z2121,Z2121⟩,⟨(R Z2880 u40 40),Z7001,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z484,Z3880,(R Z7760 u108 108),Z484⟩,⟨(R u124 (R u76 Z1436 76) 124),Z5130,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨Z2327,Z6094,Z2327,Z2327⟩,⟨(R u124 Z3106 124),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4344 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1750,(R Z5481 u106 106),Z1750,Z1750⟩,⟨(R Z2479 u40 40),(R (R Z6603 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3251 127),(R Z7254 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,(R (R Z7468 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u86 Z1051 86),Z4542,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1934,(R Z5665 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2739 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3735,(R Z7694 u94 94),(R u15 Z302 15)⟩,⟨Z1299,Z4802,Z1299,Z1299⟩,⟨Z2144,Z5787,Z2144,Z2144⟩,⟨(R u49 Z2921 49),(R Z7027 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z608 76),Z4005,(R (R Z7799 u40 40) u104 104),(R u76 Z608 76)⟩,⟨(R Z1497 u94 94),(R Z5150 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2352,(R (R Z6190 u82 82) u94 94),Z2352,Z2352⟩,⟨(R u63 Z3137 63),(R (R Z7163 u74 74) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4388,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,Z5526,Z1796,Z1796⟩,⟨(R u113 Z2531 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z7287 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3602,(R (R Z7590 u40 40) u104 104),(R u20 Z160 20)⟩,⟨(R Z1153 u24 24),Z4598,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1971 u104 104),Z5712,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,(R (R Z6906 u82 82) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z353,Z3765,(R (R (R Z7716 u40 40) u94 94) u104 104),Z353⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z4854,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2197,(R Z5838 u106 106),Z2197,Z2197⟩,⟨Z2983,(R (R Z7057 u74 74) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z648 79),Z4136,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5172 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2368,(R (R Z6424 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3195,(R Z7190 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z793 79),Z4434,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1827,(R Z5544 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2548 49),(R (R Z6743 u74 74) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,Z7324,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,(R (R Z7363 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z960,Z4502,Z960,Z960⟩,⟨Z1871,Z5577,Z1871,Z1871⟩,⟨(R u113 Z2632 113),(R Z6807 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3654,(R Z7642 u94 94),(R u65 Z238 65)⟩,⟨Z1239,(R Z4660 u106 106),Z1239,Z1239⟩,⟨Z2087,(R Z5735 u106 106),Z2087,Z2087⟩,⟨(R u63 Z2826 63),(R Z6988 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3848,Z7747,(R u65 Z447 65)⟩,⟨Z1394,(R Z5108 u106 106),Z1394,Z1394⟩,⟨(R Z2264 u12 12),Z6026,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3037 63),(R (R (R Z7123 u74 74) u94 94) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z706,Z4178,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5456,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6543 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7237 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R Z7423 u94 94),(R u1 Z39 1)⟩,⟨(R u20 Z986 20),(R Z4528 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1912,(R Z5633 u106 106),Z1912,Z1912⟩,⟨(R u124 Z2690 124),(R (R Z6841 u40 40) u104 104),(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨(R u86 Z281 86),Z3699,(R Z7673 u108 108),(R u86 Z281 86)⟩,⟨Z1286,Z4712,Z1286,Z1286⟩,⟨(R Z2130 u106 106),Z5758,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7010,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z525 15),Z3886,Z7765,(R u15 Z525 15)⟩,⟨Z1455,Z5137,Z1455,Z1455⟩,⟨Z2338,(R Z6118 u74 74),Z2338,Z2338⟩,⟨(R u124 Z3115 124),(R (R Z7147 u74 74) u108 108),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z742 79),Z4356,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1759 u106 106),(R Z5490 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6631 u40 40) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3255 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R (R Z7473 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),Z4552,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1944,Z5677,Z1944,Z1944⟩,⟨Z2750,(R Z6874 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z317 15),Z3742,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u15 Z317 15)⟩,⟨Z1303,Z4817,Z1303,Z1303⟩,⟨Z2148,(R Z5797 u106 106),Z2148,Z2148⟩,⟨(R u113 Z2946 113),Z7035,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4014,Z7804,(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1504,Z5156,Z1504,Z1504⟩,⟨Z2356,(R Z6212 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3151 127),(R Z7169 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4400,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1800,Z5531,Z1800,Z1800⟩,⟨(R u113 Z2535 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),Z7294,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3616,Z7596,(R u76 Z178 76)⟩,⟨(R u88 Z1159 88),Z4608,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1975,Z5717,Z1975,Z1975⟩,⟨(R u86 Z2792 86),Z6917,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3792,(R Z7722 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1355,Z4859,Z1355,Z1355⟩,⟨Z2211,(R Z5843 u106 106),Z2211,Z2211⟩,⟨(R Z2989 u60 60),(R (R Z7063 u74 74) u108 108),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z659 79),Z4146,(R (R Z7828 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5177 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2377,(R (R Z6466 u40 40) u104 104),Z2377,Z2377⟩,⟨Z3199,(R Z7199 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4454,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,Z5550,Z1834,Z1834⟩,⟨(R u113 Z2568 113),(R Z6748 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,(R Z7332 u94 94),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z26 65)⟩,⟨(R Z965 u84 84),Z4515,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1885,Z5585,Z1885,Z1885⟩,⟨(R u113 Z2636 113),(R Z6813 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z249,Z3665,Z7648,Z249⟩,⟨Z1259,Z4676,Z1259,Z1259⟩,⟨Z2095,Z5740,Z2095,Z2095⟩,⟨(R u127 Z2841 127),Z6993,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z455 u74 74),Z3866,(R (R Z7751 u40 40) u104 104),(R Z455 u74 74)⟩,⟨(R u20 Z1405 20),Z5112,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2295,Z6054,Z2295,Z2295⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7129 u74 74),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4316,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6552 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R (R Z7439 u94 94) u108 108),(R u1 Z43 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4534,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1922,Z5653,Z1922,Z1922⟩,⟨(R u49 Z2706 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z288,Z3710,(R Z7679 u108 108),Z288⟩,⟨Z1290,Z4754,Z1290,Z1290⟩,⟨Z2135,(R Z5769 u106 106),Z2135,Z2135⟩,⟨(R u88 Z2892 88),Z7015,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3939,Z7773,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,(R Z5141 u106 106),Z1470,Z1470⟩,⟨Z2343,(R (R (R Z6142 u40 40) u74 74) u104 104),Z2343,Z2343⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u79 Z746 79),Z4374,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u106 106),Z5510,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2518 49),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R (R Z7571 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u86 Z1112 86),Z4572,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1955,(R Z5689 u106 106),Z1955,Z1955⟩,⟨Z2767,(R Z6885 u74 74),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z334 79),Z3756,(R (R Z7707 u94 94) u108 108),(R u79 Z334 79)⟩,⟨Z1307,Z4827,Z1307,Z1307⟩,⟨Z2152,Z5807,Z2152,Z2152⟩,⟨(R u113 Z2955 113),(R (R (R Z7042 u74 74) u82 82) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z619 15),Z4028,Z7813,(R u15 Z619 15)⟩,⟨Z1512,Z5160,Z1512,Z1512⟩,⟨Z2360,(R (R Z6268 u40 40) u104 104),Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4407,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1814,(R Z5535 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2540 113),(R Z6713 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7300 u40 40) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨Z194,Z3620,(R (R (R Z7613 u40 40) u104 104) u108 108),Z194⟩,⟨Z1168,Z4628,Z1168,Z1168⟩,⟨(R Z2001 u40 40),Z5721,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2796,(R (R Z6925 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u88 Z385 88),Z3814,(R (R Z7726 u94 94) u108 108),(R u88 Z385 88)⟩,⟨Z1369,(R Z4885 u106 106),Z1369,Z1369⟩,⟨Z2229,(R Z5849 u106 106),Z2229,Z2229⟩,⟨(R u124 Z2995 124),(R (R Z7096 u74 74) u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z680,Z4154,(R (R Z7832 u40 40) u104 104),Z680⟩,⟨Z1622,Z5189,Z1622,Z1622⟩,⟨Z2384,Z6490,Z2384,Z2384⟩,⟨Z3208,(R Z7217 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4470,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1843 u40 40),Z5555,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2573 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,Z7342,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3393,(R Z7349 u94 94),(R u1 Z6 1)⟩,⟨(R u20 Z922 20),Z4482,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1860,(R Z5566 u106 106),Z1860,Z1860⟩,⟨(R u49 Z2608 49),(R Z6768 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R Z7618 u108 108),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4646,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2024 u104 104),Z5727,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2806,Z6961,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z3827,(R (R Z7734 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1381,(R Z5095 u106 106),Z1381,Z1381⟩,⟨(R Z2240 u108 108),Z5982,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3009,(R Z7106 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z691,(R Z4164 u106 106),(R Z7843 u108 108),Z691⟩,⟨(R Z1631 u24 24),(R Z5424 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2395 u106 106),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3220,(R Z7226 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R Z7383 u108 108),(R u65 Z31 65)⟩,⟨(R u20 Z973 20),Z4520,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1896,Z5604,Z1896,Z1896⟩,⟨(R u20 Z2663 20),Z6826,(R u20 Z2663 20),(R u20 Z2663 20)⟩⟩,⟨⟨Z262,Z3680,(R (R Z7660 u40 40) u104 104),Z262⟩,⟨Z1268,Z4692,Z1268,Z1268⟩,⟨Z2107,Z5747,Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6998,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z481 u12 12),Z3876,Z7757,(R Z481 u12 12)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5127,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2319,(R (R Z6076 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u127 Z3063 127),(R Z7134 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4334,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1735,Z5469,Z1735,Z1735⟩,⟨(R Z2476 u40 40),Z6568,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3248 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,(R (R Z7446 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),Z4539,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1931,Z5659,Z1931,Z1931⟩,⟨(R u113 Z2732 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3729,(R Z7691 u94 94),(R u86 Z293 86)⟩,⟨Z1296,Z4764,Z1296,Z1296⟩,⟨Z2141,Z5779,Z2141,Z2141⟩,⟨Z2912,(R (R Z7020 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z3996,(R (R Z7780 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),Z5147,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2349,(R Z6168 u74 74),Z2349,Z2349⟩,⟨(R u63 Z3126 63),(R Z7159 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4382,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R u113 Z2528 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R (R Z7283 u82 82) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z141,Z3595,(R Z7585 u94 94),Z141⟩,⟨Z1142,(R Z4594 u106 106),Z1142,Z1142⟩,⟨Z1967,Z5708,Z1967,Z1967⟩,⟨(R Z2779 u22 22),(R Z6898 u74 74),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3762,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u79 Z344 79)⟩,⟨Z1318,Z4851,Z1318,Z1318⟩,⟨Z2159,(R Z5819 u106 106),Z2159,Z2159⟩,⟨Z2971,(R (R Z7050 u74 74) u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z645 79),Z4046,(R (R Z7821 u40 40) u104 104),(R u79 Z645 79)⟩,⟨(R Z1525 u22 22),Z5167,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2365,Z6410,Z2365,Z2365⟩,⟨Z3175,(R Z7184 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4422,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1821,Z5541,Z1821,Z1821⟩,⟨(R u49 Z2545 49),(R Z6738 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,Z7306,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,Z7356,(R u65 Z19 65)⟩,⟨(R u20 Z926 20),Z4494,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1868 u108 108),(R Z5571 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2622 113),Z6778,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u65 Z232 65)⟩,⟨Z1235,(R Z4657 u106 106),Z1235,Z1235⟩,⟨Z2029,(R Z5732 u106 106),Z2029,Z2029⟩,⟨(R u63 Z2815 63),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3832,(R Z7743 u108 108),(R u1 Z424 1)⟩,⟨Z1390,Z5105,Z1390,Z1390⟩,⟨Z2247,(R (R Z6003 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u63 Z3031 63),(R (R Z7118 u74 74) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z695,Z4172,(R Z7847 u108 108),Z695⟩,⟨Z1659,(R Z5447 u106 106),Z1659,Z1659⟩,⟨(R Z2399 u106 106),(R Z6532 u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R Z3227 u94 94),(R (R Z7233 u82 82) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z7393,(R u1 Z36 1)⟩,⟨(R u20 Z980 20),Z4524,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1901,Z5616,Z1901,Z1901⟩,⟨(R u124 Z2681 124),(R (R Z6834 u94 94) u108 108),(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨(R Z272 u22 22),Z3686,(R (R Z7670 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1282,Z4706,Z1282,Z1282⟩,⟨Z2122,(R Z5754 u106 106),Z2122,Z2122⟩,⟨(R Z2881 u24 24),(R (R Z7002 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z485 u12 12),Z3881,(R Z7761 u108 108),(R Z485 u12 12)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R Z5131 u106 106),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2328,Z6096,Z2328,Z2328⟩,⟨(R u124 Z3108 124),(R (R Z7140 u74 74) u108 108),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z735 15),Z4346,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1751,Z5484,Z1751,Z1751⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6604 u40 40) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3252 127),(R Z7255 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),Z4543,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1941,Z5669,Z1941,Z1941⟩,⟨(R u113 Z2743 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3738,(R Z7695 u94 94),(R u15 Z305 15)⟩,⟨Z1300,(R Z4806 u106 106),Z1300,Z1300⟩,⟨Z2145,(R Z5789 u106 106),Z2145,Z2145⟩,⟨(R u49 Z2932 49),(R Z7028 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4006,(R (R Z7800 u40 40) u104 104),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1499,Z5152,Z1499,Z1499⟩,⟨Z2353,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2353,Z2353⟩,⟨(R u63 Z3138 63),(R (R Z7164 u74 74) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4390,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1797,Z5527,Z1797,Z1797⟩,⟨(R u113 Z2532 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R Z7289 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3613,Z7591,(R Z163 u12 12)⟩,⟨(R Z1154 u24 24),Z4600,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1972 u104 104),Z5713,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u86 Z2788 86),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z354,Z3769,(R (R (R Z7717 u40 40) u94 94) u104 104),Z354⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z4855,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2198,(R Z5839 u106 106),Z2198,Z2198⟩,⟨Z2984,(R Z7058 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z656 79),Z4138,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2369,Z6428,Z2369,Z2369⟩,⟨Z3196,(R (R Z7191 u82 82) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z794 79),Z4438,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1828,Z5546,Z1828,Z1828⟩,⟨(R u49 Z2549 49),(R Z6744 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R (R Z7325 u40 40) u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R (R Z7370 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z961,Z4510,Z961,Z961⟩,⟨Z1873,Z5580,Z1873,Z1873⟩,⟨(R u113 Z2633 113),Z6810,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3656,(R (R Z7645 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1247,(R Z4664 u106 106),Z1247,Z1247⟩,⟨Z2089,(R Z5737 u106 106),Z2089,Z2089⟩,⟨(R u127 Z2834 127),(R Z6989 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3849,(R (R Z7748 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1395,Z5109,Z1395,Z1395⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6030 u74 74),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7124 u74 74) u94 94),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z712,Z4186,Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6544 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R (R Z7427 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u20 Z990 20),Z4530,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1918,(R Z5634 u106 106),Z1918,Z1918⟩,⟨(R Z2696 u84 84),Z6842,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u86 Z283 86),Z3701,Z7674,(R u86 Z283 86)⟩,⟨Z1287,Z4718,Z1287,Z1287⟩,⟨(R Z2131 u106 106),Z5760,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7011 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z531 15),Z3927,Z7766,(R u15 Z531 15)⟩,⟨Z1456,Z5138,Z1456,Z1456⟩,⟨Z2339,(R Z6130 u74 74),Z2339,Z2339⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z7150 u74 74),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4358,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1760 u106 106),(R Z5491 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2509 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,Z7475,(R u65 Z117 65)⟩,⟨Z1075,Z4554,Z1075,Z1075⟩,⟨(R Z1945 u40 40),Z5679,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2753,(R Z6876 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3743,(R Z7702 u94 94),(R u15 Z320 15)⟩,⟨Z1304,(R Z4819 u106 106),Z1304,Z1304⟩,⟨Z2149,(R Z5798 u106 106),Z2149,Z2149⟩,⟨(R u113 Z2947 113),Z7036,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4018,Z7806,(R (R u76 Z616 76) u108 108)⟩,⟨Z1506,Z5157,Z1506,Z1506⟩,⟨Z2357,(R (R Z6216 u82 82) u108 108),Z2357,Z2357⟩,⟨(R u127 Z3152 127),(R Z7170 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4404,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5532,Z1808,Z1808⟩,⟨(R u113 Z2536 113),(R Z6654 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),(R Z7296 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3617,(R (R Z7598 u40 40) u104 104),(R u76 Z182 76)⟩,⟨(R u88 Z1161 88),Z4610,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1976 u104 104),(R Z5718 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2793,Z6919,Z2793,Z2793⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3794,(R (R Z7723 u94 94) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1363,(R Z4861 u106 106),Z1363,Z1363⟩,⟨Z2212,(R Z5844 u106 106),Z2212,Z2212⟩,⟨Z2990,(R Z7064 u74 74),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z660 79),Z4148,(R (R Z7829 u40 40) u104 104),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5179,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2378,(R (R Z6468 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3200,(R Z7200 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4456,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1838,Z5551,Z1838,Z1838⟩,⟨(R u113 Z2569 113),(R Z6751 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3335,Z7333,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R (R Z7379 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z4516,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1886,Z5589,Z1886,Z1886⟩,⟨Z2645,Z6814,Z2645,Z2645⟩⟩,⟨⟨Z251,Z3666,Z7649,Z251⟩,⟨Z1260,Z4678,Z1260,Z1260⟩,⟨Z2096,Z5742,Z2096,Z2096⟩,⟨(R u127 Z2846 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z465,Z3868,(R (R Z7752 u40 40) u104 104),Z465⟩,⟨(R u76 Z1423 76),Z5114,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2300,Z6062,Z2300,Z2300⟩,⟨(R u127 Z3056 127),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4318,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5461,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6554,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R Z7441 u94 94),(R u1 Z44 1)⟩,⟨Z1023,Z4535,Z1023,Z1023⟩,⟨Z1923,Z5654,Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z6851 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3718,Z7682,(R u86 Z289 86)⟩,⟨Z1291,Z4756,Z1291,Z1291⟩,⟨Z2137,(R Z5770 u106 106),Z2137,Z2137⟩,⟨(R u88 Z2898 88),(R (R Z7016 u40 40) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3959,Z7774,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,Z5142,Z1471,Z1471⟩,⟨Z2344,(R (R (R Z6143 u40 40) u74 74) u104 104),Z2344,Z2344⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u79 Z747 79),Z4376,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5512,Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R (R Z6638 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,Z7577,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4574,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1956,(R Z5692 u106 106),Z1956,Z1956⟩,⟨(R Z2775 u22 22),(R Z6891 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3758,(R Z7708 u94 94),(R u79 Z335 79)⟩,⟨Z1308,Z4838,Z1308,Z1308⟩,⟨Z2153,Z5810,Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R (R Z7043 u74 74) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z620 15),Z4030,Z7817,(R u15 Z620 15)⟩,⟨Z1513,Z5161,Z1513,Z1513⟩,⟨Z2361,Z6310,Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R Z7178 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4408,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1815,Z5536,Z1815,Z1815⟩,⟨Z2541,(R (R Z6724 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7301,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3632,(R (R Z7614 u40 40) u104 104),(R u1 Z199 1)⟩,⟨Z1181,Z4630,Z1181,Z1181⟩,⟨(R Z2002 u40 40),Z5722,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u86 Z2797 86),Z6928,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u88 Z391 88),Z3816,(R Z7727 u94 94),(R u88 Z391 88)⟩,⟨Z1370,(R Z4886 u106 106),Z1370,Z1370⟩,⟨Z2230,(R Z5851 u106 106),Z2230,Z2230⟩,⟨Z2998,(R Z7097 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z683,Z4155,(R Z7833 u108 108),Z683⟩,⟨(R Z1627 u24 24),Z5191,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2388,(R Z6494 u94 94),Z2388,Z2388⟩,⟨Z3209,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4472,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1844 u40 40),Z5556,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2575 113),(R (R Z6759 u82 82) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R Z7343 u94 94),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35285 ok35285)
