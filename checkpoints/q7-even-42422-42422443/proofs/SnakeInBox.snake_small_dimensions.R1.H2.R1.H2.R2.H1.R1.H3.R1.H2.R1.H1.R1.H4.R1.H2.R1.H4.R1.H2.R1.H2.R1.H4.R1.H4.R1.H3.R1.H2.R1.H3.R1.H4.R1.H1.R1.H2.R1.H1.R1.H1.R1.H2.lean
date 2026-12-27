import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018097) (lf 120953259155548) (lf 57349)) (node (lf 14698111115) (lf 13423108168) (lf 1062947375842525234) (lf 14698111115)) (node (lf 138551150198940) (lf 14362001460) (lf 138551150198940) (lf 138551150198940)) (node (lf 942115) (lf 1004392886252634124) (lf 942115) (lf 942115))) (node (node (lf 13355901063) (lf 3162411) (lf 8707745983091911983112) (lf 13355901063)) (node (lf 1318945) (lf 1116999922857476160) (lf 8707854098070271393852) (lf 1318945)) (node (lf 57729259970569) (lf 138555109113976) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 990896931314827284) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723147) (lf 3391835) (lf 747678905762365460) (lf 5301723147)) (node (lf 1053944578863022218) (lf 927820694518611984) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1974417) (lf 1116992771199762486) (lf 1974417) (lf 1974417)) (node (lf 16846315731) (lf 1004411579963850794) (lf 16846315731) (lf 16846315731))) (node (node (lf 702645114753925252) (lf 117660831105059) (lf 945846087204667428) (lf 702645114753925252)) (node (lf 93696104730989123407757334) (lf 117658213859356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278171) (lf 981902372954128470) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 909834889686761540) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204359) (lf 3211529) (lf 8117197971152999383048) (lf 1204359)) (node (lf 86322065875085) (lf 16643981347) (lf 118759202029618) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 109963645616186) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 1004410478438940684) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778631) (lf 3178809) (lf 666609717644263436) (lf 10268778631)) (node (lf 12953329809) (lf 117660831187030) (lf 990899677141106756) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 900819985864507444) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 122606552809508) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1224996691971784712) (lf 3162467) (lf 882786895388934164) (lf 1224996691971784712)) (node (lf 1433745) (lf 100065759117336) (lf 1433745) (lf 1433745)) (node (lf 133605361344659) (lf 927847082797678656) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172049109044) (lf 1004418177570586674) (lf 13724936103172049109044) (lf 13724936103172049109044))) (node (node (lf 12282175639) (lf 10200834072) (lf 8117459195324550135844) (lf 12282175639)) (node (lf 66524279136281) (lf 819740899725983772) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 14967046207) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 1062957271447494724) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 738665112659066888) (lf 4630618117)) (node (lf 6936696433977169445004) (lf 105557613084724) (lf 118760543928376) (lf 6936696433977169445004)) (node (lf 11953868501719538221060) (lf 113263120072776) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 122604942589964) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3195205) (lf 891789696731381772) (lf 2885804043)) (node (lf 10773348927598900822020) (lf 684626314640162832) (lf 129756868477032) (lf 10773348927598900822020)) (node (lf 15906611403) (lf 105559559241780) (lf 15906611403) (lf 15906611403)) (node (lf 16175194343) (lf 122610043355172) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 3285391) (lf 7453367392674450538516) (lf 5570207763)) (node (lf 133603213631667) (lf 819738698689445912) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200348022960848916) (lf 109957605916744) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 122608834625592) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 1116999920173121560) (lf 118758396330022) (lf 10330428896601853558792)) (node (lf 138001394393267) (lf 927827290783072284) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441861148) (lf 1004400582565707784) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 909407) (lf 1062972120894373958) (lf 909407) (lf 909407)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 945830694041878536) (lf 1006706695)) (node (lf 86441664369572614215221262) (lf 107214598307894) (lf 129749620686904) (lf 86441664369572614215221262)) (node (lf 98531217821732469624815622) (lf 16107044948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 860290892853379092) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 15944059559941) (lf 3359055) (lf 909804097522712588) (lf 15944059559941)) (node (lf 1368229) (lf 117657408552976) (lf 1368229) (lf 1368229)) (node (lf 43435743043599) (lf 138546787287092) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 1004410480183771174) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1220629) (lf 3244411) (lf 1062930883168501780) (lf 1220629)) (node (lf 3557187621) (lf 9150449835259330035736) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571270) (lf 963883576398102606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200477912) (lf 129749620613176) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1269787) (lf 11678277678) (lf 972880885014036522) (lf 1269787)) (node (lf 33539064504349) (lf 100067235512366) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313249) (lf 118756383383560) (lf 70925010313249) (lf 70925010313249)) (node (lf 1827007) (lf 990907373118521426) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 90119) (lf 3162371) (lf 129749620686911) (lf 90119)) (node (lf 15944730714125) (lf 13825065027) (lf 846774593460338738) (lf 15944730714125)) (node (lf 516155) (lf 16643981364) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 765688908842614796) (lf 1990885) (lf 1990885))) (node (node (lf 13745036271623) (lf 3326251) (lf 8117513223126915891208) (lf 13745036271623)) (node (lf 6509830173) (lf 113262784577614) (lf 972886384317087812) (lf 6509830173)) (node (lf 13490512009) (lf 95663149187118) (lf 13490512009) (lf 13490512009)) (node (lf 16846250155) (lf 81370840555540) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3178845) (lf 747678908983590932) (lf 9731956871)) (node (lf 11142112669538808283150) (lf 1134986279256752144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618231379) (lf 7379562422871689527354) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389599347) (lf 122610043404330) (lf 8389599347) (lf 8389599347))) (node (node (lf 85771907383428) (lf 13087408144) (lf 1062939679261130788) (lf 85771907383428)) (node (lf 135801968418967) (lf 136349911810076) (lf 135801968418967) (lf 135801968418967)) (node (lf 50033349713947) (lf 1135026961187078234) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615725) (lf 945863680263340100) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1335435) (lf 3178765) (lf 666607515399782408) (lf 1335435)) (node (lf 121506572230797) (lf 16913031292) (lf 118759872757816) (lf 121506572230797)) (node (lf 1153027620231151776) (lf 131953878499386) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258181) (lf 909804096918732812) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778629) (lf 3506491) (lf 972867688861040652) (lf 10268778629)) (node (lf 319523) (lf 1135026965952036954) (lf 990910678565617734) (lf 319523)) (node (lf 14698537163) (lf 1116992771199516724) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 882795693293994020) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187983) (lf 3309923) (lf 118757188370452) (lf 1187983)) (node (lf 1974417) (lf 113259898847256) (lf 1974417) (lf 1974417)) (node (lf 1089990970752647314) (lf 1080969471202066496) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 1004423675128807474) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 107212584681496) (lf 972892979239469092) (lf 12282159239)) (node (lf 66524816023577) (lf 837755298235498524) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555817045) (lf 129757338239039) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606910140) (lf 1004413780866187334) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 7231889363602151653384) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 13086916660) (lf 990902974870536248) (lf 8117414155484147122316)) (node (lf 13490495621) (lf 13422559304) (lf 13490495621) (lf 13490495621)) (node (lf 7449927719) (lf 738671709124853780) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3342661) (lf 76972793724940) (lf 9597722763)) (node (lf 56628540203047) (lf 702640710196887568) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941701) (lf 109956800512052) (lf 1941701) (lf 1941701)) (node (lf 16040943791) (lf 90166933315620) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570256915) (lf 3482023) (lf 882786897804951572) (lf 5570256915)) (node (lf 1089973376620322978) (lf 981868287690702872) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426780905495) (lf 963880277863219272) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 122609640030264) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280507029) (lf 878297595318222876) (lf 846767996390572070) (lf 119307280507029)) (node (lf 102816351084699) (lf 981870486714220572) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 860290892048072712) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 118760812568650) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 1062924286098341896) (lf 2617368583)) (node (lf 1564833) (lf 927848738104918074) (lf 882808888037507132) (lf 1564833)) (node (lf 118210990497927) (lf 131955757547606) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 891817739512496148) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1206980094371930122) (lf 3539279) (lf 8707854071681992327180) (lf 1206980094371930122)) (node (lf 11141415048) (lf 138548129792016) (lf 11141415048) (lf 11141415048)) (node (lf 16040714443) (lf 1135026961187029044) (lf 16040714443) (lf 16040714443)) (node (lf 1974509) (lf 945860936248999974) (lf 1974509) (lf 1974509))) (node (node (lf 29139004497941) (lf 3506557) (lf 972870989006585892) (lf 29139004497941)) (node (lf 4094107701) (lf 1134990677303263256) (lf 4094107701) (lf 4094107701)) (node (lf 9076798001593970114710) (lf 981902372551442516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 118760075132988) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 548916) (lf 891806191687614506) (lf 6107144219)) (node (lf 68723839311925) (lf 113261375242286) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 1004423672310235144) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 1062964968028889170) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 5460866824533992112136) (lf 286739)) (node (lf 51129505521677) (lf 688195) (lf 972885283597484082) (lf 51129505521677)) (node (lf 1564859) (lf 113261912113206) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 105012756152332) (lf 1990887) (lf 1990887))) (node (node (lf 9739988966106397196292) (lf 3506479) (lf 6051198665889813790732) (lf 9739988966106397196292)) (node (lf 4362346513) (lf 1080977173353726030) (lf 972888583340376132) (lf 4362346513)) (node (lf 119310502109321) (lf 7379517380278345973806) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930667) (lf 1062972117538930708) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706439) (lf 3318163) (lf 801722101290909716) (lf 13892706439)) (node (lf 11745452175) (lf 9298275985030361579536) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 1135009369001033786) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389599317) (lf 1062942977796333610) (lf 8389599317) (lf 8389599317))) (node (node (lf 1677910023) (lf 878304191582781456) (lf 8707709969688055742500) (lf 1677910023)) (node (lf 1107989974220161174) (lf 837755296490618908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439179) (lf 9298276037806919712880) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889492541) (lf 122610043617348) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 7748299118475156291592) (lf 7158066364012550996100)) (node (lf 121506840682645) (lf 927848737299611694) (lf 891820483057057848) (lf 121506840682645)) (node (lf 614467) (lf 113262583201856) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1004418175020449804) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 3375425) (lf 747674507715854348) (lf 110511187435657)) (node (lf 1368227) (lf 1117024662070427760) (lf 118760812642378) (lf 1368227)) (node (lf 14698504331) (lf 102260219002932) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1004411579561197604) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 3309929) (lf 7231970434992514236436) (lf 10805715085)) (node (lf 63225878454323) (lf 10201333784) (lf 63225878454323) (lf 63225878454323)) (node (lf 51132995624981) (lf 9150566950839874437184) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1062972119552196658) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 864780748853870616) (lf 1062968270321975332) (lf 13745439023113)) (node (lf 33539064487979) (lf 7379562406379015110684) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 860268901815189512) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060608667254972) (lf 990900782491205702) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 6936777487219280986120) (lf 10000375941)) (node (lf 778273) (lf 131954482479156) (lf 990907372917112888) (lf 778273)) (node (lf 47834058006599) (lf 13825114190) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 860280997248581652) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3293511) (lf 8707709956493916209164) (lf 11476787339)) (node (lf 10847144912192639614982) (lf 95667175669776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1941645) (lf 1135017065582231604) (lf 1941645) (lf 1941645)) (node (lf 8855513644349823500462) (lf 1062954526426628132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 3277173) (lf 972892978165727252) (lf 12013707411)) (node (lf 33538930286643) (lf 1134990677303001112) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748167) (lf 1117002666804510792) (lf 119311441748167) (lf 119311441748167)) (node (lf 8658034793) (lf 14967046200) (lf 8658034793) (lf 8658034793))) (node (node (lf 119307280490633) (lf 900827138327379996) (lf 972886382303821862) (lf 119307280490633)) (node (lf 9224227824150620029098) (lf 1134992876326518812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1004410478170505224) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 111063493050442) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 7748479262460251439112) (lf 4765048839)) (node (lf 1564827) (lf 107214866743354) (lf 891816087292264508) (lf 1564827)) (node (lf 7896134315035445444742) (lf 131956025983066) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 909808494965243924) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246859) (lf 3424597) (lf 6936714443421567451156) (lf 10537246859)) (node (lf 10994520702000933650442) (lf 1134986279256490000) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714383) (lf 864791189650931766) (lf 16040714383) (lf 16040714383)) (node (lf 942163) (lf 105014501376038) (lf 942163) (lf 942163))) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 7231925407792333471780) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 95667980976156) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903761928345) (lf 1117012562409111636) (lf 136903761928345) (lf 136903761928345)) (node (lf 8255135803) (lf 103361072848956) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 12483584058) (lf 118758665158698) (lf 6107389979)) (node (lf 106115557187741) (lf 136351119769646) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 1062954524547579912) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 122610312216668) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 6936606350433440595976) (lf 1204357)) (node (lf 51131384569869) (lf 1335392) (lf 909824988243640370) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 131953610063926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 846753702135431180) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143287027277830) (lf 3326259) (lf 7231790286609372577804) (lf 9740205143287027277830)) (node (lf 10805813393) (lf 131954482479188) (lf 945863680867319876) (lf 10805813393)) (node (lf 58829979639883) (lf 9298023799943902789678) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639371844329750628) (lf 860280998322323492) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9346855575561) (lf 3473761) (lf 7748434233061047418900) (lf 9346855575561)) (node (lf 96218744414351) (lf 702645111196188696) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222141603906) (lf 8043681241621995257920) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389435445) (lf 860290894866645042) (lf 8389435445) (lf 8389435445))) (node (node (lf 5838659603) (lf 963877532305375248) (lf 8117450188125295378468) (lf 5838659603)) (node (lf 31339772813337) (lf 981870486713958428) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855771) (lf 107764958093380) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 107764958167108) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483101701) (lf 3490065) (lf 6936714436824497684488) (lf 2483101701)) (node (lf 103914386137229) (lf 1080971124630487086) (lf 990899676335603768) (lf 103914386137229)) (node (lf 1663171) (lf 12885688384) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 990868890211549196) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3506497) (lf 7231925394598193938444) (lf 1138699)) (node (lf 1315079680977813508) (lf 83572547584016) (lf 118761349513298) (lf 1315079680977813508)) (node (lf 1941707) (lf 927847081589604404) (lf 1941707) (lf 1941707)) (node (lf 7584210991) (lf 945860936114782244) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3244397) (lf 8117414150532183326740) (lf 1204243)) (node (lf 92487031319406406334308386) (lf 783709901536215064) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6241820741) (lf 9298239982621621616704) (lf 6241820741) (lf 6241820741)) (node (lf 16712130803) (lf 107764957872184) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338296188949) (lf 981891931351760920) (lf 846767993437749286) (lf 31338296188949)) (node (lf 94905178124558541550665754) (lf 900805693018800156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 1004392885984198664) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 108858631249990) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 846751500763332616) (lf 13221666949)) (node (lf 188431) (lf 878304194132918326) (lf 14496366648) (lf 188431)) (node (lf 47834057990151) (lf 138552290541646) (lf 47834057990151) (lf 47834057990151)) (node (lf 1108016365720617126) (lf 81368088772628) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624500363) (lf 3244363) (lf 882782499758440460) (lf 13624500363)) (node (lf 12282290311) (lf 105562780467216) (lf 12282290311) (lf 12282290311)) (node (lf 15906611341) (lf 117653516222516) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242088) (lf 860285396503117862) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013756563) (lf 3424633) (lf 990910675210174484) (lf 12013756563)) (node (lf 33538661834789) (lf 8855256894083166552088) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 963883575726997582) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200477912) (lf 122610311200824) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 972865490711134356) (lf 981891931620196380) (lf 882798990016839722) (lf 972865490711134356)) (node (lf 1548349) (lf 1116978477548699676) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 909801897895477256) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 1062972121162809418) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 8707709954294892953608) (lf 13355786375)) (node (lf 1826967) (lf 963877535526600768) (lf 990910677894529084) (lf 1826967)) (node (lf 1646665) (lf 16643981408) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261412394) (lf 1004418175557320724) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 702640716170477700) (lf 3473751) (lf 972867689397911572) (lf 702640716170477700)) (node (lf 102816082649227) (lf 864770299735310352) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695889) (lf 9150449851752004452406) (lf 1695889) (lf 1695889)) (node (lf 8255332403) (lf 122606955462698) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980840616371454885892) (lf 1335363) (lf 846766893926121508) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 105563585773596) (lf 1499191) (lf 1499191)) (node (lf 1117012018962432152) (lf 138546787385428) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980599003) (lf 1062972120223285308) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 12886237248) (lf 882803388063350834) (lf 14698127515)) (node (lf 105565801365660) (lf 12885426228) (lf 105565801365660) (lf 105565801365660)) (node (lf 843811) (lf 666609717040283660) (lf 843811) (lf 843811)) (node (lf 8657838145) (lf 129756869156972) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 90117) (lf 17249018049) (lf 122610311299164) (lf 90117)) (node (lf 14698373275) (lf 13422362691) (lf 7231970451485188653106) (lf 14698373275)) (node (lf 138551351550108) (lf 14630469684) (lf 138551351550108) (lf 138551351550108)) (node (lf 106994141370981130044981282) (lf 747674510333100044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13356032135) (lf 3195179) (lf 972886380290555912) (lf 13356032135)) (node (lf 2214830105) (lf 109964249694280) (lf 1062952873401057340) (lf 2214830105)) (node (lf 13490512069) (lf 819750793317351470) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 990873288258060308) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723143) (lf 3440987) (lf 6936723450620822208532) (lf 5301723143)) (node (lf 8633913991695749628042) (lf 981863889644453904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174882961) (lf 963870382258569270) (lf 16174882961) (lf 16174882961)) (node (lf 16846315699) (lf 1004413778987139114) (lf 16846315699) (lf 16846315699))) (node (node (lf 702645114753925252) (lf 119859854393379) (lf 118758262112292) (lf 702645114753925252)) (node (lf 93696104730988573316399126) (lf 119857237147676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 67626206978123) (lf 9298140915524447191126) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 909834883244310596) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335431) (lf 3227913) (lf 630578721601978376) (lf 1335431)) (node (lf 103914386186389) (lf 16644333688) (lf 882808885621522488) (lf 103914386186389)) (node (lf 12953559201) (lf 113262180548666) (lf 12953559201) (lf 12953559201)) (node (lf 1876069) (lf 891817738975625228) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 3211577) (lf 8707529812508821061644) (lf 110511187370119)) (node (lf 864779649611399312) (lf 1080981571400237142) (lf 1062957271447568452) (lf 864779649611399312)) (node (lf 12175328513094792527882) (lf 100061195714612) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 860290893927120932) (lf 16175177963) (lf 16175177963))) (node (node (lf 1224996691971768328) (lf 3195235) (lf 891794094777892884) (lf 1224996691971768328)) (node (lf 1974447) (lf 102264782405656) (lf 1974447) (lf 1974447)) (node (lf 1089990970954113218) (lf 9298086860234290741312) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724918085474065219636) (lf 118760075051058) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 14429659287) (lf 10939990040) (lf 891802893152731172) (lf 14429659287)) (node (lf 35737953542169) (lf 9297978754052024352796) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 14497079391) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 1062972120760156228) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 747672308692598792) (lf 2483200005)) (node (lf 8117288054694580748428) (lf 107215269134388) (lf 990900775847247928) (lf 8117288054694580748428)) (node (lf 11953940559313576148996) (lf 13422461000) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 1062926485121916940) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885902347) (lf 3227973) (lf 945832893065134092) (lf 2885902347)) (node (lf 125355399856260) (lf 9150269686876188377104) (lf 1062970465587101788) (lf 125355399856260)) (node (lf 14832722061) (lf 1080969471201902644) (lf 14832722061) (lf 14832722061)) (node (lf 16175194319) (lf 990896932388569124) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422740499) (lf 3375473) (lf 7748515297854340235284) (lf 3422740499)) (node (lf 133602945163411) (lf 864774695634239512) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 1117002666804412488) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 111063492804664) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 10469269532) (lf 990883183661088806) (lf 10330428900450345598984)) (node (lf 103916399583387) (lf 7896134290838605381660) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492372788973043740) (lf 74771019005960) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138689183988937637950) (lf 945866978798223434) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 118756383064072) (lf 1543577607)) (node (lf 1319067) (lf 1080971125167358006) (lf 7305793462074738245692) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 16643981396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 882810540257738772) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887580933094851559428) (lf 3440975) (lf 990910674673303564) (lf 9887580933094851559428)) (node (lf 11208532105) (lf 9664462864) (lf 11208532105) (lf 11208532105)) (node (lf 12322920488879339945998) (lf 117654187327540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 1004411579695415334) (lf 16175194349) (lf 16175194349))) (node (node (lf 46730922074131) (lf 3375485) (lf 747687701855387684) (lf 46730922074131)) (node (lf 3557187605) (lf 9298023787849274884120) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 981897974907617358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17181909208) (lf 129757338239032) (lf 17181909208) (lf 17181909208))) (node (node (lf 1946378259) (lf 13087653934) (lf 846770195413827626) (lf 1946378259)) (node (lf 68723570860085) (lf 102266258800686) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337444088922204) (lf 122610043125768) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445859000902036996286) (lf 1004423677276291154) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 129755190755432) (lf 155655)) (node (lf 33537051025421) (lf 13826023502) (lf 7305793456577180106802) (lf 33537051025421)) (node (lf 516151) (lf 16912449588) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 860285394758287372) (lf 1876163) (lf 1876163))) (node (node (lf 13745036271621) (lf 3359023) (lf 118756383457288) (lf 13745036271621)) (node (lf 2214797329) (lf 963883583041880142) (lf 8117459212916736180292) (lf 2214797329)) (node (lf 119310502125705) (lf 95663954493486) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772246187) (lf 122605479460884) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3195229) (lf 765693304271880212) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 9150566924451595370512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834460741651) (lf 864793389479493690) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121114709) (lf 1004423674591936554) (lf 8121114709) (lf 8121114709))) (node (node (lf 85772108734596) (lf 878297594512916496) (lf 972880884611383332) (lf 85772108734596)) (node (lf 135801968320663) (lf 138548935098396) (lf 135801968320663) (lf 135801968320663)) (node (lf 104575551798932480008470554) (lf 9298276025712291807322) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732019293) (lf 1004418178778546244) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597579) (lf 3195149) (lf 6936642379230459625480) (lf 1597579)) (node (lf 121508719730843) (lf 107214061076526) (lf 990895278289027128) (lf 121508719730843)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1004413776973873164) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370117) (lf 3522875) (lf 8117306059743079727116) (lf 110511187370117)) (node (lf 352291) (lf 131954482479200) (lf 118760544206918) (lf 352291)) (node (lf 15772278987) (lf 1135007169977434164) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 1004410480049553444) (lf 16980517101) (lf 16980517101))) (node (node (lf 88520417976457) (lf 3342691) (lf 990873288056438804) (lf 88520417976457)) (node (lf 131954281660560) (lf 10201235480) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 1116998268757901376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 105015306682418) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642887) (lf 837753097467224088) (lf 8117513238520078680100) (lf 14429642887)) (node (lf 11511308765289750364184) (lf 837755299040804892) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725987057755) (lf 860264503768612872) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606779068) (lf 1004418178912763974) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 10000343173) (lf 3473689) (lf 7305676339897124077576) (lf 10000343173)) (node (lf 8117414157133615890572) (lf 117660831105076) (lf 111057654333496) (lf 8117414157133615890572)) (node (lf 15369543813) (lf 131954818023496) (lf 15369543813) (lf 15369543813)) (node (lf 7986798631) (lf 1004392886789505044) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403029131) (lf 3162439) (lf 1062926485121597452) (lf 10403029131)) (node (lf 56628003266567) (lf 7084252365015470014480) (lf 56628003266567) (lf 56628003266567)) (node (lf 1613965) (lf 981894675969933364) (lf 1613965) (lf 1613965)) (node (lf 16040911055) (lf 105014367158308) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 3506545) (lf 8707745989688981749780) (lf 5570453523)) (node (lf 1089971177395601554) (lf 83569326587928) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248672326) (lf 981894676372734024) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9150697582724241866934) (lf 14496030776) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119307280507017) (lf 107212853116956) (lf 7748515307749944885286) (lf 119307280507017)) (node (lf 138001260109995) (lf 85768350105628) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 1004406080123928584) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 122610043666506) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 7231970428395444469768) (lf 4764852231)) (node (lf 1826977) (lf 107214866645050) (lf 8707746011679214305340) (lf 1826977)) (node (lf 127008023109831) (lf 136353804124246) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 891794096455729172) (lf 1925227) (lf 1925227))) (node (node (lf 1206980094170578948) (lf 3162451) (lf 1062926485121990668) (lf 1206980094170578948)) (node (lf 1400875) (lf 819734300642934800) (lf 1400875) (lf 1400875)) (node (lf 13893197967) (lf 131948912312372) (lf 13893197967) (lf 13893197967)) (node (lf 2105585) (lf 1004418176765280294) (lf 2105585) (lf 2105585))) (node (node (lf 46731190542357) (lf 3359103) (lf 765702103586127908) (lf 46731190542357)) (node (lf 31339638464533) (lf 9298140881439586730008) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043081) (lf 1135024762163740756) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255332443) (lf 118759873044540) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959644179) (lf 1597492) (lf 8117477213021594533930) (lf 3959644179)) (node (lf 68723839311901) (lf 11677630510) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088922144) (lf 105012488110088) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067553) (lf 1062972121699680338) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 6051162634893771505672) (lf 77978150488493595035746308)) (node (lf 33537050976269) (lf 1597524) (lf 882803390479368242) (lf 33537050976269)) (node (lf 1564855) (lf 12214501430) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 76972189745164) (lf 1892547) (lf 1892547))) (node (node (lf 79791760533807327459983364) (lf 3522863) (lf 6124985642184786214924) (lf 79791760533807327459983364)) (node (lf 6509830161) (lf 117660831105108) (lf 909834883848290372) (lf 6509830161)) (node (lf 14564270217) (lf 9150404811357684154414) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930661) (lf 860278799299035172) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892968591) (lf 3375457) (lf 6936777493816350752788) (lf 13892968591)) (node (lf 16040452267) (lf 85772107743256) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 9298276008120105762874) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389599285) (lf 1062972119015325738) (lf 8389599285) (lf 8389599285))) (node (node (lf 3691192343) (lf 878307490117713936) (lf 7305793448880598712356) (lf 3691192343)) (node (lf 1107989974220062870) (lf 864776894657495068) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003542139091) (lf 122604673818632) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389501021) (lf 990899682979577924) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1089541) (lf 3375377) (lf 666607518621007880) (lf 1089541)) (node (lf 103914654638221) (lf 107214061338670) (lf 909834881834975288) (lf 103914654638221)) (node (lf 680003) (lf 12885590080) (lf 680003) (lf 680003)) (node (lf 827461) (lf 118760074739724) (lf 827461) (lf 827461))) (node (node (lf 13490069641) (lf 3408193) (lf 7231871351402665394188) (lf 13490069641)) (node (lf 1400995) (lf 1135039060579942512) (lf 990902975675990090) (lf 1400995)) (node (lf 8634058124478159274122) (lf 102261024309300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 909832139095752740) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187981) (lf 3342697) (lf 7305757411287486660628) (lf 1187981)) (node (lf 32439284424723) (lf 131951596797976) (lf 32439284424723) (lf 32439284424723)) (node (lf 5704933445) (lf 1080969471202164800) (lf 5704933445) (lf 5704933445)) (node (lf 7986896983) (lf 105015977410616) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759301653) (lf 878307490654584856) (lf 990882084955062308) (lf 31337759301653)) (node (lf 33539064422427) (lf 864776895999770652) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605853) (lf 1004384089891045384) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 990900776048754758) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 7231925392399170682888) (lf 11074117765)) (node (lf 221207) (lf 138546787024931) (lf 115455700910136) (lf 221207)) (node (lf 56630151028807) (lf 117661569302606) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781959) (lf 1004396185324437524) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3342663) (lf 7305793435686459179020) (lf 13624270987)) (node (lf 12282355879) (lf 9664102416) (lf 12282355879) (lf 12282355879)) (node (lf 15906611397) (lf 113255335444532) (lf 15906611397) (lf 15906611397)) (node (lf 1974385) (lf 1062939679261450276) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 3309941) (lf 8117513229723985657876) (lf 14161191059)) (node (lf 31339638579237) (lf 7084369463003828371480) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415315) (lf 1135017065582428232) (lf 135804250415315) (lf 135804250415315)) (node (lf 8658034745) (lf 120952453587000) (lf 8658034745) (lf 8658034745))) (node (node (lf 119307817394313) (lf 927848736091652124) (lf 118758396723238) (lf 119307817394313)) (node (lf 9224227824150620029082) (lf 8043744272225569259548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 891817738707189768) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 111057654505546) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 972880882732335112) (lf 9597689991)) (node (lf 1826971) (lf 1080971125435793466) (lf 909830485801779260) (lf 1826971)) (node (lf 8486430125394151096454) (lf 136354072559706) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 1004413777510744084) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731940485) (lf 3359063) (lf 7231862348601457147924) (lf 9731940485)) (node (lf 10994736881380318601250) (lf 7084369458605781860368) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092016033906830) (lf 8043645207327418089526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 942131) (lf 1062954526560845862) (lf 942131) (lf 942131))) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 7305712384087305895972) (lf 83418980732527781374738436)) (node (lf 4094074917) (lf 10469408796) (lf 4094074917) (lf 4094074917)) (node (lf 136354006221000) (lf 1135026961187029076) (lf 136354006221000) (lf 136354006221000)) (node (lf 114248065300118170422165562) (lf 105015977771068) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10537361555) (lf 12482797626) (lf 990885383489945642) (lf 10537361555)) (node (lf 139101174472891) (lf 138550143057966) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 1062924286098661384) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 14497079400) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 7231754255613330292744) (lf 1335429)) (node (lf 85837127537679366701088780) (lf 1597536) (lf 972892980178993202) (lf 85837127537679366701088780)) (node (lf 11806492703664705601592) (lf 136351656640566) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925283) (lf 1004406080392364044) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143287027277828) (lf 3424567) (lf 7748299120674179547148) (lf 9740205143287027277828)) (node (lf 12953329821) (lf 136352529055828) (lf 8707809066472044118084) (lf 12953329821)) (node (lf 50033081278475) (lf 900815589428756526) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441600868458) (lf 860285396368900132) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 18143082815497) (lf 3490145) (lf 972875385979420692) (lf 18143082815497)) (node (lf 131403384971431) (lf 9297861658262689251352) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 900825485033406528) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389304373) (lf 882810542271004722) (lf 8389304373) (lf 8389304373))) (node (node (lf 5838921751) (lf 981891930814890000) (lf 882795693897973796) (lf 5838921751)) (node (lf 66524279136309) (lf 85768349843484) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407790235) (lf 122608834625599) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 107759119622212) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630585349) (lf 3522833) (lf 7231862342004387381256) (lf 4630585349)) (node (lf 121506572181645) (lf 1135014320159031342) (lf 107759119401016) (lf 121506572181645)) (node (lf 1728707) (lf 131954281152576) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1004423672578670604) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3522881) (lf 801717706465624076) (lf 1006739467)) (node (lf 1315106070263537698) (lf 684626311687372816) (lf 990907373722501202) (lf 1315106070263537698)) (node (lf 1663117) (lf 105558753935412) (lf 1663117) (lf 1663117)) (node (lf 7449960527) (lf 1004418176631062564) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 3260781) (lf 846758100785922068) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 6715398552731947221016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 8043708267617806041160) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 107758515421240) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759285257) (lf 89620398997528) (lf 882796790993584166) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 8043681221830785957916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 1004393985495842824) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 122608834904134) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 882780298319167496) (lf 13221798021)) (node (lf 516119) (lf 878307492667850806) (lf 129756868476984) (lf 516119)) (node (lf 98531217821735768226848834) (lf 14362001492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 105013293023252) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3260747) (lf 972886380558991372) (lf 7453250302387237781643)) (node (lf 15503646887) (lf 109960827043856) (lf 15503646887) (lf 15503646887)) (node (lf 1062970471896088716) (lf 119852807913524) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657386792662171752) (lf 105014500982822) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161240211) (lf 3449251) (lf 118757188763668) (lf 14161240211)) (node (lf 33538661834773) (lf 9150404799263056248856) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 981897974504915022) (lf 135804116164807) (lf 135804116164807)) (node (lf 17181909238) (lf 12818645048) (lf 17181909238) (lf 17181909238))) (node (node (lf 972861642219094152) (lf 107212853477404) (lf 909820588183715882) (lf 972861642219094152)) (node (lf 35738222026805) (lf 1134992876326617116) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 1004413776705437704) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 118761350226002) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 7748515291257270468616) (lf 11208351879)) (node (lf 1564815) (lf 105564055797824) (lf 118759873118268) (lf 1564815)) (node (lf 57729259987013) (lf 16912449632) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 118760074805268) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3490135) (lf 8117306064141126238228) (lf 1171471)) (node (lf 837765199679471754) (lf 9150449830861283524624) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893181585) (lf 9298023804341949300790) (lf 13893181585) (lf 13893181585)) (node (lf 7718199347) (lf 860290894329774122) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371656237060) (lf 13086654499) (lf 882795691481956388) (lf 83418980840616371656237060)) (node (lf 31339772796967) (lf 109961632350236) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006106264) (lf 1117024657037197396) (lf 136354006106264) (lf 136354006106264)) (node (lf 16980598971) (lf 891820491177246788) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 12885450816) (lf 118759201636402) (lf 12550627475)) (node (lf 138551351550138) (lf 13422362676) (lf 138551351550138) (lf 138551351550138)) (node (lf 942187) (lf 1004384090159480844) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 129756868477023) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 155653) (lf 17248952513) (lf 1062970465587028060) (lf 155653)) (node (lf 8043618171440365453450) (lf 13423370312) (lf 972880885550907442) (lf 8043618171440365453450)) (node (lf 1564735) (lf 786484) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1004393985764278284) (lf 1892581) (lf 1892581))) (node (node (lf 7305658333200028598407) (lf 3244331) (lf 8117459179931387346952) (lf 7305658333200028598407)) (node (lf 2214830097) (lf 109964249792584) (lf 7453376426261984362564) (lf 2214830097)) (node (lf 110514274869385) (lf 864786790262145070) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 1004423673115541524) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3490139) (lf 7231871355800711905300) (lf 5301985295)) (node (lf 1433647) (lf 79171280338960) (lf 1433647) (lf 1433647)) (node (lf 131955221397648) (lf 9150666024534118629430) (lf 131955221397648) (lf 131955221397648)) (node (lf 16309182643) (lf 1004418177033715754) (lf 16309182643) (lf 16309182643))) (node (node (lf 85772108734610) (lf 878287698908119056) (lf 990882084149461028) (lf 85772108734610)) (node (lf 100617327796375) (lf 10469769244) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 1135024762163822678) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 1004413780731969604) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597575) (lf 3293449) (lf 6051198663690790535176) (lf 1597575)) (node (lf 121506572230805) (lf 16644595832) (lf 909830483788398648) (lf 121506572230805)) (node (lf 17248559293) (lf 12482936890) (lf 17248559293) (lf 17248559293)) (node (lf 7315726437) (lf 891789698409218060) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3359035) (lf 738667308461096972) (lf 13490004103)) (node (lf 1335331) (lf 119859854442586) (lf 972888583474593862) (lf 1335331)) (node (lf 12175328519691862294538) (lf 100062001020980) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 1004406082002976804) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956877) (lf 3228003) (lf 909808493555810324) (lf 9731956877)) (node (lf 1581201) (lf 105563317338136) (lf 1581201) (lf 1581201)) (node (lf 981902380672499858) (lf 981890277923520576) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936099872574701620) (lf 122610043469874) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 12282159251) (lf 10201096216) (lf 972888581192892452) (lf 12282159251)) (node (lf 66524816023605) (lf 7084387479601361141788) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 122610311200831) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 909835989198389318) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 6936723444023752441864) (lf 4630683653)) (node (lf 8117414157133615939732) (lf 109964249595956) (lf 108858631045176) (lf 8117414157133615939732)) (node (lf 97926681115941660810297348) (lf 117661166649416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1062972117002059788) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033385995) (lf 3260741) (lf 118756651499532) (lf 5033385995)) (node (lf 1368103) (lf 9297843639466133225488) (lf 1368103) (lf 1368103)) (node (lf 15906463885) (lf 1116998268757737524) (lf 15906463885) (lf 15906463885)) (node (lf 16175194287) (lf 990882084351082532) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570224147) (lf 3441009) (lf 972885281584218132) (lf 5570224147)) (node (lf 133603213598867) (lf 900803493190074392) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426781003847) (lf 1135017065582329928) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 122609103093816) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 10469531676) (lf 972880884745601062) (lf 10330428900450345582600)) (node (lf 138001394393259) (lf 927827291588378652) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441811996) (lf 105012487716872) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105595) (lf 1004418179181199434) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 990866690986672136) (lf 2617319431)) (node (lf 1319063) (lf 1135014320695902262) (lf 972885284268572732) (lf 1319063)) (node (lf 118211393167559) (lf 16912449620) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820872) (lf 882786897200971796) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887580933094851559428) (lf 3457359) (lf 118756651892748) (lf 9887580933094851559428)) (node (lf 1368201) (lf 131951059927056) (lf 1368201) (lf 1368201)) (node (lf 12322920488879339913230) (lf 1135024762163740724) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 909818390569893926) (lf 1974511) (lf 1974511))) (node (node (lf 29139004465171) (lf 3391869) (lf 747687705076613156) (lf 29139004465171)) (node (lf 33538930286629) (lf 927825092565123096) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 1080977167783559246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 882810542942093372) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 426019) (lf 7305793452179133595690) (lf 1946378251)) (node (lf 68723570860061) (lf 105564793733166) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401457348640) (lf 990896930509520904) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105473) (lf 122609640210514) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548871) (lf 3195139) (lf 129749620686943) (lf 548871)) (node (lf 51129237069837) (lf 688163) (lf 7453367409167124955186) (lf 51129237069837)) (node (lf 516143) (lf 105565330604086) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 801717705861644300) (lf 1876131) (lf 1876131))) (node (node (lf 40133315338245) (lf 3440943) (lf 990866691792273416) (lf 40133315338245)) (node (lf 4362346521) (lf 981897981551394894) (lf 8707755023276515573828) (lf 4362346521)) (node (lf 14564270277) (lf 1135002771930906670) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234301610) (lf 1062954525352886292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3244381) (lf 6936741465019331723284) (lf 13892706443)) (node (lf 11142328850567594819598) (lf 1116971880478933008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 9298059835337991585850) (lf 63228026200147) (lf 63228026200147)) (node (lf 8389550165) (lf 105014769811498) (lf 8389550165) (lf 8389550165))) (node (node (lf 1237015) (lf 107212047810576) (lf 8117414159328276348964) (lf 1237015)) (node (lf 855784546461073558) (lf 783712100559470620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961242) (lf 1135039055815114848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067565) (lf 118760410701892) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1335443) (lf 3244301) (lf 7231790284410349322248) (lf 1335443)) (node (lf 88521223348365) (lf 878301994572759086) (lf 103361072824376) (lf 88521223348365)) (node (lf 565315) (lf 138550948364346) (lf 565315) (lf 565315)) (node (lf 893029) (lf 945860934504169484) (lf 893029) (lf 893029))) (node (node (lf 13490004101) (lf 3277117) (lf 738667311682322444) (lf 13490004101)) (node (lf 417827) (lf 136352529055840) (lf 990900776652734534) (lf 417827)) (node (lf 13893197963) (lf 864793387331960884) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 891817740586237988) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940489) (lf 3178857) (lf 81370840236052) (lf 9731940489)) (node (lf 1466419) (lf 117657945423896) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 1135012667535818816) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 122607492726834) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 837753098071392280) (lf 990910676283916324) (lf 14429905047)) (node (lf 11511308769138242387992) (lf 9150422815860589019164) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 53332555816989) (lf 630578720997998600) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513899808129212) (lf 118760544133190) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 765686710423339016) (lf 11074084997)) (node (lf 270359) (lf 119859854393396) (lf 1062960569982206008) (lf 270359)) (node (lf 1026930679425286276) (lf 136352864600136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 860278798225293332) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3211591) (lf 972880883000770572) (lf 11476770955)) (node (lf 56628540137479) (lf 702640713149677584) (lf 56628540137479) (lf 56628540137479)) (node (lf 1941725) (lf 109957605818420) (lf 1941725) (lf 1941725)) (node (lf 16040911023) (lf 90166933577764) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 3539313) (lf 891794097059708948) (lf 10134659219)) (node (lf 1089973376418857106) (lf 1080947480969248792) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12618104422856248672278) (lf 9150566955237920948296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 14497079352) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 878301993364799516) (lf 972885282792177702) (lf 88520954912905)) (node (lf 138001260044443) (lf 1080949679992766492) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353181) (lf 882810539452432392) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 990902975072010314) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 7305757404690416893960) (lf 2617434119)) (node (lf 1269911) (lf 963877535123947578) (lf 972886383780216892) (lf 1269911)) (node (lf 118211393151111) (lf 138552827412566) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255283307) (lf 1004411578487455764) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206980094371930116) (lf 3227987) (lf 6567779561946705330196) (lf 1206980094371930116)) (node (lf 32438747488267) (lf 864770297587728400) (lf 32438747488267) (lf 32438747488267)) (node (lf 16040714439) (lf 138546787385396) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 122610043371558) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 3383707) (lf 801730897383931940) (lf 46732801155093)) (node (lf 3825639461) (lf 1134990677303361560) (lf 3825639461) (lf 3825639461)) (node (lf 119311441666201) (lf 119853210615892) (lf 119311441666201) (lf 119311441666201)) (node (lf 8255332411) (lf 990896933999181884) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107127827) (lf 12215148598) (lf 909820590197129258) (lf 6107127827)) (node (lf 68723570810909) (lf 11677728814) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 74773770788872) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 120960776134748) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 6567671468958578475016) (lf 1106053)) (node (lf 51129237020685) (lf 14362894422) (lf 891810589734125618) (lf 51129237020685)) (node (lf 1564847) (lf 117659958689846) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 122604942196748) (lf 1892515) (lf 1892515))) (node (node (lf 9740205138888510980100) (lf 3162419) (lf 666609714423037964) (lf 9740205138888510980100)) (node (lf 6510092321) (lf 119859854393428) (lf 972892981386952772) (lf 6510092321)) (node (lf 972888033719779464) (lf 7379562416274619760686) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429788193594314408036) (lf 747687704472633380) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7600842263877932630150) (lf 3408225) (lf 7231925398996240449556) (lf 7600842263877932630150)) (node (lf 11745419407) (lf 6862891440528599253016) (lf 11745419407) (lf 11745419407)) (node (lf 63227757748243) (lf 7600959383852160712768) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121000021) (lf 105015306289202) (lf 8121000021) (lf 8121000021))) (node (node (lf 5838675991) (lf 927848735286345744) (lf 7748515306650433257508) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 900805692213329948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 122605479125012) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389500989) (lf 990899676537126980) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 872488965) (lf 3440913) (lf 6567779555349635563528) (lf 872488965)) (node (lf 121506840682637) (lf 963877534318641198) (lf 945863679390810168) (lf 121506840682637)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 827429) (lf 118756651819020) (lf 827429) (lf 827429))) (node (node (lf 13490135177) (lf 3440961) (lf 7305658327697637818380) (lf 13490135177)) (node (lf 1466531) (lf 1135043458626453624) (lf 1062960569982451786) (lf 1466531)) (node (lf 1663173) (lf 1135009369000722484) (lf 1663173) (lf 1663173)) (node (lf 7584211047) (lf 909817291058266148) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187977) (lf 3506539) (lf 7453331363877431509012) (lf 1187977)) (node (lf 63225878470707) (lf 136349643374616) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 1135012667535917120) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 122608163455032) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759301641) (lf 83568521142296) (lf 1062939679261524004) (lf 31337759301641)) (node (lf 67623924949035) (lf 864776896805077020) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 860277697908342792) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 1004423676470984774) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 7305712368694143107080) (lf 13221601413)) (node (lf 221199) (lf 138546787147828) (lf 1062964968028782648) (lf 221199)) (node (lf 43435608825863) (lf 13825212494) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781927) (lf 860285395295158292) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3162443) (lf 7748515293456293724172) (lf 11476885643)) (node (lf 11745419399) (lf 100065222246416) (lf 11745419399) (lf 11745419399)) (node (lf 14832672909) (lf 113256140750900) (lf 14832672909) (lf 14832672909)) (node (lf 62129856946281) (lf 1062972118612672548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 3342709) (lf 945837292588253204) (lf 12013723795)) (node (lf 31339638579221) (lf 819738700702728216) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 9150666034429723279432) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121032761) (lf 120959097602104) (lf 8121032761) (lf 8121032761))) (node (node (lf 720660063086346376) (lf 107212853379100) (lf 801734195918815274) (lf 720660063086346376)) (node (lf 9224227824150619963546) (lf 981870487116922908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 1004411577682149384) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 122609103339594) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 8117414143935113560072) (lf 10134560903)) (node (lf 1237135) (lf 927848738507571264) (lf 8117513251714218213436) (lf 1237135)) (node (lf 8486466154191170060422) (lf 138553095848026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266891) (lf 945860935041040404) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537279629) (lf 3408215) (lf 7305649324896429572116) (lf 10537279629)) (node (lf 10994736874783047434250) (lf 9150404794865009737744) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695945) (lf 864791190456238134) (lf 1695945) (lf 1695945)) (node (lf 7986896947) (lf 1062972118746890278) (lf 7986896947) (lf 7986896947))) (node (node (lf 83418980840616371656237074) (lf 3539327) (lf 972875387053162532) (lf 83418980840616371656237074)) (node (lf 4094074901) (lf 100066027552796) (lf 4094074901) (lf 4094074901)) (node (lf 119311374549144) (lf 131948912312404) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980599027) (lf 122608163815484) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 13087752250) (lf 1062942977796407338) (lf 10537361547)) (node (lf 139100906021021) (lf 12214255668) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 1062972116733624328) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 14496366687) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 7305541231908302716936) (lf 1597573)) (node (lf 85837127663781805736280084) (lf 16107462768) (lf 945853785262669874) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 138550679928886) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 882810539720867852) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 3506487) (lf 972858892767887372) (lf 84122371432583)) (node (lf 10805780625) (lf 138551552344148) (lf 990910678431400004) (lf 10805780625)) (node (lf 58829979607051) (lf 837769590141796404) (lf 58829979607051) (lf 58829979607051)) (node (lf 1639378441399517284) (lf 1004400584444756004) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1224988445433233416) (lf 3514795) (lf 801722104512135188) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 95667712540696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 9298059838636526469184) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172049240148) (lf 891817741525762098) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 10268893331) (lf 107212048171024) (lf 8707745998485074772004) (lf 10268893331)) (node (lf 35737953558553) (lf 1134992876326256668) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 122609103093823) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 122608700686404) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 7305649318299359805448) (lf 1409392645)) (node (lf 121508719730837) (lf 107214597963828) (lf 1062957271447273528) (lf 121508719730837)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 105012756545548) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3547567) (lf 846753699786588172) (lf 2885787659)) (node (lf 1315106069256880132) (lf 7084234350616960499728) (lf 1062964968028962898) (lf 1315106069256880132)) (node (lf 14832722117) (lf 963875879145439284) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 118760074936356) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 3309933) (lf 8707709960891962720276) (lf 1812111379)) (node (lf 92487031319405306755432466) (lf 7084333434206809341976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241820693) (lf 927851480844189768) (lf 6241820693) (lf 6241820693)) (node (lf 16712130775) (lf 122608700391480) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 107212585041944) (lf 909818389160460326) (lf 10330320810210796666888)) (node (lf 103916399648939) (lf 900805693824106524) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441861204) (lf 1004396184519131144) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 1062958376529264710) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 891787497708126216) (lf 7231862348606289805445)) (node (lf 778263) (lf 927848737836482614) (lf 120953259130936) (lf 778263)) (node (lf 98530627489893313900199942) (lf 14630469716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 81370236256276) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155085) (lf 3293515) (lf 8117459182130410602508) (lf 1155085)) (node (lf 100617059360903) (lf 113259361976336) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 6443139124) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 122606687027238) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161436819) (lf 3187075) (lf 990873288862040084) (lf 14161436819)) (node (lf 4094074931) (lf 864774697781821464) (lf 4094074931) (lf 4094074931)) (node (lf 118211661586583) (lf 113256140800078) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477912) (lf 14966128696) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 972865490711134344) (lf 1080971123422527516) (lf 118758664765482) (lf 972865490711134344)) (node (lf 35738222026781) (lf 9298275991627431346204) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 1004418174752014344) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 118761349439570) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 972885280778911752) (lf 13355835527)) (node (lf 1826959) (lf 107215269396544) (lf 1062968271932588092) (lf 1826959)) (node (lf 40136939708425) (lf 136355548954736) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 118757188689940) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 3539287) (lf 738671709728833556) (lf 3154255887)) (node (lf 1053944579064422562) (lf 9298023783451228373008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1974473) (lf 963870381587464246) (lf 1974473) (lf 1974473)) (node (lf 16577880275) (lf 882810541734133802) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 107215269134371) (lf 891802890870915108) (lf 86321931657363)) (node (lf 65424633258023) (lf 113260167282716) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 1135039055815114836) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 891820484734795844) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 13087801408) (lf 990889780730855474) (lf 14698111123)) (node (lf 1135012671898730652) (lf 13825065012) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876579) (lf 860277698176778252) (lf 876579) (lf 876579)) (node (lf 17249050865) (lf 129757339123820) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 286725) (lf 1157563659344281792) (lf 1062972122370768988) (lf 286725)) (node (lf 1286173) (lf 13825761358) (lf 8117414167024857743410) (lf 1286173)) (node (lf 532543) (lf 16107044916) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 860280996711710732) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 3309867) (lf 8707754990291166740488) (lf 1122313)) (node (lf 4362346525) (lf 1080973874818842696) (lf 7748524331441874059332) (lf 4362346525)) (node (lf 14564270279) (lf 900815587817979950) (lf 14564270279) (lf 14564270279)) (node (lf 16846250187) (lf 105013293416468) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3539291) (lf 7748380189865518874644) (lf 9731956875)) (node (lf 25841409253391) (lf 1116971880478834704) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 9298276005921082507318) (lf 1728595) (lf 1728595)) (node (lf 1126035163082014898) (lf 118760074985514) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 83572884127876) (lf 10939924496) (lf 90166933258276) (lf 83572884127876)) (node (lf 135801968418983) (lf 131951865233436) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694859) (lf 1117012562409160794) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 945863686705791044) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3326217) (lf 6567707497755597504520) (lf 1204363)) (node (lf 103914386186381) (lf 16912769148) (lf 945859281344233528) (lf 103914386186381)) (node (lf 17248559265) (lf 12483035194) (lf 17248559265) (lf 17248559265)) (node (lf 860261) (lf 1004411577950584844) (lf 860261) (lf 860261))) (node (node (lf 9731907717) (lf 3391803) (lf 7231862344203410636812) (lf 9731907717)) (node (lf 303139) (lf 1080983770423492698) (lf 972892981521170502) (lf 303139)) (node (lf 99740291233317385788735498) (lf 1080963973643681844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 882810541331480612) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956873) (lf 3260771) (lf 945837291111645204) (lf 9731956873)) (node (lf 1974465) (lf 109961363914776) (lf 1974465) (lf 1974465)) (node (lf 1089988771729391762) (lf 105559559405632) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936103171109584948) (lf 990896933328093234) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 14429642899) (lf 13087473688) (lf 909817291662245924) (lf 14429642899)) (node (lf 66524279119897) (lf 7379535384781250838556) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 14966128703) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 909835982755938374) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 765686707202113544) (lf 4630814725)) (node (lf 8117414157133615939724) (lf 113262784528436) (lf 118760812396600) (lf 8117414157133615939724)) (node (lf 11953940565910645915652) (lf 119860189937736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 860277698713649172) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3293509) (lf 990868890009927692) (lf 5033517067)) (node (lf 30239724199943) (lf 85771570872336) (lf 30239724199943) (lf 30239724199943)) (node (lf 1810629) (lf 1135012667535654964) (lf 1810629) (lf 1810629)) (node (lf 16040943823) (lf 1004423674189283364) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422773267) (lf 3457393) (lf 8117450179329202356244) (lf 3422773267)) (node (lf 837769598262853778) (lf 83568521281560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 8043744296414825070664) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 115461539381304) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 13087506460) (lf 8117414160427787976742) (lf 84122774184073)) (node (lf 138001394393243) (lf 963856087936303132) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 122604673761288) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 118760813355082) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 74773770469384) (lf 4764803079)) (node (lf 1319055) (lf 900827140340645946) (lf 8117450201319434911804) (lf 1319055)) (node (lf 127008023060679) (lf 14362083414) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 1004410478975811604) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1206973497100812292) (lf 3490127) (lf 990868890815528972) (lf 1206973497100812292)) (node (lf 1351817) (lf 136349106503696) (lf 1351817) (lf 1351817)) (node (lf 13893198023) (lf 119853210615860) (lf 13893198023) (lf 13893198023)) (node (lf 17248952557) (lf 1004413778718703654) (lf 17248952557) (lf 17248952557))) (node (node (lf 46731190509587) (lf 3416479) (lf 765702100364902436) (lf 46731190509587)) (node (lf 33538930286613) (lf 1116976278525345816) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061472918) (lf 1135020364117311566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 1004418178241675324) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 1335348) (lf 882798992432857130) (lf 3959660571)) (node (lf 35738221977629) (lf 109962840309806) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 990866691188293640) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 1062964973599031378) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 129757338239080) (lf 155659)) (node (lf 18143888187405) (lf 1335380) (lf 7748515314347014651954) (lf 18143888187405)) (node (lf 1581247) (lf 109963377180726) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1004400582834143244) (lf 1925351) (lf 1925351))) (node (node (lf 40133852274697) (lf 3457327) (lf 1062924286098735112) (lf 40133852274697)) (node (lf 6509830169) (lf 113262784675918) (lf 7748542345840383574084) (lf 6509830169)) (node (lf 13490495625) (lf 7084369475098456277038) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1062930883168428052) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3277149) (lf 7231889370199221420052) (lf 11745222791)) (node (lf 11745452199) (lf 1134986279256850448) (lf 11745452199) (lf 11745452199)) (node (lf 63227623530515) (lf 927843784262795322) (lf 63227623530515) (lf 63227623530515)) (node (lf 8389550133) (lf 122606955855914) (lf 8389550133) (lf 8389550133))) (node (node (lf 1677910035) (lf 878301992559493136) (lf 846766896878944292) (lf 1677910035)) (node (lf 1107989974220161190) (lf 819740897712701468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357895706) (lf 1135043453861691488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067549) (lf 118760409915460) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 1597587) (lf 3293453) (lf 7305577260705321746440) (lf 1597587)) (node (lf 103914654638229) (lf 878304193596047406) (lf 1062952873400696888) (lf 103914654638229)) (node (lf 581699) (lf 109964048269376) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 945832893937762316) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268844169) (lf 3350935) (lf 6567788564747913576460) (lf 10268844169)) (node (lf 1351843) (lf 138551552344160) (lf 1062958370959196230) (lf 1351843)) (node (lf 15772377291) (lf 900822184887795764) (lf 15772377291) (lf 15772377291)) (node (lf 1135039063399416036) (lf 891802892548751396) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940489) (lf 3211625) (lf 1062930883168108564) (lf 9731940489)) (node (lf 32439284441139) (lf 119856968712216) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820755) (lf 9298122889031309770816) (lf 6241820755) (lf 6241820755)) (node (lf 8121147479) (lf 1062954527366152242) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 878304192119652376) (lf 118758262505508) (lf 1253401)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 1004379691844468744) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548160517701820) (lf 122610043633734) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 801715504221143048) (lf 13221568645)) (node (lf 270351) (lf 13087014964) (lf 118761349333048) (lf 270351)) (node (lf 1630279) (lf 138551887888456) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1004393986301149204) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3260743) (lf 846753702739410956) (lf 13624254603)) (node (lf 10847144907794593103878) (lf 9297861653864642740240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1810573) (lf 1080973869248479284) (lf 1810573) (lf 1810573)) (node (lf 16040714415) (lf 122606553202724) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 3178869) (lf 909808495569223700) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 1116976278525083672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 1080973869248675912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147497) (lf 14496292920) (lf 8121147497) (lf 8121147497))) (node (node (lf 119307817394325) (lf 878304192388087836) (lf 882796793409601574) (lf 119307817394325)) (node (lf 7010609527555859234970) (lf 1116978477548601372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944732) (lf 882780300131205128) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 1004423676739420234) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 7453331357280361742344) (lf 4764917767)) (node (lf 1269903) (lf 981891933633462330) (lf 8117459208518689669180) (lf 1269903)) (node (lf 8486466157489772093634) (lf 14630518874) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 909832138022010900) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940491) (lf 3277139) (lf 738671706507608084) (lf 9731940491)) (node (lf 58827831894059) (lf 79170474770448) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893165199) (lf 7379562420672666271798) (lf 13893165199) (lf 13893165199)) (node (lf 974963) (lf 1004423674323501094) (lf 974963) (lf 974963))) (node (node (lf 46732801187861) (lf 3441023) (lf 6936777502612443775012) (lf 46732801187861)) (node (lf 3825639445) (lf 9150666008041444212760) (lf 3825639445) (lf 3825639445)) (node (lf 136903762043033) (lf 1080983764853276756) (lf 136903762043033) (lf 136903762043033)) (node (lf 8255266907) (lf 1004423675799896124) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107127819) (lf 13087719478) (lf 945849387216158762) (lf 6107127819)) (node (lf 11658900736126696718364) (lf 131953073193006) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 876645) (lf 122604674154504) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 120960775348316) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 630578718380752904) (lf 1138821)) (node (lf 51131384569877) (lf 14631329882) (lf 972888582132416562) (lf 51131384569877)) (node (lf 1581121) (lf 12214599734) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 860290892316508172) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143286557491204) (lf 3277107) (lf 6936642381429482881036) (lf 9740205143286557491204)) (node (lf 10805813401) (lf 13087014996) (lf 8117513256112264724548) (lf 10805813401)) (node (lf 1663051) (lf 9150449847353957941294) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 1004393987374891044) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3440993) (lf 7305712375291212873748) (lf 1187857)) (node (lf 16040452263) (lf 7084252369413516525592) (lf 16040452263) (lf 16040452263)) (node (lf 63228026183699) (lf 900825484228100160) (lf 63228026183699) (lf 63228026183699)) (node (lf 8120868917) (lf 122607492333618) (lf 8120868917) (lf 8120868917))) (node (node (lf 3691175955) (lf 107212048072720) (lf 972885282657959972) (lf 3691175955)) (node (lf 35737953558581) (lf 85767544537116) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 122606552866852) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389369917) (lf 1004423676336767044) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 738665109437841416) (lf 1409359877)) (node (lf 121508719763613) (lf 107214061436974) (lf 118760409694264) (lf 121508719763613)) (node (lf 1630403) (lf 119859653066816) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 122610043158540) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 3473729) (lf 801717703244398604) (lf 7379382255801213173892)) (node (lf 1351717) (lf 5756068777307456864272) (lf 990910679370924114) (lf 1351717)) (node (lf 1810635) (lf 900825483422728244) (lf 1810635) (lf 1810635)) (node (lf 7584211023) (lf 1004413778584485924) (lf 7584211023) (lf 7584211023))) (node (node (lf 1319057) (lf 3178861) (lf 972880883537641492) (lf 1319057)) (node (lf 63225878437907) (lf 138548666662936) (lf 63225878437907) (lf 63225878437907)) (node (lf 5704933397) (lf 9150666030031676768320) (lf 5704933397) (lf 5704933397)) (node (lf 7986667575) (lf 107756703440952) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 107212584943640) (lf 801731996895559718) (lf 18143619751945)) (node (lf 67623924883483) (lf 9298023790048298139676) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555767837) (lf 738665112055087112) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 108864469794886) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 801715507442368520) (lf 11074183301)) (node (lf 778267) (lf 138551552344116) (lf 120960775323704) (lf 778267)) (node (lf 56630687948871) (lf 136353267253326) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 1004400583371014164) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3195211) (lf 972885281047347212) (lf 13624369291)) (node (lf 15503581351) (lf 102264245534736) (lf 15503581351) (lf 15503581351)) (node (lf 15906414733) (lf 1135020364117164084) (lf 15906414733) (lf 15906414733)) (node (lf 70926084186217) (lf 860280998456541222) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161207443) (lf 3252619) (lf 8707809040083765051412) (lf 14161207443)) (node (lf 3825639475) (lf 819738701508034584) (lf 3825639475) (lf 3825639475)) (node (lf 135804250415303) (lf 9298276015816687157320) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259417144) (lf 120952655151160) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7969714099905612644488) (lf 963877533110681628) (lf 846770192461004842) (lf 7969714099905612644488)) (node (lf 9224227823600260169882) (lf 9298140883638609985564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 909832137216704520) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 1062960569982378058) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 846751503716155400) (lf 11208302727)) (node (lf 1564823) (lf 107215269298240) (lf 945859282820808764) (lf 1564823)) (node (lf 8486466157489704943750) (lf 16107044960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 945837291984273428) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3424599) (lf 7748371182666264117268) (lf 10537246853)) (node (lf 10994736881380117200906) (lf 864770298930003984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1974479) (lf 8855301946572114755638) (lf 1974479) (lf 1974479)) (node (lf 8255332435) (lf 105014769418282) (lf 8255332435) (lf 8255332435))) (node (node (lf 83418980840614172431630340) (lf 1597475) (lf 8117369123332002562084) (lf 83418980840614172431630340)) (node (lf 3557072917) (lf 102265050841116) (lf 3557072917) (lf 3557072917)) (node (lf 136354006220952) (lf 136347495694420) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980599019) (lf 1062954528037240892) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 12885426211) (lf 846774590507515954) (lf 12550643867)) (node (lf 139101174472861) (lf 12482723892) (lf 139101174472861) (lf 139101174472861)) (node (lf 843843) (lf 860268902083624972) (lf 843843) (lf 843843)) (node (lf 8657969217) (lf 14967046248) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 7748263089678137262088) (lf 1138823)) (node (lf 85837127663781805736280076) (lf 16107724912) (lf 990910677223440434) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 105565599039546) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990819) (lf 882782499154460684) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 3522871) (lf 8117234002149041668108) (lf 9731907719)) (node (lf 12953329817) (lf 981902379597906006) (lf 118760409989188) (lf 12953329817)) (node (lf 12175328519692063694914) (lf 864791188308672564) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868452) (lf 105014366765092) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1224996691971784716) (lf 3539297) (lf 846758097833099284) (lf 1224996691971784716)) (node (lf 1581231) (lf 10200973336) (lf 1581231) (lf 1581231)) (node (lf 133605092909203) (lf 927847081992372288) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172049240116) (lf 909832140035276850) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 10268893319) (lf 1080971122617221136) (lf 972886382169604132) (lf 10268893319)) (node (lf 66524816023607) (lf 6863008536317934354460) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 122609640030271) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067049149) (lf 1062957277017636932) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 8117306057544056471560) (lf 2483134469)) (node (lf 121508719730829) (lf 107214866432052) (lf 945864778902454328) (lf 121508719730829)) (node (lf 11953940565910847266882) (lf 138551351017536) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 129757741613220) (lf 76972794044428) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 5033271307) (lf 3178821) (lf 882782497342423052) (lf 5033271307)) (node (lf 10773348927598900822020) (lf 8043465042451602014224) (lf 120960775422044) (lf 10773348927598900822020)) (node (lf 13624713357) (lf 981890277923356724) (lf 13624713357) (lf 13624713357)) (node (lf 16175194347) (lf 118758262431780) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 3342701) (lf 7305793440084505690132) (lf 3422724115)) (node (lf 102816619585683) (lf 9150368770466037219352) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704818709) (lf 981894675970031688) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 108864469516344) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 1080971123154092056) (lf 945847186716295206) (lf 10330428900450345598996)) (node (lf 103916399648923) (lf 9298059818845317169180) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839366271999406669852) (lf 860285394489851912) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974959) (lf 1062958370959122502) (lf 974959) (lf 974959)))) (node (node (node (lf 1105927) (lf 3408159) (lf 909801896486043656) (lf 1105927)) (node (lf 778255) (lf 107214598209590) (lf 1062970465587003448) (lf 778255)) (node (lf 98531217785703672605851654) (lf 786516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 122605479067668) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 15944059559947) (lf 3342667) (lf 891789699013197836) (lf 15944059559947)) (node (lf 8486322024707295297670) (lf 9664364560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 131948912214068) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723048) (lf 860290894061338662) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 8707854076080038838292) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 8855301930079440338968) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 1117005965339295822) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712122584) (lf 129755190755384) (lf 16712122584) (lf 16712122584))) (node (node (lf 972865490711117960) (lf 1135014318951071772) (lf 93465468141610) (lf 972865490711117960)) (node (lf 68723839311931) (lf 11677368366) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 118760074706952) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 122610043732050) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 8117450172732132589576) (lf 11208417415)) (node (lf 8191210140627507527822) (lf 1080971125838446656) (lf 990895279094595644) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 138554572243056) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 122610043224084) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3359067) (lf 6567788569145960087572) (lf 5301739535)) (node (lf 1053937981793255562) (lf 900799096754339856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1646737) (lf 100062001266742) (lf 1646737) (lf 1646737)) (node (lf 16577880243) (lf 1004410480452206634) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657349) (lf 13086916643) (lf 909817289648832548) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 10469670940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1135043453861691476) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1004411581708681284) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 13422362659) (lf 97863514652722) (lf 12550627467)) (node (lf 1135012671898730652) (lf 688180) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942147) (lf 738667311078342668) (lf 942147) (lf 942147)) (node (lf 17249050817) (lf 120959097700444) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p38852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206443882bea6eb0b9c8c18047054e001c311860d0c1600c49ba88c7103221c415f837727054e161038178a7070d84894815123f54dd62169337088e44a42998153249d12fe3388698813f0a7c0ec40078c1a182c00a8021097e4dc492d800724524dd431e92370082011486291290472027c07c5375897e460c01f90c526e2496c003937524514dc631d86392306011c91b4007a6e2477425f80792482191403b91c100ea01cc02f8021002a3d347a880072706460a003c67100060aa4311860d0c120dcc15d8869101621d4440889505a20bdc0038379075e0d3c8fd537180ee47041548623270a460c1b9937105754e1625f807500e600547a68f51270718f491b8041008a4314894812d270303e4110822d04fd4dfe03a8073002a4ddc9bec3c304fd4dee3118443117e202c490863b24b6180c9bc86f30f2a47ec9ac9228a6f3110c34e934191864c864ab8938897f12fc03b91c1057a48dc9909340a6eb01d403980151e9a3d449ba5377846604ac07c5375825a03e4119822704fd4c8603b91c1055201d40398021002a188c30686091e9a3d4415f837706e60d84894922923f60d341de83bf23ba09fc99f81cd045e4c8486242bd8552188c31e82bd23054dce31e9182897f008402f807924824dcc91b863924b621a44058921110221d403b91c10552191421786230c1a1824168837926e2477433886030de647ec1a783af05ee02f406390c5097e491a9b9c8711032231c434880b1196191421786230c16182423d8461088a150c2998527249d4dc6303860d00f249043228077238221a4405887500be0aa4167830505fd4dbe3ca8724a6db21c440c88c708854d4e9a98880a69b11e49a6536b918e20649b4c87125994d9e26e84e724821914033845ea6cb20544a88724a6c7188c96653618d1e0ab431186f30c7e180c9afc64726bb0b848e0535b8e9206b41c853598c1a18241de834ca69b4d649a69246a6b349649ad9359118e206443888bf1016235421686230c0a02e4015801f002e3d347a8847b09024904831847308ea137408684a30bfa19dc33791dd24b6035431d9183026a02dc0d182bf04fe0ddc0e69128a6b73d347a88041008a00ec862912920c64cf6065933ca6b310b43118447266e14e4299912924ae493c9ac802b0c12009c29482010a4e181400f80171e9a3d44239855d021a09fc1188188a6b3490423d9258a6af493c9a8c5910a514d3e1558605017218f431d923724b2496c216867126a24314067924726ae110c45f880b11aa4d3a9abc0cf248e032c21680b90056007c7a68f5108f61204920906308e64cf426e912909464cdc9aac8d526a7257445f5351a4b218f491b86050056007c9a9847b248211cc273801f002e496431e923726a61814015847b248211cc27780dd085a0bac1558027248e4d4499b80db225207d40c453538c76496c338863d246e10b4155844311864d44409924712721a743c984b724ad4d4645f880b11aa02e433b934f894a128c2be84dd0c0a007c01584732482182445f880b1242009c92c86450c061bc49a3534d8c0a00ac00f925908f649049a5c4e708e54d2631c925b0cde10c43118609017200ac01384c724ae1e4c993893710162354252857d0afe4d1e294924ea68b0854075534391aa2574434534185ce460a99fc041055618dc15e533d803e005c064812f267202da99dc42d266e44a401380171e9a3d4421f84430a72010401d9257218a418c11d80c903064ce60e681c704fd4cde31980450a7e111a99ac7030f0a0d32999c537028205e2998c63506ee0b02997c749035a1592996c28904c2179c42e896d12254cae0bc932990de20fe4a0883e831703ac46a895d105106160c5801903091a7e06680f88d371a7c2f7869aa64f19bc34e53258f060f42991c0cd061e0bfa990c181004e4c7c09880f8a63f053c0a6827ea62b19a443fd31510e91ec62ef86cf09e51ebe3d787c50f61207640e887e91a3244446852fba5f6220298ec7c30dbe25ac98dc96d12854c664ae88d4a60b202c4654007800e00141ae9304a62f232c98ac95d12594c4e4ae8880a623009c0c4530f919a235a97fc67125fd4c3600380030ce20bd2985c1a304fd4c26170910491df20544775307901e24ba982c3b10de60cf244bc815112d233640788cca60718f49775301886a113297fc9370d394bf634e88d525f7257449b52f98fd21b7a43bc95f10ed4bde0a8818891bb206446e52f5886a121c22652f392ba21d2978c95711094bbe15782c2a5db191c33452eb82a60622974c91925cf252441b52e5834e06ac01852e38352069401852e1833e06740184cf98ef207e42d04b5b81fa048220fc407083d029e0a8834a813f027c053803096a72d6c67c83a707362d4a67ccb5b19f20e645b04b5b874a0e5c1d18b5aa5bf0ac418c82faa5bb48dc296924ea5b711d427a8476a5b309941368246a5af0a5c0d081dca5ab1f343e58225046209fa969c26704de091a968c3732309420e23d848121054b3615382bca5970ac4308834105bd4b2696592cd25914b2e1b492caa59f1f343e281f707a54b361ab836d22dd4b2696492cb86ba0dcc8b652c9a2f20d848fb49c187460e944e052c780f601fc13f502580a20622809d013204a00d401c9090a04b404c812803f2021404e01b803d0086404a962c2950839) (ReplayFast.packedGroup 6 0x17a29c7c62d271d4e2e3188671055602f49c682f5262621a29c4d34b0ff61f8a9bdc4370bbe177423b4895818e0bd20efc95d1129076e0ed826503bd4dce0ae852a86ff102c1bf53719016230249cc40712714db601d8442a6cf1774972803103e609fa9b1c96d11154d8648a935f92ce214a9abc29f26a3068c0ee534f8fea174c35b84e5269b1b7c98d88e0a6971ddc3ba8620a67f1de42e587aca67722e448dc91d123524e614a8420925f068414f81dc90eb1dc40f883b884971c140ae834a84930924131824a902b180c40a869c90430d8c29f813f02f10afe31582be90331934038846090270254407c86b1017257c41045ff80a208e40c44007a4b2001c40582e9000e418c40591832676188c407863924b64b344368813127217fc9239389264d203e00390631016460c153933b0c46183430492370c7e203c40c82bf06ee0dcc1b09129245247ec0a8834d06960ef40d691dd267e431402882390302077414f86ad080520660039063246e120499d85ff248e10c4311936c901f001c83192370902202c31f9183054e4cec2ff92470862188c35688750886490424a88c1118e19144078819125e21c433482bf26931c4c38b8d4490eb182c302808325b5202e00390630c7a48dc240933b0bfe491c21886230c76496c22188c3102624e4337880b10ea1a52405c623000e418c99d85ff248e18ec92d863d246e12042188443117e202c49088c1101e24bc9ae82a90c8e4e5c38486688ec71dec3f1475f8ec61f1c3af4875a69618ec92d800720c618f491b8481267617fc92384310c46110c45f880b124221d4306860905c24d248e0865b00ca0b449cb83790de64e541a591faa6970aa49ae53498c46001c831933b0bfe491c218863d246e120422188c1101e24bc9af8668a67700ec01c9373246d17fe2ff842d119523563fe87a68bff17fc465c4b5246d2206990886c8bff17fc00390630c16181c2408881117e202c46588d526ce12ca46ac4b711aa001c83184811102230c409890d267644a425c857d24ae496c3c985c3042a4d1e25d90c4a67715f425b925711aa17fc0039063090222044618813121a23044078821117e202c475843d097218fc99d8139272a054c28e924ea677001c831860d0c1618ec02b925b00621e4c02f85c3012e081c0d78180908b23cc4b6884491ab14fc29c85332252495c9278153269d220631184428bff001c83186230bfe48dc240933b000e418c06790c5006a188c463881910e2220492d863b259a460a440c8bf1016248444085ff246e10b406c91dd055602e4013867126ae4d848fd45ff800e418c06790c5006a03648ee82ab004e007c311860b0c0a18f431c918324b619c4966886910da202c409892112720af492b85ff249e10cc37886030c8a4904241934a8bff182c3049350857b1e4c34e40078c1a182c30486051e9a001c00f802701720af42fa85fb0c021bc4379924f23f617fc91b863d2306235492380d9019e4774862803f26c621a4405887511020bdc17283af23820d3c1bc82d100e2490424284750aba156c1c948d5800e17fc9a492368bff0af4378924f0bfe17ec00380b9004e188c305860926f6495c29c934d087e22fc40588d5268e43140679371248d4dee9bd84b7248d4e0e98288bea6f7001c15e86f1249e17fc2fd80b9004e188c3058609269a4cec45f880b11aa4dc6252857d0a514d5e306860926e14d1e21e82bd0de647ec30085ff0bf617d400380b9004e188c3068609269a4d1c99d863f117e202c440935723ba4dc617b83af06994d5e020937aa69f182c304853326ad0af615e925b268f188c0038639246e4d3499d88c7103221c431d918326e24b3215ec0070c460af48c1863d246e10b49a6933b117e202c4909347248e036406791dd218a0aac33880410c0619149a7848924814cee216844300824314065933aa68f19bc00382bd230618f491b842d0172009c00f862311aa248425184dd27164904322847b0c064d1c9c19229271f1e5434e538b8c1618142448472a7070aac15691dd26b247ea9a3c42d0172009c311860b0c1224dc49c880b1026235446184a5087e15f42999346857b1a3c00382b70c7e4d2415e53758c06205649b895d12410af6923938f000e033c862803f01b24774338868f056e18fc153801f0c46182c3028647259a21a440589210c0610bc9208485095a11ca003c6230c1a182c00382e723060a9c9c19375246e18e4027925b00624e2c8948043272a0b948e08647057a21a4437880b102a24844a8939124ae4e4c9cbc4310cde180a9cac6f10de6493c0ae91faa7231e4c29e8724a717001c306860b05ce460c9c19375246e013c0188139054e188c303815123f61bcc15d88691016225419e83af27224774181938b061e47029c5c00705ce460c9c1860d0c164dd491b804f006205448fd82a70de6188c31c925b057621a44058153249e4e2c2979257124210cc32386030cde4e4e25e9246a7230b9c8c182a7000e1834305938326ea48dc027803102a247ec37986230c72496c15d88691016054c9278921086619c43018647271f0b948e042bb854e0aea9c6c2a7007e0b029c5c86f102a254439293898f26131c92b53878cde1a629c1c60d0c160ddc1b0912923f6012c0a88030a6eb0b9c8c18047085a0a9c3119375009644a41bb9337118e)) (q (ReplayFast.packedGroup 6 0x101c20c48bd886e4b6a221c42d088510fe216843e888f10b4223451b8866146a22ec42f08b9117e217845e88c710bc2314519886614622c5c5d50b15163e2ea858e89c71764271485d917a217245dc8bd117522ae45e88aa913f22f444f4893917a224a427c8bd109d20ee45e883a84c324741304859923a2162473c91d11cd22be48e89049073247441c484d923a2132009c8af002521ce4578872906322bc4184827915e209a44cc8af1131205e4888816905f244441749479292251a472c94911c9223e4a4888e91e3256c47848f792b623da4a0c96712c924064b38900914f259c453492592da249240dc96d103523fe4b688fe91e725b447948e192da2382452c96d114924d64a08950921f250448748ad928222b23b9c9570ee524364ab890c91b3255c46c482d92ae20b2451c95f1145219e4ae88669013257440448eb92ba23aa3e1c9710f8524ae4ba87c2925325cc3e1492792de1f0a492c96b0f851dce4b087728cf324d433c4603924e180a491c9250c052486491860290cf248430148659256180a431c9290c050986432826090c3218c130485d90ce0982429c86104c1206e42e82608027206c0094817902e004a408c8110025203640680129013202400945e98512174c2f4891512ce214c0f3821d0ed2244c4b688a506c60ee2a14c4e709650ee620483b8877710241dd458d8baa16322a5c5d70a9515362eb854c8a9f175c2a744e58bb21392250c4310941129621884a4893f10c424f451d88661472a13c5d30bcd178e2e985e28bcb174c2f2540d856650329ffc29527fd4f9e20893e6889b10d422653bb881e4eea9d2c5dd27494efe20893bea76703d49d953cd88764f32a12c293272124e63fc8938a74319dc9d053738e0a4dca99bc42d266d508e318938ca66b0ad499a4875881221d240cc42f10314c96208932499f3172c67c431d882a0c72279c5df09e50bee15982fa85ff0acc17f42fd85660bf22cec5db0b3912ce21c84b2814f0ad4053438f88260e3a1c9c41307250e5620983948a4710ec29143d788220f5a1e8c41107a10f3e20883ce85bf0ac416f430185660c0296fc0d125bd0d1e15a834686970ad41a5452b887614aa292c43b0a4911d621b84748ad317742b445678bba159a2b2c5dd0ac90e36209838c8723104c1c8434f856a0d3a1a4c2b506910d3615a834c86070acc1814477886e11da239c43708e511be21b846e88e310dc2384529887614a22b0c5dd0ac1158e2ee85628853103c21445a58bb616922d0c5db0b41167e2ed859e8b47176c2d15403886e500a9e3c43b278d4eb615993aca65f1774997424b856a092a9adc41326b550864a78722a83f08f40c2541d837e506e48b884992b6212242fc85f04c15066111827ea82f011422248fb923a23ea44dc95b113550560fb8240a8271c8c2229411918e254aa07c13f27b5503618880d105fd502e4208952a81319543ad54078d421a9c310540580ee020c24a54038106195c23b410b821e042c0184445885a1112a00c4130e7e06841c853ff8ba61fe42f353fb8ff216dc0b593df26c24fea8e5c3dd27f945468a885370a6645128a8d1510a7e4a52293c43b0a4d441e9ff91070a7e472a9ffc5370a6644129fec5b727d94fee14383dd27f3079c10e53f78a6e4a5a9fac53f0a6e4a629f9c7f10bae4fac28488ff120225b44b3891311ea179c126854ca7e31fc49f7c5b727be216e144891f043a22f442d53ed852a4f629f5c1f10ee214242c653e9853a07529f3c77b07a117ae2e985ea889b013c22653e58bba15ca35fc6c10d7e18829f1c41303420e329f0c91712b3256c4ac53df8ba60a242db85e6a7bb1f1c3e787a6a7b710b4022817727321112293c7050a4d30ae6158b888a4f057429353d98ba61fe42f3933b083d30ae61e83dd18554f5e028869e87a710441e953d584c609b40ea53d38a52148c0d3856d0acd22264578888a7a309ac13c81d4a79f4f0c14b826d04894f360a98528a79746a42969196a79317742bb53c78bb6177429153c58caa19443f1433b855a0cea9e1c29703a94f0621d81530a4d4efe3bd83d2a77b19c41558814a7771ffc21453b98876149a498c64500ce19a404b8931104b244441253b7853a077298dc6df11174c6c44553b581fa0c321bec64b0dea0df430182d1103a24aa9d9c29907ea17349d743d588220f529d8c4110ef60f529d7c1f7048d4eb634580d906014eae314866885e30aac05e82f08d931b343648620888310b422053a9855602f417b4ca999524a7c23f9288998b4b6c24a4ca9890211f49554b4f890218a422244e989d212ca5a0cb5316822d3c64f83a919512d3e1ce83a119892d065a98b4f16820e7c5a153a78f9e1f143b053a5834615929d1c041273d4e8615580c705ed0b0e15782c2a73f18bc22353538c5e19c421682ab017a010417b9353088d231e48888c6a73b098c13681dc9083244442042c380a60b0a9cdc42d042a4cdc41093999192210e4578842a1134224299907ea72f05bc10e48858ffe1eb241bc2930fea174c35c840d01fa0ebc489891912da252442e888b12d620dc4a39395061a047c09086dd0dbe0bac3238065017a00d4338862505ee221c442891112ae205c49288790026180c16881970e6a09843e181e10eca0f529cac6b9081a03f418553938fda10729c8c5d30fea) (q (ReplayFast.packedGroup 6 0x565c0d7874d16823b6aacdc2c10e4624d443755998de61c8aacbc41108260d243768722ab2b1ae436e495f87d2257a684c4090ed22492657cd09196e0f7c6574d0987c60fa4684547d8fee0a44a3e4b95972a33441f28caeab27147c2b454cd8e0653323cdc7690f35564633186daab1f202441e8176aa5f546c24a54d1820a5342479c29301fe54bc2f548e581ea0a6412347b781fe23e447988e5122613943db94dc901f203c160558d80ca00ec04b958ba6e21102ac4c1950fe2561e1479585837e212448b85eaab07080c3c285a0ab03041c0848030a8ab5154210557f83ce55f63b483b8aaf71fac2d59426aaf31fe4a6e54f3852653caabbc1950e5e1532abac87310c9215e4a38856aae716cc2d88d78843f0a240f485ad043d558e1d0956287030e840c98731070155c610b8219213955beab68c750b5a2e2aab6c5ab0b722e0aab5c1ad0ad155a63b3942a982b064c0ca8c14aac7064cab1556782b6055c13f55658096060aab1c7f1294f0a3ca5355618b661292aafc28d07d21fb41d1841caabb10440fb827eaab707dc1ea44af83f212bc2d15559811e53aaa74d2cb29d1555e169831ca8bf0434a2f5555845e4c7aaa9d5292591554602c8186aa9f107c45388b2aa9b0334aa55503aa06110aaa5c68105fd537e1fa94dea8cf171ca33554983ee4efa57ac39715e9551e0e882e8aa8b07a42d89396a9c32494a70532d81fe0a149969543a5d2047aa73d4e7023d5506149949da93a0482a9fc04901f14e7e2e98195273e17aaa9ad53503fa0d1aa9ec06505a154ee04781c2aa6b092ca9a8348aa7305a4141821caa6f0a249965517aa2e0872a9ac7030b414cd63e79335072154ce02580b6aa6306941c6552f89c654b64728918aa570cbc43a552982a20d1aa93c1ad0acd54960d18566a8571faca155523887610e42cf55218962547e10085a2a95f00840c048e3a95e238aa8ec85d11d1546e0438120aa3350dc0905433824250cc10e551790b222a2a8ac0650c8e4e4aa52c6b72949544e02880f88bd316e42f4536d83464db2a88c32d0721543e0f4858caa1b4c1c49054c189ca138c32294c10949542e0f583b8aa13039ca83c8311191522e17b8065102e221a0b2c165291554161cc94a8aa0719a4a80d3071181533e20894cea9ff012c9cd8030a9fb212445a8420a9f7194c23a547785fe0bec3459476a9f318ec97754f791ee245aa7ac901122953ce07f811ea9e3528422254ef91e6244c2f554b983ce52e2a76c1f303ea00c2a5cc3e5297153ae0c981c2a9d30e141a554e7a5ce2182a72c2c50725538e47094e192861b72a6fc1f72761537614985eaa9b71f1c1c954d98f8e1f3c3d654d781d61a74a6ac831127d534e3a087e2a9a31af427154cf8efe0f4ca66c6ff0fc5532e35e830aa9930a6c9d754c780ae4bbaa62c66929874c1c43554c191ba218aa38c3eb28e152fe07e811ea97b1f5c18e549187d65242a5dc1e729731da41dd54b784960f4aa5ac68105f94c2e2ee930aa96705fc0be8030a963239c49454af91ee153aa56c05705d152ae047812090574c1c41554678ef207e4a335441a8821b72a54c293011e529e2f5941b0385529624b84e2a947212441a54a190e62322a4fc08f0246527697485eaa9374e54a4cd3631065525e13a81d4a92b4b8c1c95493820a1392a48c2870b724f62a47c7850b4952360b581bea917078c10e5489810e0752a43c451290b1cdc0cd854ea90706841c854498d6e5122a40c609069551fe07e947d883e515408f547b8efe07ec1a283d6a8f3253436e54778406168aa3ac33f071951ce0d08392a8e31fb420f546f83f2168aa36c6b709c551ae32b8474a8d31d9c2c754678952168aa32c63128c7508ca30c8810d39517e25680daa8bb252c36f545b8952516610187850b451b860b5821c8db71b843db86daa8af1fdc20f5455907222e2a29c29528a31fe420f944f9172513648d85eaa897246c448544981fe138aa23c9470dbd087e10f9361284d51163bc85a2a8871adc22884e4929b22ec4a65441a87217aaa1fc84d117150f6284858ca877509ca1cc91b12954de69bc8120a86f238441954358d7a0c32a19d2e710ad50c647788c4a84323aca10542f8ece1632a16c27503b950aea13879b12822452a09d42527e74ba409053eb81ea090a9e9c8c710c54ed64928912a73f206c489539b80e601d413f5393902e218a9c0c26112514dfe08f86dd26f320ec4a653778c66504a9b6c4650acd4cc607f8120a65b1fac991c5b9284d4b6e0ae870506994b1600a802103112d3e316879a906f104441b497580a24e02274c43909d125ce21d93d292e3174c996496f803e4dfa4b6c42d26f125ae39793f286fb0aa41be493188fe24c22f3c7f10bcd0af631682bc92cf17549f5496580762d3a4b0c40d2769257e203939292bb10b49cf495b885a4db24abc0452735225633b889492a3010c99842bf854e0afa4a4c04926ed20860228820923b0acc99142b9854e0ae2210c40708410c2e206830a85e70aac17942f785560bda17ac2ab05e9129e21884a692230a445ad445b885e116a230c42f08c10e06205838085a30aa416842cf85520b3a186c40d06190c262068308894710c4251438388160e0a160c2a705810cf6156833c86730ab419c4905880e4b1220ec4070839106e203841a8833) (ReplayFast.packedGroup 6 0xb946488f0d19e636d431592cd1b32375c6d54d9999e63c346da862b259a21ac9838871104a191423f80670cce1b4c6cc80949baf21b49908871105e21a498c80c5098e12d47868cf31b6a18ac6f28dd71be34c9c33795609b33045cad24c919b3203147868cf31b6a18ac72695ed082610542078fbd0c8a0b946f8847f00ce5804966930510e221ac22f8825260e025433486670fde1adc7fc9627091a324464a839f1ebd366626480c5818a3c346798db50c560a9c72695ed080a3e4c04392cd10d221c44359305104a231c9838e3d1b323dec70e96592caa10bc32296212c8a118404a8669051606544048119028e052c42e88fd2aed3e4e7868cf31b6a18ac9668f0d19e636d43158e4d2bda21c44638fb72c163932062cf0d1c9a3f44b058db51c9a57b47bd86451b320374679862b080a11fc03392cd10d221c49829319104a118422f9621012a0a2c0ca80ff09a212ec2678f9f1f023e4ca73866f0b0a03142524fd19e1a33cc6da862b259a33cc6da862b1c9a57b443888c71f6f581c2214f0d9c9a0b946798039007e011c6e684cb1b5536d672682e51bd636d47868fb71f3238f44648873263633ca7dbc4cb1b693c3667982b72c7218c426b900a9b6b36d48058f0d19e60adc26496389e1b36d48058cf31bd600e49668871118e38f42648f989c7b33cc01c8fb69b6b38f46798deb007218c46da8f0d1fa202fcb19886910e221b498c882f118e4c8425280eb0d3a16cc7ff84c71f323ede7db8442ac6733cc318931b80724b32786cdb519e638f43188deb007257fc78692cd017a21a4438886d262620bc99082f501ce1a6434e86b90fd24c6c4b04db58ce219bc78695ff1fa133ce72682e52c6633ccb2d8db5006a37f2b19d65b2c6633ccb25965e9ba7374c01d80351c39374e6e680411b5533ce6798dd32cb6597e2658ea699e739341708cf2acaf12349804e998c8a199a679d6571bfa3b446e98ea71d963934af68ead2cbe3a6433884b51d6609c43ea84c70b463b0c05e82ab0c4a1914209840f05ca36d474f806708fe598440f8829125a24dcb1095bf0cd24c9c1d483a10b6633cab30c42f260a219c40484610dda145409c85430a563ae2b2fd63b1c99597607594d5264d01de03b962aacb70b8472656579c9a0b84b2b56599b9a019c7bd56579ba61324753530fa61e128ab2acdcd08fe3deab29c8872ca320bcadf4dd39c9a374c1708eca9ba718a472695ed05ca374c22188c1260e232441388bf260a0b847568db500ce1914ad3962108c21d340d785430aee3af27dbce4d2bda120423e8fb6ac9f0db41bb8e5aabcf1e64af3564d873a2b52b25c047007636d2b24c13f02823a6cae78eb8ac8f4dc42225645817a02fc77e95ff1f01590e1b682c0ac8300ec2229371012958fe4688862ac7b00ec46488c1104e4c1c04b83a12755374e23d84811ba558ee2088413082a57a617e95e905f558e6b1c862b0c523a9ab1ccf990c6e3b2ab1bc89b10a558d624093aaac670b94726563182962022b17c411082605441a7562d825e58ae02581d12c53124c05b5627ab2a222c4b05625926a1c8ab11c03b1261503e29f940eac43019c04b561f8eaa3022b0ecf1b2c370d4c79c5619802a00840c354f1a9e20b02b0bc0670376025a6dfc2e51b7d580eb0192ccac2b104420984152c270d241a386112c23008416f560788f61204b03560f819a0c0ab06c0bd01cd582e1728dccac1321cc966560785ca374ab02c60f05bd580e23f8871118e256ab00c0390c8a11fc033881f10d224b404b82bf0cd20e9c7af55ff88221054afec68b01b20c0aafdc8fb125157e601c8361057d5436a868668abef19c443355f5908205e2af9c677094557c6404886905815136a26889ca98b18aca6282beabdf205c43855ed88261054af5c65701060b7aaf4c60f003e0b7aaf3c631058222049935561817e558407555e590e60b02af1c699127e578643982baabbf02fcaeec871105e03aaaedc64508b557662a895d780f211d2aeac0c70cee1292ae9c0bf01d5213644e884d037d1c7e43789350e3d574644888390241573e20884132b9b0574382834eab974c8434e55c985723bc677880e6ab8b104420a95b09de7104420a94b49db70e7c1ce8ed782ee502c3914e9384720fe2726ced71c9a3a4c13b87cd04d2104c3ed840f05ce075476d875b16813b7e31d82c29db30f745fb4ed79c9a3a4c02b8ed729f23bca76bced708261044a948ed90faa1f34207868f2b8a3b7c3d4835d0f2a331c5ce95c787ba32d2ae2ced72b83104420783f89daf104c20895291db2393474980570faa1f3420a840f25de181c31d82fd1de63b5cae0823d0f4e0feaae1d4d501d5570634787d508221f3476f87a906ba1e541d88cb4ab7f02f407555bd876256ee33893a89de320b44364e4d9c9a3b6477883531db556e611d9024ab6f090410995b597262e441ef8b9cab67104420783fa87fb1e941fe55b1819a0beaad7c663181156b623f864500ce1182778cedb1dd230243aa8ef0ab57010c0bb95a9a6520b02ad3c47b0c8a4eaaad2c415081e0caaad1c5512781568637d814b0a352d460a9818696932d2c5a485ab16a1567e248844cab3b04d405b559796823ba63e687db0eb539362088413081e0d1c125952902723ba4726853706ee010c31a82c110e221bc420893502ee)))) (q (q (ReplayFast.packedGroup 6 0x17742ed86ed0de238c4b40c1530a5559beb378e40acff17742ed967d82a61492b3dc43b26e559de11e85ceacdf59dcb39862908862304983966f0eaa3852b3cce2728063812b3bc047008a38046fd96758c76531ab39c5dd0bbe11e4240847b1b5e389cb38c07908e159be31485dd0bbe569c71394031c0a191c3348479090211c403c8daeacdb16ac5e4566b8f0a080c1ea560f8c5e583ab34c6f90ed20cf2a35c08328d5599e40087608ec71ff43b15665aa02199ab31d5672771598603882ce9f4b02fc7d2565f8bf61472b2dc34d0c2e0c029b4c82f26d159661de93aca6574caca1155f58a36002c23055f186e60b02af6c37504264ccaae0c7790b3955ae187954aa5fb18ac9664e4d86e2084c7264fff89ba3c627d8c0bf01cd3e361d7834e9ef7191c03282ce9e3302fc78c4f778c8a11fc033845e9e3319bc2514e818ef61ea273ac6472a7939be322847f0cd139a643b880c9cab06bc2ba4e2d908605da711c7492ad5381e05f866f25fa128a6fbc03f0072406a6d8c637066b011c16042ed903a13141768f1b1c3a398c021835f027e3e3419a8db110d258e41604db1818a105420792f303be0cec2fa86fb05a23e1c02f806500e2373478c8f7a9b5718d437982c10676077c4344335898a3c6c062837b1e710bb619a881d098a031402386371b62382c6fb835f027e0bb47038e1106f60b0443492f303be0cec2fa86ed0df60b44716805f00ca01c46d58e231c66104420a848b0aa211d49dc860f004e0c0a176c13f06be14fc1764de5a8e2206c45842ed818a10442098415194632c41768c889b6336d46d8853f1ca936c66da95f51b62379429d8e869bcb36d4afa8db11ffe08fcae04db1818a191c6f28db11d0218dc023842d018a0aa43798361058221a44338677098639ba6d8c0c50c8e18dc0238415081e14b473a8e7b1cb60dec1a982c110d24bcc1688fb700be01c46d88e691e3304b4245855108e23b0e27b832a9bcb18dc023835f027e14ec160886910e24bcc42095c1040e08fc0b88fed035e03143238f551f6e0dec6f282d10092017c0388fb1025a122c05b42ed85da3b0a77dc6371c7b011c71e4ec38c6e011c21682a9058e57c2726d5a902f132760a58c9c9c2f18dc02392cc9b6b18dc0238e4c993b1bec28e4335903a131464e8f191eca398470b80470c6e0d7c1608871118e0cd47bb895d0a7e398219ac0470c6e3c64730835f058221a42168db51df614fc06282a90822104c20a8ca31962322419a95ec993b2074262826904e23b0c705824106b23272b2ac0c50552104420a9654993b031464e837b1c21595616482c710ca202433580b906053c9e5fb8bf907ba2dca761c81d098a3b0c2628f1b06b21044ae28ea31df93b46007833c9d8710447618f271caa0d6465883b11da13c9e1b88bfe9d873b0c793564f8902025a793ce550a76133c793564b8ce21a72761cec32beb14fc7684f1d87be2fe2768d5c51ca13b0e1ac8eb988223a8e1d88bf6903b1314753881d1d3d37f606282a90faa1f3420984150f2a1ea46468815059232aa49dc935127536fe10383f8818305e441f88c5088d01a615480c100d2004a40ecdfd103a3a6c6df8ea306a203141bd8eb388262fd26dfc5331d7210442078dbf1d8608fc1fc4dbf8a76391c0288dbe993b1044209840f193a327c1ee8b8e9b7f08e49754cf982a656e25cec57f0a39207674d8dfd103a391c5ce8411081e0d447498ea2973b03141bd84131945207674d80c506f6104c1aa8ca28fc3207446444c59b7e3c74b258dfd2b9e1044209840f068e54a409c8b9d07f63ae47538e470a6a1f5420887e10f9a103c1fc823f19f23b0c3d384c51d6615fc62e4b9d9d723a9c723826904e23a8c1ba964f2bea3b4426c8ec3048a1e5c10b8b9cac9f1f543e687a909b21eaab25c411082658ce1a383490032585630492eeabeb14fc0228411081e0dd43ca936f196a331c4a983dd2be9582e97982ce9e3b189c3198f989b7f18d46df96012c16011c1bb8f1d0581583e22393410d31582eae78e75008e593c2998e3cac0f011c1b58e3d9c7a0b02b01c3a1075233c26dfcdbf1f314dbe29b86f126dd580620884132a5157b616482ef10cd5586af28954a9cf031498dc2c505d1402e03280969b7f104420995291b7d3f4629987229e5f01e4b164f1f8eaa1c8a6dfcdbf2b9e3c7c73a85331e5d3ede0628f9f858a3e0604382e89e5f573c73a86f12c9e011c15f886f126a1c8c3aa8e5a9e3f36fc0238377057e3c7643888c7266d39369668e3d90e2231c2234dbf8822104c6df952906ee398a6dfd5cf1f0e10cc70e80c50c8e0aa42088413082a0d1ca948349004e398c376861700860c0c15f8efd10d2219c33886771f3e13147c04db588221054340960e99e704ccad240c59c7a33cc6df8039018a36d43158e4d2bda3edc78e96031e3538f66798dbf007203146da862b0992132c25a84c71f6e3cbc7058f1f1e4e19bc05f92cd10d221c44369319105e4c8471e4fb7ac2a393215ec671057936fe72696151b7d3e962bf84a49b7f03146df8e4c9f2712042214f0d91021a62648c47f2c41031606284cb192137c634c8d99ac1224fa648cc91018a3c346798db50c563934af684b5098e4b346cc886910e221b47118fa51f624c6441793211be138f625280eb1baf16cc9934d999c9a) (q (ReplayFast.packedGroup 6 0x3eba790c0410c521f4c3e585db0a72111c462893527c235c46bb85ab0b5a1c746bf8bcf0dda1bcc37887ab07ea3a2c79053e18a7218a42ee85db08764dcc0a9852b0dda182439194c71d820d847924d598bba11e4240857903a237a249ecd590066010401a803f1f2e37a4763863d1279356628880dd1ab2136c9c6cff126cb1f2c3ec848d20071d6c9f24d599ab213247cb4d59a6ca59fc7f186f1269e189c7e780bf0862176c2998447117e219c62e967f1fc610c42ee85df200612646ac5365854e59d4763534f8bba177c3238645201f3bbca018fb4a007144c40490031f6a019c7f88fe51bd1400e02f85dd0bbe500c2388eef091201946f44fe58bba074424985749fab1a043574f9d8fea510233cc4e311ce19e27bac57f0bb631745c185b718dd3d7601f92cc9e5b18ac9c64c9d8afe3272745c1510699369e02692ee97a756fca83895c96075a2c04a493d891e4c02483c0710c9a117a481c5dd1205204640888d91e31240e246857491574f843ab40698de6210c319842d06c6208409f87250e460a0c0f49669067a0cec2d9858d07ca064c4818907113622ac42e838100d252ea3a9d41d284d144628881af0f961f64b474511927a3f54581866f0a223e743a9900317a63f942bf852d1b4e1bc428e800f000a1294720d35512b9369e33788ed11de236446284a5000625725e9c75320062c0c2888f9d0bba176c21d93731e5a59fc74580450a7604fc4ae88c910860d8c0bb4753960624f47ea85111f3a19bc5e985db099e390405f80410ea6173c1038da70a7e3a2cb3f8fe50a12062e0c584a49b4f176c3a985cf040e14447ce84cf1c82010449e8fd5017e2c0c4ae8b6b919220c407547538a223e742678e41008224f47ea80bf160618bc3378bd31b4e17443c3969312ba22fc46288c3263224d499084a51e321a5435b8f5d16d63f9437885870e3a1cbc3a9931c96d714447ce9693160618bc5e985dd0bb610ec9b9967f16d63cb474583630e49144626385111fca2c0c347893d1faa1f4c3e585db20061e9c297857f1e1f1e4c6b94511acfe144413c85dd04d6176c29293c700321824980848f091a075a767c0592cad12162ee85df090935ae9b288c496072c0c72084d1201d121603c848508e12c0e8078b0320063c3c7678d6b1eb93b3eb3f8fe509a63e7429996751d9e18d401f8447007e18d4af288c89ad70db46b54f0f9d1600f4ad48fe51eea20fc46293371e1d3dd60a0934f007a176c0b995ed040e3dd43d285ceab534d3c2ee85db08764dcc2928f2d02720d8c26981771f3a20fc4629336a69f14fc787c4d31f392c0e8078b03008213247ce4b039e1e1324b518f9d0a7218cc22388bf11d64c6449e8fd5017e1bc42bf8fa50942147433a814916053fde308834a960724f47ea857f1f3a14e45e98da70f9617743ec8b031fee1d6c2b94b038bb635b42e884fd09fe35bc58187f5052603fc2a2934e9e1f3a2c10a853d2d4a3e7431c8f0f1d9e18d41bb95a902f55a9629e821512ae4cdc79688c92d3e210c7f2814102e53c3e02d92ee927b17742ed893d1fca177c78784b3004e1492716ce2d11913c3e49e8fe50c2e4f1a49ec93d097639025b4c5db17a235cc2d68d78927b12e4807893d20062da43c9852f18c92da625c893d0fa61f2c3d3493d96d23a2c25c900f2d1a3c3c33884332d4a08f4b5387870c5a12f434e8f9d127a14cc46393a2ad4f176c2e756a5a01e3dd4b52968d1e1e02f433885db0b9e12f41038f9d008203ac418893f271d5a963e987cb0f515a563cc821917155a362ed85df1f77036434584b29ad759d47674b6996d212e48074b6996d235ac6f7c03d028210cc29a968d27452da610a84b72005151e3c385ce8a8b151c2a284e109be4e024dac01f01f114467fb85dd0aea26d47ea8511090e3eea4dac4b72d2914465e98b691fca37bc7ce96a51c8217747fb857508f25a5428884cd201d144605f8041086618bc3378443117e231c98c8f19094a115c2848511136a218a6f7c4c72d292da65b496a51c812da62ed93c70c2e177c2ee8525004e12cc7ea84310c2200849bd8fbb2cfe3a2c2938f2d06c60ab409c86092d2a2da43c385cf040e3fdc01e80bf02e220f441f8809118a019c99b8def2b3e3e72b52c4cf2d295a8eb3f8fe496d717742ed85110de63f949b98f2c96d35a545b48e8b2d46403c25b84cf098e3f547208f9d007a18bc29f844711864c8499341018202040c4044b6997a6176cb3f8fe52d4a2dac2848b68ad4b5a542e68184ad471334b4a56a1877a0feab4fc5dd0bb659eab4ec5dd0bb6177c23784710c1e007c259569b877a0fe2b4cd6750f4d5a5e0a88186a817502c392568f8eb65a3ab4ad0030bb62cc459785a916555a3e2ee85771fed532e08294ca9ad31aac2824bd38bba176cb47969520062f4c6c08d692cfe3f942bf852d1faa35ae25a8f9c9ad314f47454bd3a0061f4c3e585dd0bb635a42d485b71ad62f4cb4b84cb09a23e743d6853f04723a2ab4bc5dd200616a42ed85b717a609ac13982432cfe14bc7f25695898e3e74b4796938a7e3a2cb3f85331fc95a462459670ad1f177462d4d83ad0e509a6b4c5dd0bb616ac2da8d689ad717742ed8d6b0b52360ab46d39902e55a2e4168822a88f511c21056898fea5094b43d4390dbd511ea2388b6ad0b11e408b8504ad07) (ReplayFast.packedGroup 6 0x39e428680111ce608442ef85dd1cda500c72782a90a221aec0208629088e231c21888630ed6040c230c5dd0bbe11e4240847100f236ca081c5df0bba39b4a018e4f05521aec0208629088e231c2188863117e4c6405f84a311824c1c33385df0bba39b4a018e4f0d7636542e886d50dae230498388bf25e619a4395892911ce13940818105059d084673684c71cce14441088db3160639fa108c5df0bba39b4a018e4f0d7636542e8862700ca00d405f8481088622fc46092f326324c1c16882cf094a128433486670e62041435c86750ea20186a5884e48023037428885dd04d609cc2e885df00c23a147398d95048610c405f86270022399c0208539088e22fc46488c125e64c644138831260e39fc35d8679094a17f43398675042239b4a018b031c9e36cc03284810ede20249d5809705a2065c3a787550ea2213c0df42119d0a399c29c86270082111c45f9319017e03741358273048619e425286750ce617f425086bb260a10c42ee85db08f613842f0821108c2351c03384931b65084623d85390c4e010422388bf08b2084440445e19d0a0374135827304863dd2108c1990d7614e43138041088e230498388c5121e36542ee85d10bb639e421d93731cae051c108872f275508462a688fd11ee217449382110bc216fa33cc6bb0a72189c0208447118a24d445f9305086236542ee85d10bb615fc2c18e7908764dcc72b82ad0de619e43a7875110ce19cc24c892911f61e3c2a5854d08f601bc22f478f8bba177c6b085ad17851aee2ee85df0c8e191472794031cd919e6379872306ae397a008c5111cfe189c33c8e790de214bc24686bb1cda191400846bb8bba177c237864100230044264866f1d2119e62ee85db278e149430485818032595a0a2c7cb0fb2400a030c93d00c20514b3f93650fa61f2c2ed8fdf0a5e15fc26487a71e1e3ff20a2d3651f95018649e80dd0a223c84b3f95a9085a18a4020814500c23f1429686f1088e22fc1068867054e57b475b420d8bba177c32386451dce500c7d4406180821444314842d2cfe17742e885df017e19e46cf820d0a7212044b28061117e2324460930525e64c644138831260e1294251876f0b0616047d594031dd6191c0328e75059e563433486670e621ae40c9875129751606322806709be160233cc0410a5a3e949aa8446841b1444314967f0bba377429c81d11606111c7d588c1260e124c2bc874d2b4d051649e8f212b521444b3f85f3028a3f1405f866f0ce619d47f5820d1fca3772106c0410c5214e422388c1260e232441388bf260a59fc6cf85d10bbe120410681170dd214142438fab00ce16062308669012e1d3c3a895fb2aed083629c8061008218a422388c910621dbc24088c1260e367c2e880e5041a58d4b20874f0ea2018c9c04061890218a40308d48828b17ec49e8f212b52010428886290ba214b422388bf11924c1447588310f1e36746d48ddb0902160428e800f001605140a486790d761dbc69d8d498232590269dd51d09c51dbe02082110236039233cc5db0bbe3ddc6e08d3a8b0312046ce80410c5214b422388c1260e22fc97993050be617742e885df0ede160433c8f771f52500c77380651cea0b3cac686692c82199c39886b903261d4408c811b270119e63b784811b3a0104314852d088e22fc4759305119217f421685d11b2635242898dbd020202f433c4d498bba35c46a48dc1890e3ea26dec5dd0bbe144c6a680131f520194a018ee68cf3037433c4d938d761dbc02086290a5a111c46289350bf616ac38e874f0ea2249449489131b26093c2f54da99fca3c8233cc6bb09b61a3c33c4d9391ce138a427c84f125535c62fd85f32be93536289845910112afe3e585dd0fb22afa581c5dd0bbe5a4255fc75b0af11e3e2fd893d1e4256a429680410a2218a422388bf11d615fc28e81490a32066409c800b263202fc2508c9d0cee230498388c5121e24d446488310cd617cc5818da9157e1c74391879706da3534b1a8dc11b9636f43c783bd002e0c026a6c5110f961f642ed8d710eb6371c2408d4c957f18a422388c5121e232443988270eaa2afc0d7964f1b8d2afe3a887550e9a17742bc84ff157e16f438982be957f11e42e885db2b122afc07f82930bd6025c4898d93103536a605f85dd010e012c0e896690f1f1c743c78181040e03942df8d9781fe5502581c5fb127a3c84ad4852d008214443148447117e23ac2bf851d029214640cc8139263202fc250866f118a243c49a88c910621744581804b03a25a2c38e878f0302081c07285bf01fe0a4c2f589131036365cb3a8da8ad1707442ee96698e9a124c2bc4b03927a56a429685110afe19bc2ed8b032cd2120469f56699bea59d46dc4b03927a56a429680410a2218a422388bf11d6230498385f308f22c0c3344d718ae235c2581c5110ea21d3c2fd80dd2bda365c5818db8abdb59d426d55a98a223e14ad495e58eaa3cf2008c57f08623e9446d88dd11de218c008851c9eff17742ef86470c8a3b84a018f7e960719cc2e88675125223ec48d84790afe02fc2ed85df0a32147400581990292153c58185eb0a8a358a581c21102362c0c07255a9acfe3e2c297857f0f961f643ad95a89e433c847c855a98bb635c2a5dc5850b064e02790c7d90f961d6449e85111e424f863aa8f509ddb17742ef8eed2806))) (q (ReplayFast.packedGroup 6 0x132c7334d99897639ca5e1c5dd0bb61bc43798e792cf6395a3a7c74f099e2f0a6c5cd59087d35c623d8f9097871d3c0088dfb0a2209e43e587d91c2a0b841c98e050eb62f0c3aa8e272cfe38c402b8d711a020dec70781510312302411e83691c3535c62998e211c6e18f497a4bc3889e385428882e11c0a191c1548bc31c8a1894b3f8e3108661f2c3ec875b0eaa5a0c71b93c9028a06bc0e884791b1619a425e892d1c56341e3378866978759bc2698e208ea30aac31295f68e9f1f4c3e587510f4e2f0c3a880110e9e341c71d87931c89341e13c87d905c20e4c3e5826b298e182468380571ae1341e2148d069b1739147108daf1c4e1894b114d079b161e4c3cb8e451a0e3de26c5ce3b200e1e547b78d078472100a3a7cbc3002214443e587d90eb61d3c7ac875505c23d6413c87d907263bbc683837b1e5235ce0a89481298d1d3e3e587d900ae1d6c28882790e9e531c31186090c7a0b8417383931ae238847028daf2ce6191c032895b1c2a1d54b1e8d069ae31f4c13982390806100419295130d3e009c6a4c34b07ad1d3e3e587d90eb614446a48d712cfe35cc6c5874f1b1e16a46bf4d8b8a221d542978d7e9ae73d2425d857f1e8935c62ed8d8b2cfe1d3c2978d729a9309ac13985db1c2a091c3aa8d8f1b1616b45ee4c6b9fb215fc7f54bc39d0a1d4474887930fa61f2c3d385110fb22f0c63585a91cbe1d6c3aa8d7e98d714443e587d90bb6397c3ad87551b152f0e28887cb0fb2397c3ad87551b1d1d4600896751dbe37ea008c011097200442888bc31a9231acb468e530c4a12f4733804108c21d442214c6b9a920044b468e5317863a1415e8c6a9adb16cc2dc8d6c9a932f0c00884b71a911d4633880bd00821d426acd5012755352625a85110c4a5a346a48d591e163bfc216967f1e0a14b49d188c5126a1bc43c9871c9ab312d4288967f0ce20aac3128d59085a0af49a78fe30a661bc49e993a29ab319c415586251f163dfc6ac8f969a9312d428886252d1a35c4b3f8d491dfe3e2c7bf8f97055619c46acc4330f261bc440a4d49ad1a35243aa8ef89a930104b3f874d057a3f8c6ac86f11a9135c6b468f091f223fc415ec42d0a720af49a093a29a9319c41558625085a110c45f88c310ce4c8432d8698978714443138bc29a8f181ca634bc397863b546a3803505ce37d26a3c51100223a445e18ed51ae2351c2218fa30c7a531a6a3ce911ae223049838d470cd21d547b14bc3802214446a48bc31b323a426a3c5dd0bbe191c3228d469b3318ac6b8803f259a21c44638443096a3e8a6cac027030135c623c969d1f8211fc6fa8fe51ff931ae25a8e6688c3118423d8e6c97872f0c01f85110c5631ac1038d7098d72f0c01f85110c5631ac6b8d3692b7d31ae0088bc30ce202f401f85110c5635c463592cc9ae319c401f862b0bbe365434c869d0da635c425a8f97259a21c441788c72c1a5a142214d95807e18ac6cc4d718bb616ccab68c6e97870044b468d491ca65a3428884b7096a3c2c789803f0c563bfc5e18871118e111c296967f1e092f0e01f8bc29a9312e4008493d82a206023c7c0b90e561e3a427c14b06791e3e05f80bd1e051d462ed8d70841b0a14a194103a6323c62008c01102061d44106893d0a221894427878f017e19bc6358d95098e3aac6a48db91fca3b02635c5db10e221b44178c6a9b2b144449e884f17871894966478f909e144449e86251d6e4b34288878f1bb63f947e5478f90e2231c31284c71f0a145e240895a841b08345e1801102061d4449e866f017e59fc263820d0f1e213c28886250bb6145c6b8c8c9118620c4635d32101d61a74510c2070a8d083600881030ea2131c427893d2cfe14441068431017e19bc6a48f8b0a223dfc31287cb0bba1f642ed86f11e7a1d6c3aa8c6b18e6288428982e110ca004c0328ee09a93144400881030ea224f433780bf109e18942ed848112b625b44648787106203ac10385ce841b18941068f850902256c46488c1104e4c1c9d5874d1f964f2417081af20163b9a5e1c2e71bb524f649e8035007e37d41738ed4927b2f0c6fa8d491fb202fc2188511127a22fc464883110e64bf476a80571b2604e40a88809055a3cc249ecbc31bea3f642888d49017e10c413c87d9127a4bcc6b88ed500ae0b847b183931dea0aa473a880906f604e47989615069535c66a480bf08620a9c3158809259a04e4438882f1b2601647c98fa2927b21a46b88d4900ae0b847b18ef50552365409c8151102e3cc443e893c9b2b20a46c9c189040e03aa6b8d2fd1da92f0e1738bc31da935262ee85df00ce01946a3cfc128063bd25e1cf630a221f2c3ec875b0eaa0db46044b6b890258f24b2c3930695213e263803f109d24f61bd8e74924f191c333484f808200d4755878f85ce37423a8c4cd00211d3e3aa8f488e571a0418046798c56582228bc7cb0fb21d6c28b46738c8e19142fece9728063ac228bc4430a2e11e49f245e1852a1fe4210933b27fd145e7c88fdf0a66111a081c0111ce6040c2638e6700821444314847b0886133474880bf11864c842ed8517040e173c3c393268a2f399c02085110c5211ec5b584428207004408184c71ccd0846404851710cd040e0088e730422177c2ee8e6d2806393c15484310a221aec314804108c2110c46384cd1d2219bc43186ed278e) (q (ReplayFast.packedGroup 6 0x5a3e3268462ad17080c0fd8528ad0b06b41c9560bac1621a2b41c021016d59e684792a308fa4abab39c04726d54c3649b893f262621cc98692ccacc31934b30561782b2585ab37c901116559a63868866a6d74dac6d9560d807e4da4b065665807e4da40015343a68612920e2c043259907060e2824d0381597e0b793f0acaf094c10e564186ee5902b27c89b1e09590629f8efa8bd31fac2f4563d8b4a173a579caf307362bb2b1ad6351812329c1d08b4cac6b58d41d3839b16b158d6682839916dd589e5af83a71a6d588e9309069090248f28b9c2f907f543d687a836322e5564e0659592a6e31fc4455508b8b8e1e9a841d371013521fe03294be8ccf191c7bd887f0ccd41f6845908320f95886040855908e9585e1df834c9aeb33ac6ba871b1b1958561479614aa0b064ca82561583261fc42f589171092226c7828363037d582640f8094abef3b848a455f58e62064c9c055ed8fe2578e14785ea936b00544da5573aae6306c1cb8c3cab5320944435593844e03e2468c87d11a22062a40c0172901562662683a9185d55fe1e18300aae70e6c1d28c0caadb05b40df5569852a55a2946c47f09024a329ffd3ff26762412ab4c7f9289e2412aacc4930a094ed63b893b48ee71dcc491552797fe31943898c62aa3b009c07c55019c1e3002455c8ab0bd553c61698392a9df0b4ca3954e982da2dfa076c82d10f103a63988756800703b400180e8a97f00ec04a94b1a6e2256a36cc919128e1b6218dc31b0da1527ea4f83e907b630b2a4fcc1f07c630faa40c01f016d51fe38d8717190151c60aa834aa8670654a53541780f211ca9f2c6f3067b04fc19e53d9acca110a9e3c7e108854e8e0bc800f01d54e7e09f8e1aa7330a2497a537b81aa0bfa9b9c6312bc54cae01f932aa6df0a3c9cf53658516527a274c68309d125ce9e3897292db18bc4b644698e8211a278fc6271e3d32762968c9c9c9f16a4727534f86ea4dba6d5c3611b55393601f8e4ca5eb16acab4515d8d72589a88bc07f29d1402e1459558a0070a44a3f45e987c617a274bc2891d2d3a461498e909fd704b4a9f4dd5808637525cec531173938163148e048ec710443b14951854e25427f2c041088d3f6631793269f9716b4ab94fc5852252fa7e0c29327b1179e2e985e69b6718dc6d94ee783523b9a7d5c03925f937de0238df69f531d04ac94fa587ca55fa257c5c9095d3e4e14394709eff10b49d1489585562252482c7f912093de60b0874e9eeb0fec7acc40303ee0f5a28bc6290a2d38f631b853b1c793d0605e867105e93cc602b8f21847a0622234c61f0c3a4b9401884690acd3c4e98f81889e1f012c0e88186866b18a419a4f098e92549a782c73106fd3c0e0fc85a09e0302042384ef584da09941214eef8b9214a2776c64f08e53bae03e827e9dcf0b641c94ee3830e090a770c5390a7e457276ec647059d3b561b08377222d3adea66834c9d630a340df4e978b5a509a64ec57f193a170c476c90d11d91b1e36386209d2303f4aa194249cf303fc35b84e49ce703341804e6d8f921f443d34e67853610a272bc6b72d11394e97081d49c9f259ca7a85e49c8b0a2410e4e27852655ea70dc6f30675383e3f8828f29de55da702c47b282d2e760a08b9c9bf70504ad54df584724f5a6eed39902f1376e37d87509bab0dac160421f8fe2087a6e5c8272c413706023936b088936f61de84009b7715fcb2f8fa49b3702d42b945819b36160429f83770f961f643ad961f1e79366e2c08d9b0a7e3aaa6cdc1610a7e3b847c882e30d7516062c08609278e131c6cd4581898e16046cdc53d0a6e3f8a2c0cd9b0bba176c2c085249b5323444384d9b8a7a3fc2581c0372c2d1aee3e585dd0fb24f446e045fd8bba177c2fe467382664f5a2fcc2392a2517de29b87228bdb08e40c241b38c8a191c6de81b306da0dbc3a786728373010c0bb41b38c8a191c77686470c8a06cc6dd81b900221d3c6d486730072376c0a241b98f961f643ad81b30bba05849e88576836737d46e586451fca1aec3238dbd1bba3dfcb4f864516063eac29b8dd50282366c32185ed0bea17dc2fc85d1157e11e422293db117e23240dc81b311d6210c28e851b02f2153c0f488fd10ba04042ef8cd29beb372cb4f864516063eac7f286bb0a6e37540a085ed035e05dc41f88c51bba111c7bf4ddd892205126eacdd5008619ca6eac6470c8a2c0c1718ee29b9737546e587d90f964f4405a90029bab09e43ec83910c8e19142f6864102c21d3c00886731b52372c0d781d11b7600e4160886910e24c4c4128dd51dc637d46fd84811bb937ee2ef80970136017c08b82df064614126fac6470c8a19040b0874f0ce606bc0e88dbb0072375477185f308f2025c004805f05be0c1418782f51e0137562ee85df08de4dec23c805f012d36ee2ee85df1baa500c6dd4ddb88f217b41608871118e376c6eec4cb1efd376e2f684429b971f2c2ee87d91b831d6c2bb4dbd8bba177c7a094031db936a62ee85df2cf1367e02881869b3b011ca7846738bba177c3394d99819a0bfa5e1c5dd0bbe59c2230c0111bf611842688e9088c300446fd8d990a2200446fd8bc308c236725e1c74f1c960a9c6cf8bc30a221aec315843110c6231c6d48e671b67011c2214da98022132c6fd4d9f8cde19c4739968d1ca5015602a93009b3b) (ReplayFast.packedGroup 6 0x51bab42c7492d093ea60d38fa8895f1e04257554987ea55226fec62d1bf952ee2ea94ba842310cc10845458bb2151276dc3971db534ee2ec8d3a9a9b10bc6a64cc5aea63312776c4ed1dd95286a509422a8370a3ca0d55c9807e5722bcbcaa3154e142454c579581aa0f240ac8204af27349c5d985ad1a495e4631c844caf1f16f4486c90d1185435629b90d4af1b14cc29f90f6af170a1c4a64d0383260654681543b8fea50ec36e494d929a5d62bc4ce230aed0c6e328831aa3b719bc33891daaf0f4fb46175785985e178462448138c5611fc0338812aeab193c27686d081e703cc61c5457929a515ab31d017090242fa811c539088d407680e847b204557ce61985e118bd25364a697548fbf031caf947dd8fbe1f74b31578380e24e4abc0d1ab0a6e43eabbfd1210a66449abbec1410a6a4f6abbdcdb1294236cabbcc62f0c5246d2bbbc62b0c6218dc95157758a7e14dc91a5773aee640b42999030aee714fc29b907aaee31bcc392576f8de21c92bb6d1950a6e43cabb5c57b0ae6068c2b448138072204c1605769a5c20772841c95b0076420a85ac06700ca42d29bbc0450a7e4dda57dc70515f5572605e95c8aecf0e7c2f04b19a7da2c921eec3dd185d2c5e58c8b169b071fd46c15765aa5a53421eecb7b07ba3082bb1c1d503b6068c2b94bb5851a0ea4bac4b17962e2ed2bb0d5670a495d7eb5786632d0d5d7633186de93770a5414689baab1356245935147a2a614cc8a34e4583d216b4722575b8c565832bacc7f7084150e631b96728db743d4a1c86daa1bf11f486f575785620abc17457098ff2513ea27893881e72e141ee8c2681df03bc07992e2a7cf4f9cb8493beaeab1fdc36e5753886e10d424a4b19962e0a341438b18aea31d9c0f485b30b195d3e136827501b64b82ba6c25307712bf657e83ed15d95d2e96d8e22ae9301c416846e18b761b82991c7e726452ede1f083e3176d5d1e1f68d10ae8b0a542f548ab8fe21cbc455536d8ada4db257dc15d0a512b0eba28ac315f60e9c55e4ac387460e94561574598122bb41d48aba99070e941cf8c8295eb0e5c6494af395ea2bcc57d4af595ea0e941cf8aea95eb2bd4604568f80e25a3aba1c049016d2b3e56783e907d62b22567cacf07ce2bc2ba0c46d01092e9e1f18ba6909f1bcc4274e9988f63a6284ed0f9007e4272b9fd24124b211ec91b573d82a6060ab9dc409276934ce3f887f31a6504260848084962f0a54144828f162d332e6688ccd0b56332ab9ccb41000d5cde93d9265090241ca69fc5ad0b6e34fab13d62719855cd6327846eae67008c00f801505b24b8c0424a43a23e0d8c8fb49c19486270460483a91351290e5218a81074e26ca5d7c3db07ce0fa45d751d18c8e47425dacb5d05062ed2b98c62f297d2e365c683eb19194ab6956847d25415cbe06580c904fd4df63ef87dd2e365b6c9be572d802a005c08a572b82b20efc1a3572980fa11ca8c9c72f08a2464c2a7572781aa09fab92c56d2a495c8e0cd971eae43007c23953b58ba64ed474b571f8b5a07a44b8571d8742320ab8dc68505f95236141948cae33014c34f571788060f4a9f8d41d04a605ac9f856578b6e595aaa2c3e72a895c561cc8c0c8ea71fac3a9571388a217aca969492ae2302bc0d093b6adab16d4b6a5691874a5a42b87c0fd17d1545e30886170da121660b483e70506107445a88b910922164a8b570b87463022422c8452aed3b66b858ed916e55c361f389c6ae170f9c1ed8b76a6f70f449bd83d2ae1307fc17f564f8fd605a42dc965690a7593c42957078d561e9ab82c4870ad15c0e0f383e1272d1d4e147816d0b6a1d4ab80c67b0d5d5bfe15882b5071d595e1419427122e2454424935f2a2f595c0df46cb9f4a0f940f395168d8f1b2c363541ba83606f2b7ec3ed16f15bee16a8084ad5b0e5cb5656f98cc603a2b7bc43b086e285471189eeadeb0b4cb4256f380a2060ab78c7c90fae5bbe2b88760addb15942b081ab08e55bae21d84370ac15ba615a843b0e0a1882512c9a3134e1882511ca23144a188250dca1914361882074c39f01d15b9e1b19174a83b0a3c0b5941d27bd5b963b881f10b195b8e8d1847d233553a6a748b1f165605bc58956e183f214a2b6fc11504fd5b762e385a2ad67159cb598560adb7034417f56d9a77216926a2cd571a8a1c5c66856c9851e064cb6448e3820a066c47156d78e363022471c4510e6e238ab6ac3e927fd5b4eb6983a9074a2c7ab69cb25074e2fe2b68c3eb170951be2e5946ead9f0ef417e56cd8fe217aab65c02700420452b64d41d0bc90e560d68394ad8f05a41f695370b72245c48a884926be06f41298e44ad8b066c2a654e9ad8a53a45b956c582d205ac5ff56c398f20e8460b485b90b6509ab60c7c90fae1d6ab5fc3f306995af6468966091c7238c27256bb8a121532b5cc5b907d64ffab59c1a70a513b8e01381f51dc53c160ca96b2901b064c782480b90162032b5bc5a30b3a07f49dc56b5a87e3ac2b59c4512d631cbc2a756af8fea17aa87ac7f50bc53b5676a90f4ad5b0f9cab4544d96ea0fac60e519384b2139283ed44d070132a6654907c901f120423f91928123203c04856ab808e111ab54c3c904fd5a9e6cc91f4ad4b1cc41d08756ad471fe4a53569d87460e745fa56938f122492b48c3e727fd394e306860b1ca5))))) (q (q (q (ReplayFast.packedGroup 6 0x104cae684c52c023e1cb228e630866050429b803d06de229c1738dcc914f0aa403281bb2b1d22763188f0d2f311c7698f804b1e26061c11293388ccb0a341488ac08b131fc4bea45818d7a238a0dbc64706f619a449692f303be0b44005833a80df5354adf406ba71a3e5c288806b302a01bc6f4406b80d64e347428f9680d706dc6f4806b05ce3b1a0dbd38d1f2e1444314806b1d8e1d3c0228443117e6034216900f036e3f3cb4684bb1e1638ec2a2c2ab017a20220dbd38d1f2e1444314806b1d8e1d3c0228443201e230498388c5126a232442188bf11d64c149c68f9700d63b1c3a78045301a14440d986291b4a1774c078581104205cc79481af036e5a7c7f88fe30a3a146c2c385890aea15dc243874d1f6a199438e845f0fd215122c0c06b1d8e1d3c80788c9104e4e347cb80450b0205a404b4581b01e231449a806b1d8e1d3cc068511271a3e5c31485dd27b61c8c0d7874d0aee3fc202dc05b2f711216154978280d701ac24284cb1f2d121624296731bd1121631b80470a224b3443888c7088601be23c847b17863ed2035d8131f2e01ac25a8fce80d7604c7cb806b0c62401a035ce3b017e605c6f498131f2e12147da842f007e0a9c96688710022603440b807100d61604288406bb01e00fc966886f126a21c4420886911d64c4c05f842f054e36942e885df301a0ddc40b8e4d2b5605e43928ab500e201bc0358f6f0506082440d885f04c2244c453889d26460e046d58f291f4a5a7c9d08fe31e16146c1de84591a1d604e71d803f0c6e4b3443888c7088e3a1629f853330263a12c0bce3b007e0a9c2ee85db201e18d4c0b8fcf2d1a3c2c05e92cd10d221c446384b51f2e10b4c0a8445101214cc09c85251fc5605e31a8e3b017e10c4807803f054e4b344348809301a0042807c5dd0bbe0194033900eace718dcb39981589021442803c4c9200d604eb3f8fe2aac318d4ab0976eb02304cca89580d828204fcc06580f8de61bc4c06cf292d3e3f8ac05c533254d60260a085372c171bc428e51198a7e14cc88c54c38c563eaca618e6eaa1f582c966533baf8e4cecbac49018b62543a3dac3f3277d1ece3da87b30a1215342c688f5920223d2c02c4150d9a1f8a100c2013009075e14b81d6b00f0a7c214580583fa00c2a47c203291d1e063be87810c41600e31a852f0f2e0dccbb758018ffa5c1abffc059260150c631994309b2b005c6ca57fd80a603e2bfdc5391fdd5fe610a88db2fef243c2df57eb80825f7c9aa84428dc71b8c3f155d99c5e5fac7128dad0c2238d4245c48b2bb1129e2ec85d5018e19dc25357f5afc25b8cbf257f3ab463fa2bf8c04b03a202dabf7c2e71b9d5fb6703871b28455f7e2ec85d52fbd5fae7178df91c4a568c71a43398de60d8419c57e98a725f962ea85d32fc950c62998445286214662ea85d70de21462476c5d50bae1bc429797e911da1462bf4c5d50ba61e4c29785bc8257032cb97933902565d0abf3c02127715f8e2ea85d70a661bc4bf1895cafcb1e4c2de57e3a8621462bf0c5d90baa19bc24f55db8bb2175caed57df817e1282beec2150b7d5f6e25096e3a63224220f5c1530061030e98980c305ee07ac40453b78df60cea04ec09d276d566e33784a4a9ef00d404a4b6b8c8e019445f8b6b25e654f2981c05b2605026e2b7809a8a9f5abca7b854e8837041420d4853827a04ec09f8852a58f104c39f87e2a07b020c81e51e58e7a1d6a872d2c705bd436eacd837706c24452824d1e523ce11fc824503ba1ae436c23d90e4901f40ec40796e2a07b195c239503ba08240ec23d903cab3743cc1b191709a8b53341a44d439a8a5b5c66487131a852ad631a959a95372a6c54e8ab50e2e295a54dd6d715361c4c52456d78e225b5abecc7010dfa1f8a8cac52f23295f5e29991aaa86b1dec1eb4f51820a50d27a6cf511e9a09faa27c7f9289d5f5645c891b29b95f4e9af88b308315f463fb944eaf9f1cec39c8620af9b0a441ce94fd2015501e40094070e721d6aa2ac29128aa0482be5c73f29dd5ac60ca96b0aa770a2ca9d57c9a87e5d62be3c7f529b95f163fd87a6af871efc36f57c1875224e2b76c7a5048514868fd83612305026e39e8566813314842d240018136000404c56b38c0a1824b7696b30a5200842395367886e01e40549366af7f11bcb9a97bd8ca61f8abd5ccaf2f555eee31c9300af7318f498057b782fe05f420a810b04fe07d4a5957b585620c72bd9c24703ea12cab7dc0a12df501f603e8470af633bd40ec57af8522107abd5cd1d07b63432445c6b90dba222c186575d8fde5d7220dc6bd29a2106c18649458d6e1fbc33186df128a252c47b97aaaf5b06840ea532980860b049948170af57239c8c957a998662ffc1ed8c24af4f2fec61783e9189d5e9607f947c940328045028030af47181430786ae9e3b2fdc78e8c0aaf3b39ccbce8300af4319f4357574d916a22c444d88a52e9a0dfabafc7ef2ebd5e7e17281d4a8f31fcca27c295289d37eea6594d10837239c448417b8fee51e420d41758c6e14d46fd400582f600140ba579d81aa091aaf7d5ef0571143e21984a311be2374009850f10c55e6e3fa87eb1a714d3e316934ea22f055488b496b8b5225aa18dc68506355de631b97789a671fbc69956f58e7e5bd2406c3a11019524e35e9492af3318c47ae546f8ef2) (q (ReplayFast.packedGroup 6 0x3c1c05e83fd1d7a00fc0068ff9076a1014438882f01c6045c20880e71ed20d6c318886d26420cac36980610d2d10161fe8ebd001a5e647fc4339801a3fe41fe8ebd007e18c41ad83b501ce3da42088415081e57f47e383fb017e1e1ca6b400d801a06e419c863501ce3da47798f07001a06e420a840f2b661aac26b832b1c66045cb0643b581ce3da4208840f1b7d0d6e20884150ce219bc78395fd1f8d05deada8baf176e2e92073c0e71cf61044209841506ea0ff475e80430c6a1014160886910de21cc49a81771ff21e549a78cb514aa32ac6468fdb2b9e3c8c09f86f307620d6a0bbc0e71cf60dd42028177076910163ea83d90f9a1ea43d5800d09a606e21fec00d260606e21dac0e71cf60f64208826904e2103cadb8e3281cf00340dc80e706734c0c75e40e78822104ca948f2306b20f643ea87cd01ce3fb43d587971815039e00681b906723f6c0a986350822104ca948f230de60d641ec87d50f9a105426995b91ff21ea47198795196a00fc7cc80e714aa32ac646833310d221cc1add6551e0d0ce620884132a523c8c1ac83d9001a06e43ea87cd06723fb42698ff90f521e5460543398c6a600c166d5e112a905de00684d7037100360bb8e7b059a03740068ff9087a09a4138835b1ed2090419c82131e46573c8a88375172d0ce60068ff9059a03740bb835b1ed23bcc78383b106710d6e208826904e2103c1fc96ed07f50ce60bb8e7b059a0374208826904e23da4120835a82ef00347fc967502ed0b360068ff902ee3b7c71942cb8a723f920bbcebd02ee3c8c1b0800d1ff2104420a82cb059a38ccaa68f07156a3a8c7b442cd801a3fe4208840f251214e47f68339059a3da219cd2890a663f6c0a981771e460d84023800d1ff2104420a8f9910e220bc75c8f070d020c0c00b80b91b250b3611e83fc85973af40bb8f230c6e00347fc843d1cf60bb429f813f12ae39347f68f690f4a56ca0bbc411082605dc1bb95291cf505deae78fdb0de214cc023863704ee104413d826904e2104c2079529068e39ec09c8ca319763b6c7a640e7ab7a0d649898869284501863c383fa801b18bc21680c50552368c2088405082a05dc299853f0a723f6c73d8fed2b9e054c79186f305960b3475e8047001a3c1cafe95c51f8e38cc33780bf2846518c43488710f121e3498c8867105e3c64326864b0c92039c07f8060801b0b3475e804702ee14fc73d85391fda14cc7ed81532b9e3c8c16586f30c5e10b406282a91b46101433882c110d221c4436931303be219c41793210c92146c70d8339028e0ed467c8e332b7e003434e451b818a0b247a0851a859b05dc2998fdb0a7e39ec0a985391fda0b3428dd5b91c650b360bb853f1cf614e47f685331fb6054c7988f690f2a573c791862f059a3f1caff8f072c964becade42cd82ee14fc73d85391fda14cc7ed81531e623da434795cf1e460b2c379842d0cde37f2165c36106ba377c75e41778c5e10b42088413082a0b2c78395fd1f8e19bcae28e3300823dfc05f88bf1192231498c8843126a129478c8ff31cf605dc1b183751e463da41a486172d9d05de475866f018a0aa46d18405059a3c8cae78fdb0de2050428d976f0b0e3534433872302ee1cbcb58878d0c9257ea166c1df05521bcc09f886710120b3470d4ff3818a0aa4b008f230de63fca6efcf311ed10b2e9448ebd05963c8c379862f2646111c01d82e71bbd4c8e338862f085a031415488bf1fe7219c3238ff2859719c4317843d085a031415496012b9e131473d8fdb008202f47bf81410de222fc404931310ce0b2c7a052898822104c77d837706c239eca948f22a01f0cbc8fb50078bba534a7f8d4cd069d3f8e9648c089daf1bc40a08ed69f9f157c23b4fb5a63e061c0c481c928313e6631a95f083d714b40f54f97a5b24b4c14b955d2f3907ae31b8fe48247012c0f5411d823a093c0914f878fde22d445b8959128e5f0c3ab4f6f8816064c42e4f6589a21eb279cc0ff2a3239e22c7d42729ea163a794c7f12e453c6e4018e669e170a6c1fb93ba9dfb0bec06897269d8f03f435c95d112c13a9e39f87609d271ae4742c7f52d0e5f1a734d7752efd398e57d8e229c771424abb41c18382387614694fc9bd3052c9db4dcd8c560aea001d5070005369631b862b2475343ec05928897870accbda48e38e7e0e4219dc73f28e50b3ea768240828702d40ed406d9cd20b3a006c03f057221a49898f41060e19c4318886d2642077c97988730552583425f82850fd2050c168800d00da238c43241438bea192c19d892902860982453d31310d25e620dcc8a71d4e104c5e18d0f2c8a00fc6f48e631b4a3c6c1bb81b917e93696062841306be36946e68bf49bd3229c7538d0f007e59145e180c50822104ca948f1b1b4a3734b0d8bf49b9b0aa4199832f058e27a4af74da5882610545ef832f17c1343e5e188a70822103c70e84c505da571478d8efd07623a4c7b241b988261044ae68f870866229c75380c5098a00fcb2281410552105420782b910d221c44048841058e2f94b1c8f39073a06e4994821327fa2fb25e1c8a71786398c753841106ee2fda5e1c8a71d4e104420995292c3a2fda5c8d43f037d2ad6208840f1d25229e0628f99114e3c6c79c837b0f9a104c3ed875b0eaa306a471c6f527010d6e1ad82131721229e79c80c50822) (ReplayFast.packedGroup 6 0x15fc4c9843b086a2a76297929494ef02c45418437087629dc29692a708f64ae253bc43b14ee36d48d44a77816210dc21c8a77254a11ec9584a77950615fc4c9ca9514ee534c4c98a9c950702c421a8437253a4aa423d92be87635c344f5417782ee2eba058cf2307b202c430e802f0c1618643098439150646941fa83f728de17341a689eb1436285c4fe83b106a64ffc2d48a12a34b469452b8a49149e57c42da96392a312a0e058802f003a0624af88a8313aa487c4db93cb816a57fa90fd5f1149210d40b49439228946961b6861d005e10d421c9217246e0d346d983af077a22fc98991a4a42f0d848fd51a5a48e4e848ee4f23816210d479192651b662324439843524ca36c41b69228a2d31facb8f4f2393d602c41b29439138f10d491b44598876493a1d8c4390876487c90d857f242d02c60158619087210ec8d291a9076245a4058918b13d60bfc1808163291e0fa41f38a171452271c2bf85cd235902c621a91972bfe00bc012802b003a11640208045215243e411c9513140202c40c044599e460ec48b48437233e10ec8d48439234a10d48cb802b0c3210ac4bb82ff0602563ca4783bd1416285c8ba849b093211628d8c6d309ba1412791c02f086a007421d93cb1e46062411e91ac876310dc8cf843b235210e48d28435232e1874017842b0556031c33b91b1110e4e841d7834d22ea0ec48c5965308b24f2c8d696391e4511660a58441117e4c64475880909461164ad05653886a465caff802b0082011485490f904723faa8d8c439234a19dc063843b235210d48cb802f118e2374252857f235a46c4221843f00823c8cadc90a8a36318bc26691b09be300e43188df0abff10d421b8ca92bfd59165b58516ac7300bc00e8f20ac6f00bc012802b003a2802b0ec23901f1586e39f9666abff5d4c50255fd8a663672a58d4b1012d57ee32697488fc3256c3f09660abe310d421d9150abdf1d6caf0c7cf0f515746205840d1459573e23c95bd0a0a571e19389fcab7b0c944fe55b78b8e29daaa1c0fd28830a4c08f4a7d9252246c2f149df8526550ca1349b3936629f44ef41638642058a8cec435087203d42e684daa2ef0a4ca1d4ab1887210ec0f481e7142e523c4fa49b99372523c4d7499994c2388c550498f931e388c4cc4aad8fe2178a4cdc9970b6e16a44c294d313352a065408aad0fea2ac2540c7ef0fe22aaa0b1c31f02c529f653e8aae94ff273471189d694fb16b45544a79a2ee0d5c8c24a77887210ecae04a758ed2467252dc6b71f3926ce4d985b30b722a924d9c9db0b5627624c9c9930b7616e454b499393aa16d44ed497d8346158a285c56b0e7a5baa0b1c32314fe563c53a8993060a56dc2828a7d0fea0a4c04386b712fa10ac21a843908f2296c3a697530ad615c42f5944111e629e44d98a77122e244c48c868f0112022c47888e125ce251c73c94f30dbe115c06e80bf0c4a19a45d284db125a169c40481630a16150252dc47914fa1fd414986b712fa10ac5408a5b035e41f453c872f0bd623cc48b8913123223dc47092e71cf253cc03380bf006a025c40f8a772a5f20240cc850b0a9941f621b843b034615b42b14a5b950211e453e87f5052603fc21a8437087626ccaf68913123223849738e792a5e15dc2a18e232d7a41f452d55b7932629fcac78a7501fe29f4adac293024256ce97389192f8d1e6e1f2879aab1f1b3cac747b788a21edca43558f886e10e408984f2aa4709b41328244aa3310d421d94f4aa1349742409064a9fb10dc21c86c309e553d695b85332539535e30e860b0c32184c50d54d383f2548a945c47f2515518ea799499299550fe21b843901fa03fca1f5443886e10ec0c9819528851ec608987b0a887297c7118a92a87f2a243d88a32a8330c8c17f53db852e55720bbc3eb02ed2ebe0bb8baf2b8d4f6600c8017045608128c8d13d06ee46429dbc37306ea0d74876538d83424e069a783928bdf17bc251534f8ca61d24aeb53238f3a5e8a97dd33904854a2614485ad10b546762dc828928553fe63fd85750ec13fce329873d2bad3fb633d867d0fc53f6eb9796de9b8318dc6e04fc7a1f20d8488d4385870a5aa27ccc7fb0ec13da6470949296bf05749974b5996b22d7c1ce839919853c8e8cb91a90a6a43e26fec1a71bf93c1e3eb87c90ec13b6ebbb9779233a18948cd4ed18eaa46ba753c8031d4d2d7e5a6839716bd324e1cc8c929d7b0a5cbdb81d896b3329c5ac83a319ed3ae617f82fb0d120f4a73dc2392de539367bf80412a1138ce30784b29bfb1cf42b2451f886e119c0d385650a3e18826efc0411bbb18a432393d89b7f0ec476882f69b4742b410a90fc9b3b18dc6ce4d93808a14ec6ee84429ab34b6c9ad4d4d83461cf42b7856499f303fca218cabaa5a5f1a5dbc2932d9906de3798357036d0e563a48394974b12046ac8516956b164457d4957aca656ea406c29f2f591e0e3c183d68f1b019c219930510121454ad647898cae4d6c16f469789ce3c02345c4e72079192e06c868b05fd1926bec85288b0f0d841b983772225146e29f9266880b15c40a143fd8b6e17821dac1932c6e20321adc39d12990ce634e92fb2741039e401980680c35d2c9ad400d87fa00347fc8ebd01ce3da40308e330c620d6c208840f07f20fec11c87871cf6010c071d4612599018620784150672))) (q (ReplayFast.packedGroup 6 0x421438b89a884374214280821b20fa2a4c129c7171495086e4c590850fe2086c0f88a9b2b6e245c47b90850e5e15344c18a9504b609642a585d7122623842808787085613f427a8aa7151a1adca368457124a19d438587150ee5086e842891711ee1cbc2a68253122623fc017801d0876162c2c6867504361b6429f84590eaa06248aa44598a7e1164280847915361e1c21d8493211a454c81884cd007625b48ab4757807652c236cc8f10a82058421d8435210a4a643aa8e688437244c47f891711ee4214397854d04a616343b5858b0cea152c4ac850108f22a6c3c3842b086a10ec4bf89d504364a5c27e84cd15324a6494d86452d99086e4bf90850fe21cbc54d8787085618cc21f88bf118a4c6443389350c8a115c3928757094602fc10d45019016140436c898ba10a2a5c482c717149d1b66b5f843708765dac54d898b0db215ec14e9673086e10ec2b98e230f8e2a6c84287f10ef627f4ba2891f117613343d583d9120a0e94a69498b8db210dc21d96bf2ed61f1c4c585a715361dec4c887a893172a6c3bd87a68db313e454d95b703e2421453889cf14de299c5349655122e244c47b895911c2573c36c832914e51b660f88a71210a1fc435b96f9232622ba280c80b153607c4842843928de13e49d9919d0a0229ac5388a6f14ce29cc534868f150216a487a86630d6e1b62405c4370876202c05885731c462a6c0f888b113e9202e40589851316133454d89db03e2273c4ea95b713b216a44c89085176e24649738293138210dc21d898f2ed6546caff499187b20fcc948498f8f8e2a6c0f88e81139d262e4e889db130a42145db8919128e2a6c0158435003a10e407c84db0d1e1aacac889dc9017202c2b980b092ab563c282480b92aa00ac30c8437087210ec71181a30ad21f5c3e7880b0a0a563c279898b04de0bfc30e802f1a91202e21b843b12aa068c2b487cf0f8e2a6c3558a9b0c3a182c30c86130f52284c50d8ab11015262e0f8908514e2299c5398991125628ba4aac025003a15ecb29492b8cc63a4a480c54d04a650ba47dc407081a271a458c61d005e0d2caa448af886e10ec5368e2314b1202e84283d92cbe27aa2f1d2670a6649d22c7c7cf0f5507c60f88a9a8a1b0ebc20041f1ab6e07c2126c80b012d07c650b81f129ae284c3558437087609342e684fd01624f74bb5424d8b5242144b587f109ee1dc42ea8409086e10ec1268a7f13a6275c71189cd2ece058c4e486bd14f9093612691cb02c509362d48289210a595448a935f2e0625ac27b8a2b210a1fc4204824d14ba1af44aa93b4849b1fc42048731276a1af452341f1943e285c5408409210a10dc21d85d50ee207c42868999152e40ec49289291162250c47d88af0bc6163c5308e2315421424480854d13b6093478589fd2eb20e94527458f8baa2a0481d9085133224a447d8925128624ac54b872d0b1e2a824c0c1932919163e81d898109fe163a4c0c99d0a0a2a3c83e89bd05163dba396c5092d89178e81d84f50b1f5d74542450d95024214286858f09f2178c35b86b9151228c44b585a902c65d9c52e45e394262a04286858f0ee2175420485a90bc65ac4489458f8ee217542049085132e25ac2d4898f0e62163c49289131559163e35b86b9132a563c4c5450d83e21dc42ea8409210a0a4cbe389130a1a1cbc727858e8a1b5f1c48985d5210a10dc21d850d1526388c52f87310b1f249435b86b914662a22286d7c7122623fc14985d50f0e16a42c7858d0a1a28b44c0872d0e62249435b86b91516563c51a472daf8e24644a3891308565b7c49286dd2d121cb433796cd8cbe2052516d7c7123e244c149843708765b34b6f89250e5215a40c6885d01fa03fc51656df8d6e1ae4516ca5d2b1e28b2b66d7c712260a4c39889250d725b340b1839f26755b3638b8a2aad7f04d4aff5317a62e39bab58c9250e5210dc21d80b109fe5daa846c02f003a0622842c61d0c1618643098a22a0ff41fc842847b211954b6a9685e4a727115c2899392ad534bbc17456879e1627f2b39c3f3277559563f88e96aca702dcaff49c181fe03f44e9958f1391087e78589c084371fc474b891526be0a242d681e9043e0d9c10d4955886e10ec397873112a958e6aad87c51ccd54661f489eaa9a70e7c51e543f8d725d7a9f4c0af27d14fe635e9712a5731f1ca394999886e10ec397873113312a7e2eb85d5153d2a3e07f80fd151d26e621c843b13714ac61f293f894bb10dc21d8a5d1c462a2a4c7c4370876263a954c289284e247c2e989e3081a03f44b88f6f032a5bda953c47f250d28b621b843b145a388c51a4a7f886e10ec397873114fd4a961e783d104c64a563e28428a5234fb44fe5289ad7e4eea557c7f90fda2aba90fc26d03b146a63f69454a34b03eca1f445188a2524a81dc6b70d722a3e547958f146d3f461f980e69467563c5194f2383d24a226f4c0bf0cee0bda687c2730fc5255651e8e231495226631986f31bd222644aa8fd0975f1cfc1c749c782c628ca058d5ff05ce02c24c9c1f7079d02c64e384370162343c023863713264b3443888c7175e10d421b84cf20752ebe31b8baf1fc9343e8cf847b235d2ebe21a84370876343c23d853325712a0e936847b24f5271e21a919713d60db44e34a77854e18c433795750581264e21a843908762a0c53b9291252a) (q (ReplayFast.packedGroup 6 0x66c396816d172121d601294ea90172aac3b9c025289d1cb6012861d0c1618643098939143519860128a99155605b4b5a89388873086c21c8a1f065219844ce80250bc2169c4cd4661804a0a44b8481f10e7e10dc21d8e2309fa00940f889bd151e2a147fc808f155e515232ed05d08f6419a287c025086e115e23e8481248910e621c81f10e7e07b221cc457087202d45434439886e10ec7118439004a10d421b843b2f2e48fc91a847b24a510e60f894010c3a00bc21c843b0a1d115e0f89401086e10ec711861d005e10e4aff8571150e115cbcb850fa91e0d3222bc025086a10dc21d923f246a11f4830408d8e6e1cb2012c025011a187430586190c26284c50d8a290b6a54649f64319864628da012c025143e0c6419489888633009450f83230d56023414884350872535ca28845709b617341d8402586320092285c4f30a09115e046957912324b9c06e8fc513c50c6608b86d3011a105c18c847912aa0caa012c08d0fee0c6401281f10c3a182c30c8613087626245128a1b1a9a0c8414a8a1513c64fe427c8a0a811b27f4192808d1311086eae38a1e82c716dcb81408d83e2086c21d8d4d2b8e058c18c861d0c16186421a8613086e10e44f18a1f12ee285435c80fd1426286c74982932f8e3e7467c865d0cc2244c48c936325ce25849ca8121023e019433880bd011a120423f92870a1e4a12215c8f7290d0c6650281f1043615c49e5421b934e009601295bd074627aa0f6c8010eb5078628581f0804b009417281e103e21874017842b0631009622b80250c26086c16f81ec8437115c10d816288af07c439f845713fa200c3ad445788ae07c4aff856b03c20e8c51f8a490ee6293c9fd89ca8ee7292c1468a4f28a2393c1ef8a29087251bc526471581fe5272385d54f10e91b661ab88988bcf2444a4c89608b17228c435454d8fa21eaa280c48123d1115e21b843b0632388c012801d035e02dc2ba95fe88570d345d74407900620041954319863227ba10dc39d074628f20f0c21b073a0e8c0f08a3c83df4ba448841e184360e8c0f0898d09f226341908a47086e10ec7118a4b131a0a345158a4f0ff24fe427f8a4483c3115c10d83a3051a07841918a510fee07bc043812125ce15320f7c2d303db182c00e96a883c3078422b821b074628ac385843b0872523c21b8e23153e292c0ca8a4d080e07b40f7842b2996224448d850088570ebc215854d92321402215c6bd12f610ac9738a4f11e64e8448888870112022c40b4407851a101c40d89130a03537452741e188ae086c1d18501087610e4a4784371c462a7c14684071456292c52381950e16162c0f0881b122615322c5c70b03e2179c13a8459058a1b642c588b88e171fe452746d9af5e1b642c588908db30f6418482eb2762546452b45e7886e10e4a7e84f314a21ac43e887f70bce224445c830b2f5e0bac1ec83d48bcf53f452887f70b17246c2a6d745149d152e20381e91bc91406ac78a4688af086c1d184572b1e140407f8a468a03086c1d184570642263222bc5011456115c4c6450181fa28aa22bc10509f2291a10dc43b0872523c0f8816313fa200c01582530436115c21489b3054227542a585011312095407e8a8f14761fac954454b83e2087e401821e8a03058c4fe802b03e2200c129821b13aa187430586190c26574452f8193143610ec21c948f0a022aa4b8f83270fea2aca280d169142d116639f839288af27f40f8880304a6086c4ea843b0872523c21b89fd005607c440182530436115c7118a9f07b227ac1928a1714520a0c0f485b32a722144a2188fb132e469440d445794be0c661cc89ea84a70fc4733421b83e227f4401821b043f1cfc3ad421b8c3a00bc0d7801d0306058c01284350c2610ec1a582df220e086c1cc837b139644640b59114843700ac532871b147907c610f908503e2275438b89ca83e3284c0f88a9b2a92086c0d7861d005e007421b843b030e0d2cbc495f083e3087c10d94d7051e421454d81f114d6273c12995b714de16a42f3891710920c640df816d147d0c6610d8a9b210a0ea4b43421fa10a535c3f8821b153607c410f8a6b27be56dc48b8a6f11ee094ca0e83a11c7622ba129c21b03e2064c0ca88ae843f2a6c3bd843b0872523c84294d70fe2086c0d78437043e0ea418c93f1283a0634058857707b215a43e382528633421410d83a929ae2a542d685e084a72a6c3d584cd0f51087e54d802b93fa0fcc3ff81630ef600ac30c842904c60bfc1ea421b8a0213fc0f890851426115c5099085120a2a6c10d85cd00561864a6f82ff02c6094c18c821f0bc10c66035802b0c322a6ca6f82ff03ee0fd43bd8411052e22c47cb8245034225d43d583192571094e54d8a132b6e42142d487171499086e54d95b70436094c54a89d50b5a2a5a129c2530b5216dc4ec425393b616c4552421b953656dc842821b04a611644de8a9b03e229c412d89fd210a00bc21a801d0876062452783a51cd111663f885e727be0a4c4c24253a10a2a544ea9655152d086e54d90850436116412989d5136e2a5c12d89fd2d222922129c2530436116454d95b70a1227648428a9b2b6e2a940f889b9149a5a444fe825b853e59ca129c50104b641f4549850120fa094c8424459953656dc28081f114d629bc4d7850920fa29b222bc717147d086e10d825b936e) (ReplayFast.packedGroup 6 0x6c4b48a1305d21d7c3ad81d11fe64c0486d8ed508f62802503c72d11460c1419589f107e6286c5134987914600a400d961c920b1c5c50748af856a0abc15991d506c2459a41dc1e91209062e27b818a8e6b1fd436f471581fa27820c5c9f91432261c65589f90316261c5038a1905261cb435c94491cf21cd47ce872d1076126424d843101fa0a9438a942513c23a4472b8913006a019c312864511fe1a7440a89370ed6030c3c6858c8e2b1cb441d82930b5a160c2c2871529e64b9c48c96ae8e2b10c4149872d01fa1fd42e986b911460f642068e932d5e1c543128913006a019c9b188a5124a255c1be830c9077126c14980fd0fea1ae49ca946311224d8c48d883912863a5c09095950dbe00d4312965c8e6b261c4fc818b140e512450c872d0fea1ae43c5889112964e54aca86df0c4a1cd23c5c91b2f8d1cd6aea931925fd062e4c389f914321cb435c82931f3a281c0c582932a6e22bc48c418b8e5a1ae407e87f5140e062ca2e872d01fa1ae4149818b11220c349ca86910d261fd42e9873511d220ec090811f00ca25e450f47358e5a03f435c818b11220c349ca86910d261fd42e9840d054a512473c8431018e01c4512847f143e53cc74888330b561e2c49294c10e6a1ccc4684a2585261fd438a4a1f9152228c1ec872d081a0a9401a89572b7e1da4414892901860df20c5c6910526246c41c88e72af6048408f8035289202fc0c54a1d832606544684a1b8e36283a4fcc9f9064e287250bc3d928a527e650c88a307b2514c4fc4a15864e100a509c72d143a2864749898693eb17240fc89f4941702047754a05936e090a4fec9cf048527d614c93ea93df0a5c9ea824093d70d8c8b749e3822200c24f0c29328252776785832a8ac31584784874106950b3631a836d059a3c7a4edd63f08bd14760a0851c93b3321465b8cb9193e160465e49d780c240f4b4249d586ca0aea4e9c28b011e27469bc975c91a32344afd464f8c9e5ef200ec01d1d79048e00e81228f0300743c04201803a0802167c01d059d273e00e94ec939b0074a0349cb803a5f3a4e4c01d2f6d271e00e949493830074bb440ef803a03ba4dfc01d2e9d26f600e97328d8f007436349bb803a56024dcc01d29651b2600e86c8936f0074a7f46bf803a1afa4d9c01d271126c600e934a935f007497149a9803a4b824d3c01d25c900c600e80308c430074310499f832a5a8a4cec7930d35266e0208440933309c46874421852210820b1c28902c505de20b81768f13020c3c44997852a4cea4cac10f2df51a16189868493231fe4ba2498f8ca63f3a4c6c7792db90b2e31982ca8ccb18ac6ea409d833e02720fec2950cc902660fe809893171fe4bcd410b803a0c14396810a80d317540344989881657d242dc28910b5261614496c68dc30a0c37046858d0a4df242cc3a310b1260e1f6964e92ff18c4986496fab8a25ba4bdc3a1201525de143954481d31fcc0744975874e585234ac62f0d2925a605a975692c70ea4a27495f805a006c0c442a185424eea4aac289272124463968305065524162d9953887770f6c482437d87720df41dd4905872e403a47dc9bb14f60a3c4d848b5808256fa458c2b505622eba451c9e7056a0abc964437d85de0df244cc29f27751cb650c89e106421cb21cac3950aed026e0d1809a8e5b22644518987052a5abc48c89e10e5a22be97382af05623e0499848a393c20c7c4fc489993c20c8c50e472d8e5a281a442d43507f121d607f945490170a54a1d479b85225d623b9c6b72f151cb608986cf178515260f38409050a17643b487e90f3625a44b188e704c224942a48e788cc30a54a2b461d826603e230cc2b5055e44441b090ee8c271fcca2a41ef83de55e2305c3f71109143e23e863300760dec9e395fa890b1544a35443b87a60f3c3448d988873354c5de85b31a9510de39d8658886b1934242442b807625b21d8c5b10b7616dc6c4431985120a1c1428af88437007413a810d0222077409181d883e31fdca2341e183c241ac23f926883c311f423d9076803b00744f540b1851a5f24758402b8fea561a00ec61d0c161864309801d143500963fb97cc803b02c40f8802b03c215c400e87f5004a285450989a7032a05b4ac3402b940a0074369847900561414ac7801d004a10d421b89e3131203f474997c70526246497381210a1e00be23f923080571dccade401d804a18743058619086a184c00e8437087200ac18c92ef04360a340178087101e0ec44f78193143655a43fc83712b090ec6015842b005e0c640478329131900be10d8319087200940178a3d03265a8c527402f887227bc18c828d0c3a10e4017834b004a21d442488b512be0ec418c828d10ea212445a8025083110ae21c8a63063200ac012842b133e0a2c047900b10964b9c5ad8a392b1e4cc4548442b864a202c4fe4319843600ac21c81f10876269c6a6880b0cc2284c18c87f9052a17ac3968917147a10ac5254319805610e45308aa10b020c62396c61d087200bc1a580252ad25b541d8c3b107b628a4aa489f48cc313dc505402b805658da281c1d12b3900ae05881f10ae2078421c80250c3a00bc00e834b030e140c5318aa315322aac4df8a51033605b43308753156600ac888832f14e5140e0f8857103c210e40128503064e27f43b98a61154226f43328a97149e)))) (q (q (ReplayFast.packedGroup 6 0x36e413981b301ca01ac0b080111c02135475587551749287e26c942310da4c84318964b28ca3bfc337968d1f091aee26c8eab0c521204bbe8ebb2d3e283c74e427d8d76378c50b8ec100721364072806b04fa18dc26784cd088638dca508ffc94371364bbd427d81ca09f403546bb9bc603940358511090209f62638f9084e709ac13c8a1b04fa09cc7a681610d75286e50b8ea11b8e09f413c85dd04d609cc72f8f4d143615cc5128f3d2cfe3d2423c84d92bf9286e3a6803909b203940358511002206cc70a94c509aa120479e4a0f8c66283a50bcf7909b21f2c3ec85110eb61aec9f08c088e9f366430382c28bfb0394263806a89b317f426c8f3506e60dd450d44d98bfa176c2ee8a171e2e59ec7a486f10866039403585110366189c50f8a2709b23a843a782c30a6e38545118ef9055628a47b184c11e8a4c0c33b8f3d10ce22fc7f24a298bfa06cc2ed85dd142e3c5cb3d8f490de210cc072806b0ea222fc7bf84c71e79288e1de92ef07f6005c18f82fa89b317f428886270366176c2ee8a171e2e59ec7a486f10866039403582a706ee00445128e151e7a136429984c31ec65aac5118f44944f17f450b8f1701ca01ac5138ea106ee397c00881512b723852513c5fd0bb6177450b8f172cf63d245138f3d0a66039403587a51ec6287c28881b30de210cc1618e151efe22fc3a88ef9077a4bbc00b80192cb5289e2fe8a2506ee4c0c7504a2581ca01ac00884d51c29287e2fe8a171e2e03940358a1f0f4a2894750863f06ee112c72f81511e412896072806b0f4a3d8c30385110366176c2ee967b1e921bc4219874f0c7a3cf499b88bf0ea23be41de9359004e0c02511cd07117d287e3ec87cb0eb614442fe85db0bba285c78b967b1e920394035827d04f209ac1398a1f0e9e18ec31e8f631e7a288c103823f1c2a37bc0d785771e99288e0d985fd0bb6177450b8f172cf63d243788433266e22fc3a88dbd1df1287e2fe80e500d6176c75083772cee397a50dc74f1d41285e1b185fd1cbe17f41b08f791d41279e00a94ae89b3039426c806a8bfb17f41b7874e8ee30d2c00c92ee8bfb03940358a1b143e59fc4f3815106da3aec2fe83691d4a08f450b8f0f030a06246dc81af006601640338eab0ee2025c299958a93cf0d5c4f34a1b9436287e1b6836f1c95286e3ec87cb0eb6039403587d904f20b141c983570bb60db474e83692a523a9411e85cf07e655ca50cc04b0311285e1b68ec0942732fc66085ab198d283e1b1940e940f4c644758dba805300a42dc85ab173127b699b88bf03be04fc379939f0c664cdc19788c5074258924f3c36d1d39268e31b96068fa70e6467a478f842a364a3b8c5fd1b7211f47554661980630142d58c0a8ba3566c007960a8b0b18d41b09770876318a40228446865f4cdc0228e2c81cb1f2c3e985a7065e1e9c25c80e4865f0cbc1d8877116d10ec62ed83b10b0a16a42d78bda8b0b176c1d88bd70b6a2f52072c0e50a5e1614b3f853d08c1161629c84c91f150396347832f0b4e1f4c3e585db0bbe1dc45b487ab0d560f64072878f17962f045e48bcd0b06161435b86612f260fcc5d484090bbe2f0435b8bcb0fea17745e382790ba21f6436e94e112861cdc4528ba12a220ee23c7c32f0ee22da4355868f0bb6177c62f85ad0512356c52d8d6e81cb0cbc3b880e516d11dc619785db0ee259b45e547718bb635b2072c5a70fa61f2c3d58c5f01ca13447158215002103961ec86ab0d1e0cbc2ed85df179a2f0426884c91c563e141658041119220c43b880e50f1e0fcca2997928ee31adc3fa94e328911c2e031824c883b010ca62432f93460cbc3b885af0e1610741ec85a70fa61f2c13582730bbe090c06e80f515c6315463d83f718725e94b838c7693471c2c20e8161047259fc4f680111c611dc64d1870b865e10742ed85b50b521c2c63a83f7186d1c2e50b841c865f176c62e89e718ca10741ec83f71866177462d8bff18be1fe41fa8c250ee20a541978c1304f21f641c8832d0e15279e2d58c5e883b176c20e89e713e2280663285ab18b927c62da85a918e9279e4f389ed8bba176c6338c6f0a12317a4f3c41d0b4e09ac13982452cfe091c7b389a309761344635879918f5268e2ed8c6e883b169c1358273048e1f4c3e58f64865f1cdc1cb832f2e9a10724c3c32707f525e60b0801092d30654ac3495f805233b2488c7eb2951241639b96c48dc71b9c37148af8d4a1ab44e5471984661a7a387c0450881186e379862d0f2a19c4392894f2626077c6df461982a239ea2b0d3172b590bbe1ab94212b410b2631985390f2635ac4ae42af8ac2069c2b142a584061e14b3583d30c96062e125948e80532e6c2d98ce68037279c0c588a312221094482825307ee006c15a82af0052261c30c836306ee45b2014c60d0c361abc00d88af00521cb415a82af054a0ac44f689f112f2289c19782ef0e1e1c648b690b7236e480416495752f31241645180290036257c1f9890513e1257e4518401075e281a482c2b5055e27b4197895f22da22c61bb91108c2b1de4845402d905256fa014c9050c3e183430d86151162288a00dc9050c3e0ad4306861b0562185400d8baf1445006e00d839913d9006e48280290036268a014c61f0c1a186c30a8a228037228c39683050656109415a802d00460abc30680290562) (q (ReplayFast.packedGroup 6 0x1e8a76ad6b70a453b063a3826a9d7b1f3c1e083909d7745b41b190ee9d6f18140354ea59d4a407424090de9d571fec4224ea5a1a6436423f901a855f092c1574ea18a7e28d23e9ccc10fa62d7233ec67d0efe188274ed0070e8a1882575d23724224a7c0db91cc94e33f1c53896e695772bb455d839d15d53a062bd91e50ae9119e23386589cff2c245778713160d15762ae81b2957b0a3c55e45618eaa158273dd47b07ae1e142914e5f830a0a7c4104e578aea1fec8f24e4b8aae15ca71dc9771c6f177c9dc4e31a13214cc84d47a38f4609aa715c53d0a7e48e2710c539225535fe6bb8d7f0b722f3a5eccbdd0b6a2f6270ac53f0a7a4a72702c64f08e538067009149206611f48a64e019c02120423d902e9c0340b423f913e9bdf0fe420187a1150e50d23a3c7470e8618826f2c2010b45378e30b834e9ba3506caf14d4f8fde1fc46a74dc7a2f6461c23d917c85df1bcc1774a27852e289a6ddd1af232e11ec8cf4db98d0218826d7c26b07ae1f643a54da187860fe26c9c3c301aa1caa6c4c3c3036535c63ce87a104d535be2ab826a9adb40f467c455f8102157a6adc0d102293516914875524f5343e14b82409a0f06e46e484811ee505e6a05817899f359e4946908108f6421a280d04919f214048254cf988f611f48264cf59a8234fc5dc4cb993961d6a655c1c9039e06ca5e0c1e11782498a64fd663219106de3aa8627036d31d688781bb23b110ee066843b05f531b606580f898d718ec7ea4c1d8ae21d7a5b4cb690d5d2f5e16280c5036626bc4814bd58ff61ea25e4c26f04ce09125e3c7cf0f8a1d6a5e1c5710e952f06938848120d92e6614b930a97230ddc88f4b699396135255fc0492e8654fc4d48a22956715642384ab18396074c0d94aaf89b20b7a4e6c8010ef61a9c4e5826b0d822732556c9cf036504c60a88030824b04c409281b295570a640fb8242955326c43d34aa798125c7459c4aa596422c745938b290b022cb2551d57317ea2fe4550c39f18112a7e54d88708b4308042d047818f02167254dc03d108220bc9d14a99abba0ae254bc7d50b452a56928821521852a4e05f934495132a249d6499daf3222044ce4a8f807e4da45474a918d025b3a547c03f1f612a36337889c951719bc9a14a89ab063eea543c7d90695166e2cd86878d0e12ca2ccc59913312a163cc869a867319c419c4a8198da313c62c8bf30b02307253fc7810b45281e0a08215007a281c41e817894fb02fc13e4603855215fa2e8d2db28b259ea2bfc62d0cde10c42bf86f11246180c46c88ef0ba100a60148c0a8963080425880da94f707fc0184a7194e23f1a539d0a5230a08548774a7186be0dac8fd4a6f8b7216ac5dd4a6d83fe29ae0fd803094d31d7439c834a8abf157ca7d4a67aeca54da532c64b2cd5298e3a696d694c3099ca4b4a5f882606840d94a5d9eb20f42083c10d020e141252cc2990bf9295e1928ad293d710540d1829713664c2c0ea80a9139d161e2c389eb21e129460b683a30ff20f9cb2b4a4f8c6e5aaa526c10b0639292e187864a80ff01fc03d81b29493123402d4a478c4e4bb2522c3c9036528fe2be852a947b5a142934a3b804e061a51cc2210365069e2b293a5034e061a51bc73d0ade1d7251ad1470a5e14e48a14a338ef60fcc3d54a3181aa06ca517c29b03ee0fc41204a2d8e7a15ac3b04a0b8c620aea008c0111415193e008864e940b004450246e380221b8a515c0111a8928a60088fda944f004497d4a2580223fb2324c0110c91288e00893da803b004400e438580220e1250fc0111f69286e0088efc942f00447f84a0f80226012095c01102551c76008871c93930044bb049b780223ada4d9c011139125e6008972e92ef0044bec496f80225efa481c01121c9211600892c69043004478947e380224ce23b1c0110ec51f6600894cc8f970044aaa45fd802255722efc0112acd177600889b68bb70044a67451180224e6a26cc0112789135600889b288c300444b7427f80224cf213cc011263d09ae00887e28367004413f4145850e0f9cbe98976827b0a5cbd840e5ab9a12d4a2c406b8022282c2394069827a08240bc401180d2004423c814480d3004423c8279087a177c2ee826b2ce23ebc6b88510802309ac0d984d509123ebc28880691fbe1184072806b0022133c71b446184f214cc3148e051192231442189350bf901a60d9826b09aa14442448faf1b4209e404384d90bba176c283967f2d3e39fc79280450a7e381423086f3117e2324462937703be210c49a875500d24e7c410956303260a0c6c08845038513560d9849304d506ce0d985dd0ae613547608a1b04f117f613c853f008a1364072806b0bb64ccc510976e88c309e4b4f8a0f1e4906ce2fe874d04f209ac3e587d90a221d840d9862903a2118402295028bfb1f2c3ec8abf0ec109e62fe82788d773bc479644d585ce09aa13ed423007e3bc213cc5112bca13643e587d90eb63022139c64d10cd09ae1398de304e609f46e88279143609aa13ec27d04e6039403584d5279236bc4bc93d084fb1f2c3ec875a84e709cc13cc479028a09f2139c26b09b25dec01c80e500d6176c2fe8635058221c441784cf099a12dc7108fa31f0a287c05f8a2101d509ae50b8ec1142e36e4139827904d6288c0b081bb03aa240c35d85109447285c7258511142e) (ReplayFast.packedGroup 6 0x4e263fd97a2a6fb03f49f953798b3206ca9b4c74707254d9eb42846f1e02194c1c94b6b8c522daa040c38f01020e325b5cb6b12b54d163679344a6b31cf423a4ddfa0c6496491b8481238249648628ddf246d4d2e19489b509ee11ca9a2c11306394d0e27b846e8e9709ac327874a840b007c102807ea67b1d1c1c740938076024a99dc03b008a40a299cd45915f528f651e95cca5bf5bcc6ca814f029a0494a894727884a108c1e295e92e364b7c135838b1b110d3e8b4834e8e431c9c2f88720a53f1d5494f531fa5ce2d6a98bc73d2ccd4c3635c8f9ca5ff05641ea52fb86da0da48c54b91972245e2976c8051ccd4b968c183732451344e8b4834c94cb29942e84a6b87c20fb468943d187a20f4c17c8a6a996732cc1ef8cec9a2f345c6a0521b827e050490d523f911e212a69ac617247d345e2f08d169a17342c1f18d34995f32bcbd58cd0a5c75e34bb652e1832633f2613cb8503ce309a2c3d3b70b0d0fae6328c3307d62dfa6bcc7f50fd235e28f4c26d23d14b1e119822703654aa67318576a52f0d34a8b89b6a2d305548b4446788ce26c2360c6c10cb13a8613c8186946b3a8429e8a34a2af3334a278cb69c47464c71145998b32455a537c15902aa29bc1a452018ff61d6a770d5f71dc24802846c7ff21194a461d4970aa133011c84c528d8f9213ca935c7fb197141b68368c2ea4c71fec3d54ec188263b02871d0e304264562929d3b922a127b629f89ec9fb701047ed5099807e010c84c5085a10a2c92922c7d70fa21c1c36347598ff61d6291fc6090d5d48463e787d10cb1480629e92a0a153427401e90a8a3f72dcc60583e517ed47a613282409e9b07447a649ed86c627b230dc35d0c354756147956c8437099c10d454b850e152a1adc28d06b504ae064812a859f228c16749b3852e26ca79ac2771e6901a601e8068a39b18c4b2551cb8a761c3a5e9c04117a5437e38190de9b1b1fbc6c651a5834a51d2519c7ff146526563f893de931f067c4ca477d891e5e42040c081131d02663be8098816702b405280b3003600c226cc2c509b1152607f85489daf0a5c9b3406d855201b22a5c5d50a951e3629b8ed6876b102c1da46018c021e321adc6b906b504ae00f812a81870aac06148538816214a405c6b71015467e1f89638870b104c1c24f2988163ca220ec647083946764e7953e9c5b01147168440a32f4a7429e91448d7f0ca400d86be935f079ca9c439187225bfc4d751938e0a5a2c96d516f871a0e4c15a8746938f5bfc4e342cda56e4afc8d686f1059945b61d38d2a994b0e941d18b668fa71f4c5abcca516960e5c5ab4ca5873a0e8c6524cfb96c633ec1cc8cc6a2d305640d94f79914626ea6a4c02703fe352266accd5194a322c2c08ce28f0325dc3c049a7934e159235fc6bf1ef10c0e06a83029d433a849fb8a34810b269c2a88084a2af177c3245153985e31341d28bfaa28f3134617839f181d40762099711203a09aa7ccc73d1f31450eb698b352e1630f289fcb3118f20ea461c50d3aa1248e2805cc2f21a6402a74ece9d04d540ee826903aa123302c8488bf89e3b527c78e5081a1022c9288cc9911879413682696fd187d29d61f28a74a07740ec602510f96f6313c62496b9185d43d63fe87aca0fb41f461c50e59892513c61750df87820d2286dcc051812540458f4a59880629641fd50d396f60f9c5fd509b97120fac640509187d62dca846c77904d5422ea278c78a10f5a1461a5085a89e2cc2840cb3707be2c8a83ed6d118f541b662783eb16f541361f483e71715412e0829168a093514c5fc503b97f2302cb5c8b72a063297cb0b93e2910b221420146a982da30ca351c6a30d5232e235dc03f0d7540be61e93ed18f140b66179453189140763a4857289b3031426c4145987a2e24631814518e5403e602944f17f1402e6179007aad231227fecbed182e319c2c08c549fe3193c77f4a77886229da555caab07f53fb62d78c6e9a5f08042cf4a9784e22a5a503c531140d0f2e1e594b49a3b09b406d89ae8dcf1a9c35086e7197107ee1ea81fb150e0f4264ccd1d1a4633ec697858119313f7e1a58f748f971f2c5024fdb808a42423a2c7450cb1119e3a2846694df10440d940918072024221cc43914de34fc5df44778102068c23b4f659eca27027e7c9a9006209e40ec4fc78d120bf221ac42f08693f163a485769567004455981b292df2f1c8f2896e9f6b49ac83c848125053ebe68b94531a81291620981ad148a4d6a7d4c5a727d926661e689989f4702144e74f9785fa0bec30797209f231ff43d44f8b867e0fea7c2c28b159921364bc85f88703064c42683809f030164bdd4c9381aa55fa59dc3bd0692185c739432f8a7e0cba553caa716760e9c6494b3b96762cfa7bcc68d0c413d9e134827703a9147e06a830088d311a428f8fa89ecb01440ed4d8d8fe21f9c6c64f63a2a22caa5afcb5f26b53d663bf83d69b13362450d475993961d627a6c9e72c553d2655894809e8b28943574f3da8121d6c39f82de96770e6c59d43c58d120f1279ac155150d3cb64018a2c9e4b1ab43528746878b0f1417e4f2192ee4ee278fc2fb05fa005c30392ee9e2f18144814eb7a98e088c75b4f13890e500c6accd59265d3bfe00884749dfb009c08a4ef98c0a531a778c29904853bae26c89028f4758441a5479f8f3e))) (q (ReplayFast.packedGroup 6 0x3074191832710020cec194820b146e1d7c5e39449039e072407997a7005e0f742fe8f1c84171b4c0678f0d26ce01ac60e8323064e0cec19481db13de15bca2480f3a21e41f4b118c9f289e30d45f28b79181a2b6461f840d01fa16e4105819b0f2225c2067c0cf00d620049b383290da628dc774875b0ebe1cec2b881cf03924d0c22b884d005e4bb478694492f4d033e9b38329003617fc1748327099e033a035c06b1c6230aa035c0f300d64d9c615817d11aa0ba48178f3127ba51cca4c48d598564d9c079902f052e01ac7c883f505d2531c304823d11aa1de49e686d306463c7c6e993dd09fa13dc75b976b1bbd40be03587af01e617340354f91847608e43d746418b9a090a2ffd475278501ae8178e3100d603cc9b38f9108f217fca3194988bff4b5ca4c406b864e4d9c079902f1f220a5c194801b005e4f6c0e485ff00d608f411183fb082217f400889b901a6136a035cf9126ce40bc9ed81c9005e0c9c079817f02fa11e414b832900360ba49fb94c70c0a3c7420881f700d517fe7c89623064e03cc9b3902f02fa17fc32093f6a05f40bc7c8506d946a525a817d36701e60a5c0ed84791ece4f54530930b0ae53e4627e8d429c9700ec03294b09c6359d41744c2ba6ce03cc14b81db27aa30aa620ce310a7e4352615ca611ece4c2c27e85728c07042c65540f38dd203ca1eec26f04f63fc2079cc4109ee11e4817949901e507865f29493186103ce0798c4127b60784372802f064e11e41ee8e4b0c050f7620883f881e70c8c62093db0dca00bc1ee8c9f064e11e40f086d309ee3c349e280f321a60864a4f40f38b8e15cc2ab876301e630aca2787f117ca2de46188c0d186e307c35e87312e75392e725879e9ed30bf432582fb0c2e009cb6c4c41864e299c0f093670d5613f417491472d0a51cc62083f9234a180c2b98f3103b531063e78b6b8d563e42533c32709fa43920f0c6e916d60f741948c4109b613f427b849714ce0c9c19181e108063da483e8acb213641b49e28cf92d2a3a9284dd32d04322de2836d09b073e51327b4cbc1278a5284a29940a83c30ca40f04a6787ba310426d849709ee13f41918a669883169c5b5832909fa13dc6208327064607860f08f6921360e7ca26902fad0a4f142b98ca89ed341345fc41e188062f040f093c5205e52845798bb727da244c5f28f69186131061938c4920da5e1a533cc4917ce31045bd8a67189d2dae19386d309fa100c786906d2c4619063ca944687bb1ba4267832707ba180ea0e87ae87bb4d9c301832900a231b4a8980c906460c9c27e93d709ee03742018641039e32ac52f841107ba2dac579907d18564fec6e4d2e9176d0f760dc87d51eb6371424083dc8c83180c9b3832900a231b419384030dca1bac19193d709ee521c9d98dc90c824f8ca3987cf07aa26da320c0dd15e6528499693fb25d255e2301c329099e03749b381db064e0ba419184fd09ee518c0678af329424fec9738919176e4462067c32926ce5ff406784f709fa5c640ed89b50da643940179623269611c48ed86410aa2180a996cc3f18624cb45bc4603946a51748dd92392466180c91a43dda7ee0f541ee4fa39f46091a6e9c1b91ba63bdc7af8f550ce21a52a57cc0919760e7c651511386de0d5c88954a981a232aaa50cc3918f20e7c60b549f96f2513c5c2406b802206cc035810d006103a60748b748e8f1d1ca39549d86463662a4cc3271545525e6098c63073e30caa4ac9a9278528c60688a30a91b521c81248818d362204505548780325472a3dd6db1b1151d607b80f11351518eb4285728cbb072422bc9792a2500be01784570cb95176a84933b0d2b14e43c98694a5a7149c7344d019a020e746954fa3a5a63e8a5abd45316ad515e010811522d14d6639d9358a793192c1fd8f751fbe352401093c922d151469dc8e68a8873a7c1ac8f14a6cf510c9b35449978e3e427b9c245099e09025b5c1b9018a3dcc6838b6aa7e74fccaf15421a8422ae2a23cc3f289e31eaa21c8010ebe13f474047978f2a1e5c92f5435a6625c3c090542f9662514c5925421ac9a2b6235fc73b0d7d4fde3698f0da45a488c82c848127ed37269ed8dc8959f192c26d41ab83562b3a715d6850ae92c863388f0c95fb2c8459a839b163d1a5634a895c959f0444ba04acb959e2bf45654e219c563884890536789fa15eca178ca9064e508427e8b4109ee4d9aa17d42109fa0c9cac4542189fa50842bd93daa85b2b64a278ae2805f48ec017905aa84313f42bd8dc8a7e30d8c8fc4dc98da64fc268ec2751a392dae5b58dc8a83b23543bd83f8a8370c8c32554139cd257caa07d6850aed502e5bc8c31187e299c5f2540780ae5a5a888c35d06ea44429fdd44129e65c3a9f8d25920c647049f89236a7ef48b482c922323724fc601d8ddc95830a145604ab785260a2455b4695a6821a529f5d2392ef646129f0d1792ef6488a9edd25920c6120491b4f0d8c623c3416053d192ee148a8b8c35722e140d61b6835720694f2e8fc836122f54f262758114a78f48dca1c91828b17045413c4205804208121d6c3ad0b160b029e2d03d26cd4ede8b4834a9b83370491152fb80b22082972d2fb25c911de23b8494900b0a7c4028428a76b0a7c4e053b384d209dc0ee46bf8f9e1ce435f53a38ce222729cfc425078a09aa9cdc2672859) (q (ReplayFast.packedGroup 6 0x3a2c0a88c2d1e1e4462616c31f233e5534a644a6b82a206142bb8187044a08c42e4909b035a06cc810972c87c713241f1477186964bfc1a446a78c761dc21f1c01b250e13342bb83e308cf1a3c27a896e87c70c7c5c8863b25de0b0c170801704925a14aa583e3081e1a942a687ff08cd0f8e5c8863b25de006469a86af06964c945218a6b0d4e0f8c1f083ed18594a1e2bb84cd232b0cac84d8b41232a30247108598a32b2d045c8863b0586092490792a9250e0f9c8ca92b718794aee31d82e118d65c0418e52b792ea2c92954d11f2456085485e5287970a0f9c61c5267829a15a2381c151014e1c0c1a3520f96f22e145c38997158d476e3aa9268a3331a049f394b4870346541c09084a32b3034a278c169a5734aca278d768ee72fe46038b730ee62ff28aacab71f39446e5ff8bf9180a0ff45b94ab7851e2ada0acc34b069205649d8511985d2444e169832aa1bb52bc65b50d59d16029c0d08a22a1a7302458f8c0512c62fe284dc2d32d0925be58f8c07180a25bc5fe4a478eaa291a59ccb39181133561b6918c929b25346428cd519812e465c8908986da0da41b790f097232e4482ac37306ea43ba817c6b922ed1a863e386a0a04315dc23292a8a03f0a4c5764e319d1638c26e0cdc122f13fc63aa918e9fbf4b44915467d8cfa0f527c8c0fd076937de5338df7057221c44128097139b27348444f0da0b614cc8304efda03614cc80f4eeda80a0b7a75bc2df05d1290e8898a429a3b34741c64e9ba1ba439c85594c3204138c69648f1d1a8a302223bc47703b9377e9cd93b31ba7015c4104d91a4520dd48944b3981e60ea459c4d8da2d20d1a54bc1f501b51e063088a970f01362e99c92da9aff437cb958eea9a23585c1214cd3a2b214dc95b4a8395064992658c22f044614425dfc53d177d322600c968297bb18d4319862723352e7e2aa855326f12c6e9338efb231915266698cb11912338466f8cd9172e1af42a44b158c52362a46ac411068d177e03c84891dd915762ef855c8e3b1f1c46a86531179090638e82408c2703f430943e396360f8c58a8975173d2eb623d9054974716c4aea418b83160d2258dcb1b12ea2e8a535ca6b17ba0f8c5d646a78d4e0f84ba34d0d851217aa5eccd7f17b216dc2dd8d8e9a17342c1ba83632409342e88d835d226d119e2338e9c99d74b144108efd03110c0e12393af060533569868cc28223044416f4ccf990e279a666d46b265e57aa65bccbb2ad233725dfc539226103b607695be974f13bc24a4b95972a32dc5d38bbe996f0fb41f08d0c996736343f587f51b2130ae615826a93c704344f14ca1944a5d541354c9f8526296a2a6c7c90a99322e8b48a16929b513c675894d1915163e3e3858e813302641a34c87846208940d94a3b802e28ea615c4d90da1308e31a871f8e3e0b025a2cc090b332d1c65d896319b915762ae87d70ab63c822aeca252eaa3c842cc855c86b72d146438ccf196e0d6c65047038e06556a60dc3490b0d2f6e10990e688cf1f442334a6794ce14e48ca4bab868e28ac1a4916909e2545a5d4cba907c62f4257ec97727812a7629c8a9c930f261ca7a4a9d8a5e4a62537c53924d1299ebeb919893b34a8429992ba939b14e4297907a930f14e454e497192e2342c1f483db1a21213614b884c92e332cc660451b8a3644e24a6c6b9129925be1478a5a92a712e428549319976513c66e48d58f9e1f5c74e480b90162bea426c249275e3a2a41fc4812871202eb3592da8ec759aca9a46a797b60f8c5d546a18f9e1f5c3ed8e9c87bf29bc1a543519a5635dc6bd880b1abd0a9662c8c3107be308a115c9b9278503ce6428c97074e2cf2067cafd07320e9c60d406b8652006c035880101e6033c35386a11971082e1a883651d35033e193806b01e65b0440082a5019e4d9c19d874d035e1d7c2b785711dd21d6c5e3944927ba28ac39c83d907f2133c115823d040e0a5c5308ff11c6e082a079c2a5130e03ca39dc22327a903ce0358801054a4d9c774875f0ae2039c079806b26ce1d7c07385710bff5e9c81645db999a514c65b40f381e63c745e042a5882201ac400936706760ca400d82a50bfe176c50a825305d259d431d93c319722f1c0ce86170d023f7a2ffc2a507b24d9c035875f08220cec2ff96c107e61d8c3bd93dd0e720ba4191873b00d620049b3875f0ae215bc067833b09ee25bc81687919c020dbc4ec945319a91cee20881cf298e015c79880a70c0e287c0a796db07ad17fe0358801054a0f649b3875f0ae215bc20880cf06761d340d78329064e0ba41918403040e0a5c0fb875b2d822f1c39c8ff1279217fc26d823d0b9207549e88f35041740b4700836f04151a8e9fa91550a6645222ffc2970586014c11c80f11ca5176e35089cc854b0a9403588010652006c35142a580d65124035936710020cec15281f70dca176c5e383d31e6a029c9e142a580d620049b3841106760ca417483230dca0a942e78bc703f65c64567420b9d4a33e4700803d0c5a1e341058005107e210446289531efe5664907420baee64fd429f8931250d033e374806b10024d9c19d832705d20c8c3af80cf0416015ca6381cf03923ba43ad8bc70c0e182450f80a728f609bc1eb8f7507f20f7611e93dc84174d9c7b3806b183a2004533802f01e713dc4b740cf8da6033c786936700d6) (ReplayFast.packedGroup 6 0x3c82041c11705d2020c75285012b92203a523c08305d1152e3c2854a886f13fc21b4933873e30c2000d1071cd25dcc3518001104e24cc5234b0798be514c619474986525e8c27c846e8cff388c9ad44378cfe15bc21b8321064a04a414e87488d773a6c7898b070d76468423f903e8e933ba4962882100ae01641748f3d28d61fec2018e33178240b233fc43706420c9409485730652072414e867f19360ba416280c5036632849ad87492326020cbb54ca1a58a33ba64dd2c5053a015ca63882125d618143ed8ca12ed519fe2b9816107b20fe42088a1f0366015c02c8203077e0ba49ad95eb1a9d152eac184b70b4910de14e81d50346067c0ce818d2ec63d9c9ea97ad06420c9409483291a2e326c6f788a32d822f1c84882e9086e4c0c31d8b690c2e19fcb6c84f30d4a38cc2a550919e7a4e244814def853a0ca44428def07be13e4a8b4d17853a5d8c19281291a2e0a74bb18f6727aa5eb45e38bd507aa38cc6c68a43211b38cc602928727da2fe268bd3d52f5a221420182b507be1fec30b8609197133d667a8d168ad31a842b44bb1a2d22ec2818d3e328e61f1c37f90310851412e31986270c5a4a8a049d059244618cc049503ba8d62f02810c3c91b1939ee316869d26824cda719d04d2121346e5bd8d0587ce30ba653c397074a3412550caa1194d024e0498d198076591a68ace3308dd33be66a92c9154639ea66ac0a70c12531c75b4c9b89f23c0264cd14722ad152e5e0854a992b513c5bc4bb1a76e545c46a454b8a96514c6778c991a2a325468c8bb10816412a2a5cd1b1a7a326c5de8d4b0a96354a23bc47719aa0ba280fc02f06da203a6a7cd4f154600ba041c0830cae13fc650c4f908e5307e60f83e116f1156e2ad8ca09a9f2dec6268c49188e353c791501da8d60c749a297349ad718cc6b545818b0230d27efd25d225a08548644fcb8f4234d278bcf1705d13ade3088eb69f0f51ac1744de3877a378cb67454b820a152a7b1c6270c5a46d2789d0e723664b0c53e92b29cff198c7c3461ba3e2186c9104e7b980e2dcc5fd8bf917be302435c8663050e07c22e2c2150b892d763ea87a88b3355bc2cc4a878daa5a4a0fec1fd150d2be60fe8b5d05162be20afc27502be278a560c28315812996b3d8a6525b52d760fe8a8716b9397e3f585ea855f3c24157499f99ba2d1c66c899f197537de3898c789837154451a4abd87f6306a543c2931579235646a8a868303088c0c04db9981630145b98a7517ed36be07e810515b93676064811495ef2bdca278b048e9725dc3a54d91986655a462f4d8f885a10bc9424d7b8e2e363a6b0d15924ae46b494e8e1506de367268fc36123f1342e2e985d70bb2358266dc4d905bd335632b8494985b407c6604a9d830e2d4493349d9953a27625ebcfdf06d233525d4c9db23b64b2420887d88b1736542c58182960f02f405f91ea957f2e4474592c893b7554c5c8420b8416510a0a2c527028925ce1f894c88b37103c84640d781ae166a098c2b5026125be1598db8909b3aac80e480b88664e4a1bec7bb06f91f962088dae810b005404244698c1211a23c1c01b157d1dce21789da8ec73c4c9e246b585622f5a2bfc52f0afd15262078e5e828b056c73d402989a21324266814507c60a7c9dd8d3508521f143e380b50ada11e427a848709725adc4b9829f277634d421487c50f8e0c7c34780290c760b8463594c70d5e51cc3b8824927aa28d43c18e7f0d6a2e5c66d8fcb0a911ad652192ff175100a614f93bb1a6a5e8c18f81af05d200a48ed82df00be37dc5ff4029858a0a7c9dd8d3508521f1c3f2868f101a520c4268e8b0d6a2dcc6028ad3180e27944f48bdf005220dc4aa46b5a04230b20a2c4cd07c602d42b6847909ea121c25c832b131e1a3c00d880b12de1ab42c794ef028a006c195880b0ec51ace35986b510cd1d8e5518772828b0cac2c794ef0a9a006c4c7880b028a0b84b3a92ef0cb24f5400c89b10b46149451a949716fe357caf9414586560ba4964830f0ec62a8c0a28fdf0e2e4b424b7c96f160e44646048d7b154640ea4b7cd3512de2c1e95d967514c125be88c91da90174f3c96c89b28b3331ec63785b317090f8e26483e30b324ecc9a5863b099a1a3c18f937909ea13444059257246e48a4862853904322dfa405d4c71016342c4b7480b901645447b18c2d074e2ffa2ccd34b0c764bbc00c8015298e13341f193b305ce2c5c27a868f232a331430893b922a2347c5838599194a36429d9d34b099a3b7cb3a8248a6f352d45198fd4a6cf24d43904d29a8b21de4a90872a9a3f347c6948a5b1a4d4d2e27a83e30d1e4b944b7533997225a5c964493d972224f496451db9722029c9644ff18b72317a6bdd3e123b65dec7f84d5fa552086410b90949027204c83a4b079aee2c1c6bd8c9f1abd4cb659583a118252a6601f8a98a64b513c5f652bba5760caa97fc3ed18c94bb6207854d14661ffc4db52e9939e091a233c2d706390f8e1f1846703094b469078dc104320dcc85252b7a9e209d4aab446789a2119a535c49305d1119e5358f0b08ce29ac1f185cd25b2163cb3a92c902a20caca7895530e060be4059956b05d14a1e6058b730b723012535c46707c629ac0c250218e262fcc574915d18fd30b65c48c5718f22b9c63e828514b529ae1f19675259234d4053962f14d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c35889c513862edc4798913017e4d8c47084e5089e019c88c8b1312c62de4075882925e620240c791450742214cac351458d6257ec18f896116e144665db891711ee02fc01a87d7138a270cb928b8116fe1cbc075952f1051435688b8ac70dbe43545c350b9a23242e45c351198e9a1b7c5639117864a2de4a2790e787462dca415c32516f11b7e14787f50d6227144e197c71f3a244c48c891f26c6238497389470dbe18948718b710d9e2df46cb88f31cf253cc04580bf1cde20ac07550e38c4a0a3c2e9840d01fa25849ca9441024201943238671006a02f40478669125a4bcc40480c32a7a065c42e50d5970a42445c490b98fae07b2848c96321170c9c5bc45898b125f0283dc327170d40fe323857ea01719c417b4fdba1323f6a7d7c00126713e8eb618b309ef348dc6da91829e3f46146da92388b0330c46178be50b02303278bc21515313c4e2828ef99f0e13ca778c98d28b2100276cc0a1273926a615989a91db13bbe0bf817d056600c44e794a8948b07240bf817d052e0acc76c801f01a226cc5224ed986020bfc0858a229a2b278c282474b85c201aa327cd150dd21e9476c8ef31a2a1e743d087a51b260acc1ec87491ae21d2c51a8eef0f6213d43278eff08462c1a777c6810566552cb6d801f0e3a13ca3a5cd151b261e94a2287a10f3a1a0477982b30e9235c4760852b115e1d2c01387b12a953b66367937909f20caa295c9771d3a14aa68ac4f71fa9341e1b193e499ab17341244c998dd2569260fcbe1181a07bc56a4bdd80e604523a2c5510e892d2e87c8efb2289027604e91d12555057e137815e9687023c8424ab38af65c142bb461b8c364b024ddc5cd0f5d0d6e000832906b525363f889ba8d770004194894d0d762d2c1468cc094ff00040c246898d120bfa523ca472ae2438a523d137219a085493c49bb8fea31f23dfc7bf26e11e46bbd90388e931e843ce86a51d391aee147829516851a1e5c2945316f10a76000857a84f7422c61e4277931a5e8c53f41099db2307c79340afa6922fea04ec6450c9a474a049c64705a1020e30a86870f4d000609980af0106031416282e902120a74000808304e2091c13d80af114602740be817f0faa10443e684130fb6105420781af022e4c0ca6396751e3e1d6c30487a909fe12dc77780db0062017c0498f1d1a0d024e8a397a70125042604187cd0faa0274000823d04f609dc2078a592d3202bca73409d810609dc9f4409193720762041c0af02660244000879109fe020c96b939d06423c5a048c791000213fc04197ff0c1205fc0be860d1376435430384c7096a3e047b4829d0652045c0e48cab143e288c0fa81f925921ebc33083011e262fec6038663148e1aea041c0830f2213fc14e971106420244af5809d26a20ba477c847481231e44192832101065c4427f809d0ebe33546548091228e531c29091568123001c6549146810700043c8817f053a13fc0be84f90252287c45181c9195607d411580911446275c0fc856f15660c841928a1b0106531cb3a82e10c0e136ca1481088107276c0418c98812300043c8817f02fa072455984ff053a15cc5e381291956287c0fa81f91e36498c4e488a3000208ac51184f9053a06bc08b80911a2a1d2426d409180be228c7d189bd05c22f744ed80910cc25ea458d4ab3847a3de4643479183b600044f78faf00024f5477884f9098e298414e84ff27aa2acc2b7832506420a74bd683d90f2240b27d7c4ff053a5d8a7b1c63128c25e62000cf63000200327b1c1351ec53e5e9369073240a48a4932850f23893c5e14e8f691e2e5ffa7b1c001053a07740d081db27364bec6e98321064a1d7c17495eb092a2a8c7b14f6989fe016a7b3c64f08e93d8e654900a9e435cdc6a14b938b6e2e4a774c6311ec53a960329058996f0f6465b46d986f61b6274dc0bf2b35398e3388e7a800302bc0004e239cc64d6a6f7d4971b21378e1f38bfe9a9f38cc5e04c9badae51fc605484d909a16dc2da8b8a800304cc0004091939a02445334093812629ee91385332445213663d85bb1709204e937927f1026463233ec8a30cf916967938bff180a2dcc9fe8bf8886f22141e743c3802e4c42000c3c3064210dc000954b0c76005c9774001825210dc19083c305c213fc426829d0002015c7748820800313fc27c8129086e0c9419083c305c221342b793d50c96016c26d8ca1178e00042e785a51ed2149cb8b4001978e0a740ea8f01033a3d9c3a681af0652045c3fd8bd519360f646f1800119f200bc7528e010c5a0dbc01e878d14f64a644f6921c94f729ec4f68481175929ee953907a800300047d747918f2200ba426c29d2ec6015c0e484f9109a042452284111e3d29160e482b304f232ac53d8a1a909b0a74bb180571f2e104441043cda08a41640db9050879342cc0db90b8878710dc174963b06420c94094829d065213fc1e1956b003e035452f930b212215ca1e1c4ff06520ba427c831b2c760a746f783c9178e0f0c6a785cf039232ac1018a1a878758ec14e87fb109a2f5477583c32bd10f26b1d97630ae607246558a1b1b120f2452283cd26f64b14b024defac76192c26d92fb2ec62f1cbe28d4faf5a07549ea95e9222e5c5a68bc2c5018a5eb49ea890299df0b140628a2518571e843ce8d71062e30aa650d685067615ca64dce372a2e) (ReplayFast.packedGroup 6 0x3202141c58b0dd213d425c84cd0ebe04f431c863b0c121a3c14180b508ee050c14f8bd906a2261c9e6945907fe38c2141c6e905061d7c09e859b07c61f2e18f84028b1711e431c863b0ab7001c7689439253d0a0e374859b06561d7c302863b0c721f2c1f184232b4a1ab427a84cd08f204f4347855b014a02b42c58282905712e4266813d0c1a0804778428381d235844268b2b18a2318462f828314b5156e374859b06561d7c302863b0c721f2c1f184252b4a13d4304849505d257aca018b5f035a4cbc2ad93350a511f2e05a892f1dda0ba23b1c63919511ca69dc89868ab73c242ad932e8b370c9427f875f026a04f431c86ad080638cc790413d8c7218ec09e80010b3613e427f875f026a0ba481e8ca92b12001a343c7cd0faa1eaa2cdc325027910863eb934f09e5061e9ce8902827b04f431d8187063e1d7c2668f0b09a225cc17486390c0a10842cd8ca91a85108624a8eed09ea1d8a09ec4cd08421ba43068687052e02a405a80a1139e13441238243027a1ab40e3810714460fea343c4210ebe1a1a210c75f0dd218e431d860d0c12181c207829b09a2133425c8973063e0bf4415842109ea029405683e313fa273c51d8bdd0f95108614d840f0a0a3224a408a0503f21ca412496170a52261c210482b816a04f40838a968e5309bc0258223016e399c03c928c827b20ac09e459ba8d6333496d8788830f1ab4374863b0c7212e4195875f030e0ba418b82d5062a0b4c394860d0b363c4a394c2e905a60b543af860d0c0a33142cdc9eb2e71061e374832b09721334268875f0c720b940c382491dea04f41fd81f728b2090c133859b0e524694b9c459b8c1232242828529000e1ec48a89381292d061e30681870142166a0c3c04b0ebe5a5c0c395312e7120ae05089b88e5302cc1f19173152d1a1e8a180068b37071c4d9445f9c663512210ca7117fd0ede1248a4701d10ed6894915b0ebe587a199c1e9287907c6689834d004e2f72074c0e9170903b673f879a81d303b434380e920f503b60748b87064e2de44c8891311fe513c0768b8906662dcc1cb8b7481db03a45c3832716f20ed4a2740e981d22e240768b1300021b4c0f88b79241e0ed61d28b7283e30ed43c380e9171203b45898001158e0a4cb578919128e4b9c48993630fea0c7c5b881f1272a03f474995950ce2047c32f869d006a01ba1dacb8b01d22e243898b7281d303b45898001158e0a4cb57891f1176244c47f86d3076a2dd40748b79241e0e5c5b940e981da2c4c0008ac705265abc48988a511fe247c45d83b516ea102c9b187f50ba603a407383d908420fcc5b98b772a562e0c2cd87290e7a2e040cd831f16e21ae49ca80fd124a0edc40d442197162dcc38d8b7e876b1fd40768b1301d2068419983b501ce200c4228ebd08010ed60768b130002117c563433381da2c4ca0080e91d561dec3bc8b7f16ee2e0c57d85a912ce35345c040ed970a0a3c1da8b8b0fd610845c38333158e5abc076891f063e22ec22fcb791c665eba076cb85051e10845c38333158e5abc48c894725ce244c9b1891f01da0ed45c587eb138a270c5b886b908be3a4a076cb8508422e1c1da8b8b0fd6174caf689171226246448f8959128e22ec5da8b7901da2dd420587312d4a0c7c543959516e103b65c28421170e0ccc56395ed123e22ec5da8b7912324b9c4899363051e0de418f8b7103e21ae49ca896101fa3a4c0458e7501da047a36fcb730dbe2e141da8b8b0fd6578c48f88bb2abe20aa36fcb85076a2e2c3f595e312324b9c1478ac7011e07c418f86879c661a1a1d0c7eb07422442210cb8508420c9c64a442196e60e8c84541798de604fc0bc43b586662e141da8b791322247c45d87f9158e439c21043b5864e0ccc5638b850f0e0a3c5c387f52f8e244c48c936325ce251c1da831f16e207c435c959512c23a4c9ca86251cea19c4ae58878876b2e141998ac716fe5f1c48b884916e6064c1cc91d487430964aa04333864a2e141948b8716f2439cbe8428d81fa1ae44e941f196b62dc2074c6b106662decb608b8903e22e1c19486c30d8a2b1c5be8b7101d22c4c047828b266220d4419884911ee4d8c4bd8f0512c22dd45c082c52d0903a65c281f1170e1b145b886c316fa0ca456396c117120ccc5bd86b10fae1fc4a6e8d97122e244c4ac936311c22584a498327058a11fc5bc947301d107c6b608b8906662dec358975d1296246c0f88ac72f8e2e120f8d6c117120ccc5bd86630d620004589832516f20a341d481f086672e1436f8333076a2df40008ac701fe0a4c6e483a1023d1b7e5c487c90fae5bbc199c3331625117e871959486672e1486a8b85066642445c34333851e1ac4baf8b7b222e2b1cbe3891906664b9c1d094f2876b13743618b85076a0ccc5638001222e2c4a1dacb89076a2b1c00090b916250ed65c48b870dbe5bc4589433388be0a2c5be86cf16e203f43618b870d6227144e185d32bda3e7474989131232196c9b192e7272a2584a208121017a19c401a806501d6255c41492f31012030c16883330769117e5be86cf16e203f45c2845f1b92510222fcb1316fa1b3c5b880fd0d862e1c35887d705265d7c5bd936d17022edc74989171226246432d88f726c64b9c4b08121058a019401a809728e6207c5ba930508be52121d0c2931b924cc401a80ff0fe2)) (q (ReplayFast.packedGroup 6 0x11d204ec09d092a32a45758f970c3602bc58a411f823e528c0df4911a4460d5c901420b99e60ca448880c5058a082c17384cb00d5082e06282c501ba0ba410584cb0989082e10581d10019082eae284110826103c4e98b411e2a3ccc77b820b1d45274eae28271081e08e444247978f2e48ac3c9922e938b27c47f68c7a93873224aa8476da62a39d219bc76d066e542a4bdc2db0e8d030602280c092e7000400d947492b34e1c05f95c28f6f1edc3af45dd8002006c2ee89c08e0707dc38183ce912f0cac43dc30f05d11ede0fb84110002006c3db89590f6e13dc000829703ee3dcc1f8887b0655051629181450c2e5b6a43dc7b709ba15c44b9856f03ee10441d782970002006c182831f02261ec423b97cb195617f4558946b1dfe3e1ca3a819d0c0a184402d8d0f0c9e4ee41ef83d9160e1a8c7348c41220e5dccb228f7b10fa21ec46e889712f63c649069141251e0d54427497ba53614dc8a547b78ae207dc208829700021edc0e8817d02fe32ac085850512f625fe035897da6060ba24bdc505100207dc208807f1e791ede2b880010a0a20040fb8411052e25ec26384cf0f6e2ac403594090646345a3dbca6104ea07dc68783d9052e15c400085051002094c04383230ade15c4000979f067640b47fe9453183e2b6461a87b7186125ee2b880010a0a07dc14b801b048603c4a3a8a2314c20c8c5ee497383ee104414b8001003612d425d84b7048607440be817f1956042c4f180d3022a141403d806a92cf037408e495982fa05fc1da494f979a0c9c5d949118fb607b4ad2418184da09c46c4414f829e0602486cea5237123ce1b0904e91a719c49ba84be919f36f45c8413d9812301409e8c0090a729b49d8483597fe1c4460545f78de217da415c65d25bd202ea118871105e21a498c803f0cde02fc252946501d615f451047f184ce09d40ec42f9804e005c17c8a4c8fbb4cdc1b7936711891c3e29f870e8ee71e24a35476386de0cba0c3c03f06da061c2fd94648e9718d401c96428e3f18e4acf46f780960744b9e465d839e1972359c73f240119b6000817d290d1976000865c8c932b4c55c839915a9183609a962a8b1702f4978882d264256ec07583e52c95162674e8f668abb100c6a7455b9eee36a47d540f3967203cc1d283a3167d1476a25939487532cac1d48ca522d90ea660483a91975138e3d78c8725aa2d72258c9c9052e15da24ec7c72bc1126e6608cad185a32fc7278cbc893334441244477a03a1ec221cc2d506550b36166832a886b1ec49a286cf1ade51aa210c90d088d0ed64f18caa86a30b9c3a542cd862a0ba2141c03f2bbe3d7210dc97f2399061e31a836d0e3d0526adf94d52c9504f658f828f0fe21d344f489e50a861cbc0ca813d180e0524af690db0a9e50cc45595871226191431385370de211fc03380370282238447f8101103e20f44a7809526665dbc2dc81871eee1dcc46988cf002623bc0f2851d093a51a20c3c5070ba6279435b88f31a12125c5fb948f1806126c24c880a8203050401b8645260a23ac35988671eee147424c810109c5052609e8c070e9a450c58f831f17be1ae420681950e5e150c14787f10ba657b486d854f122624649b1892525ce251c52b86f70d721034147959501fa3a4c9ca812128820c34336936f0c4a02f40458149086904f61938c05163e0ca4569858917f10176374859b09721ab4266813d0c761a3c02e821b0b361ba414185050972017419587b10d5a133409e863b0c12181434782e52bae5a143af818684370cac3af860905d20b4c0c3c4031c66351423b405d8dd20a0c2cd863b063e061c02e84230ebe4b940ffcc09163e301c5fd8bdf051a2b4a02ec187063e1ba42cd828309721414266813d09a207fc10d805d027a061202ec63b05d20b6437482830b3612e43568505099a04f426886390c1a01741668b5f28d61d8c6b084391bca20ac94a42cd8c7218ec02e86ad0c1a00c44f182cd28b652d425842cd8c7218ec3048529199a1d8c21c8d6084371d7c31c863b0c1a1824a4082e519125a1439480070436012c9dc8b2b18c60e9c7688b4b1df603a4166821521ad086e4f18421138d07fe2cd84b90d5a13343af813d0c7618243478477063e166c0c382830dd204f426884cd0a0a12e40ff95a50c721a3c10d807909de02dc02583510aba10941db4351800e261c996421b991256942828609043613cc1378275000e0d44394932c86a3159c2b187c70f9e168c324421b8d621d7c0038fa3000e1d7c55b8f9d2c6907fead2875f0c7218ec302868f05d2240caf5826f0ec613cc358855b1aaa45546a84187863e1ba42cd95a50c76181414f81ff05d224bc0c341ff853e1ba42cd95a5050612e435684cd0ebe04f431c863b0c121a3c17280a9014207fc10d835108ee4ae4214421b853e0a0c374821b27c640c40d081070262076210dc6e90506166c25c8505099a04f431c863b0c1a0ed47e780fb0436261c697897d18b603a46098c5f1e5231721dac1af0c12188c0138107069613cc3eb95250fba1ca40c480071da229c41da921b2b5507fe14f85050ebe183430486052bae13bc9c681a326163f3c0ec814f040207fc2c584011a8a476c8fd458b8a52261c631447786a2476c60442838d5a0a0a1a8c3d9080251640748351161a2c449cc8b0a86a30a146398c7925ea) (q (ReplayFast.packedGroup 6 0x6e41058f5f28725e646da847908f621a40068f3f263204d403c962b1cb614d429d8f471eaa154425b96711ffe3d0a105c17514722c220baca4529ce2b54522820b16160004a7380b50372569400081af098a010436981af018a3774006847b03a210547468fbd06d605d47f3855105d910562088415113a4e8c33582fd1581131602086d3018a37745628e472c921d8a176c4f72ce1082e40e836d018a191c0dc84c5103a0bb402382bf041621a470592f306f6288a588c6292a052c36b0c962a947306e406280651f6e0d44ad28117147256940008f5b1617104c207959696132b546e24af985da082c7084ad5826a3262563cb4100022bca522c1b905ce0d44ad281170002104c2078ac7148a565c7ad4a45948a031251cc62914712b1e209840f2b2e3712522c6291489060e6448182958b11ec0068ead00f258aa343c411081e1a1c78e8f6c9583590472849a78d42269a54eca9d227a428c10c915e94af12042fac0450a7e295a222c44511824c1c46289350e4617d49d54abb8a2e232441388bf25e6120432380651ef639d458a958d1f220252557c4811bb92a7654e8217042643a254ed0d1042a4a0254bc0df0112004a545ca8b042e08548674a8b97b649fa532c19525c11c9639285fb1cf5295e6b584408e4b18b439294111efd291e3ca862d0ce2592c49b931303be1bcc6df4273885e09ca522c06514731204a5f430d8d720c32511cdab00160b423d6c621136228943d64a2182660042502cdfd265e0d2a4fec2e703b5008e00f802288d3185c23448539146214a0a6c433029911963188464830309bc0c0465d841619724f8c62f270d274e3148e98866716c41994477822611da095c20b02551a26344947684ff082c13f44b3891212ca4e6c43d1fb507f60fe8af8937b0a2456048f58d025032409c4311b1d03be19480ee8fc3014407c861f845a082c51c42418482091a0fdc41103f50216207939e8047008c04244698c3e11a22cdc5c71a51115e10584568b1b082c96f43d191460f422aec58d11ea55da1c2c91326c6247c206885d061a0634a7242ff91460a5c97442a18fde1fa46ab429daf0214bc29e90f681df04d4190829d0b361a0417f801729f23bcc077801f296a0acc7ea84f905d21f847928c2a81df0c8414e855d0d020bfc013801f002e52d4077919906964b2c38140ef90260a8415988130d5a0e14136826501de133412388130d5a0e1426684c9035a0a7400083210d020bfca5a919914ca005c6ca877b130e53e45c8926316890e1634082b306420bfca5a9199003e009c1c2936890270a742aec59b1fa90a76190829c88e71f4c7ce8b58860713341fc854c853b1a0417f801f053a5e8c3258fd50c72133427f84f908e652d4a2c801718d60c0c09a8325022e100c719855d1f5e332c4094385a596188416d834a853b04d42668385053a52d43bd92630d020bfc00f8ef3002e1f8214ec4ff053924466af92a9218e084c89547e18ef61e845578703a9f20ba21c2c0010d663f14a5a868105fe0354359801729f20ba4b6d8703026e0e12381c001277e4d6c3d08cef09f615e2181c32105321a04aa68703099a0c0a381d54d05321a04159954b1de65b6c00b801f099a287c4fe46798cf61b422b1c5650ac6194c239461b809e124405b460381d221347f88c648bbb0a5c4fe43eb87b209241f5418b83163c622d7c47d0fc115fe33880c28967139ca0b4465817e5e64545866f050616cc7b1418b8cf2237a04cc24b0316523c04c423b9b4646ca115c26f04ce090a0d4c24901d101f6a35934500fa40720d3d24509e505361569630821f06a41c640af90023cf204ec09d24a214cc91c409d8a7214bc91a4011a98e181c0089719045a082c04e940d04f102760089719298e181c6cf822d0442033410580510cda29142ee40119dbe523411d82390f5e02bc08780e72a4e523411c80af021e039cb6b8011291a08e405782e70036043c116820b013a07244bc822b00be399c3e294c70c1219b48cf8e8b00a2088465589e3035e0c9c76f823b0f5e188c9818c0b097614142d184790ada5a044e6875706d22442008d48d045a082c1108239015e0b9c00d810f013a07244bc822b0022017c0288e670f8a531c304866d1956278c07381af064e3b7c11d87af0c464c0c01784bb0a0a168c2b696812a4e27344ec8757246247649199239246a1914155857f2479043e04e948d047202bc18f822d1e36399c3e3820b00a228ec75096190aee15ec08a8465153902be173809d291a0884981820b00a20b84035832b015e19b430140afa6063b7ca638609291a027417382e100d60cac0579345047608e43d7822d0442081c303820b00a22d440d380210022043c52689bd0fa25b0405387031e062d0478e84b30f2e05320d3c09d00a22d449818edf291a0b9c170806b015e08ec11c87af045a006c10580dd006204c47509531132603ec78e81a716822d645e38f030c365084a3e89d3197632fc2d785e293a71c6c67883991655186e67d947d15760e8c56241a78f5e1e5c53d8d7d161251f4696414da456489c91191f7193a4892057c22d0442082c02880c919563a8204ec2e71dbe523411d82390f5e08b411094c70c0a4c0c00d820b00a203c43af800713825a5c6cf8b512c323a840a689870752399c170831f0f8e027451481a7174e) (ReplayFast.packedGroup 6 0x1334bef97f91f29328e10a97f6993b14fc64a4c998baa174c16585392f1d3256bef93551fc911163198444991718cc0208447117e4c64bef8fc8990f11ec22093832bb5310629c853f1d0530ae3e085d904a2097c3dc85d316024dfc6b24bdb80822f66317844288bb17642eb806708fa11725e6c6450bb2175c03892cd1b52118a5e4c08f0faa528c0de48ab8d7203f434886930ba63a444f09425006a244c9b188a5272a0c344ab95bf00ca342441480c306f921462e488aa8d97416ca1c90368c871b5c36592b10de621444338643150d2ed65e48ba6976707dc1f8824497632e9c9ea4bab8f6e3c72086c001003605fc0e3870c81230a5c000801b04ea01cc0868090974f000400d80a901421c325aac7390eb9070e047828b122e246442492e7038609643ea4b4780923d924d7d66f2ea122ae71185748cb319645aa8397168d19661d1839d1945153e1f089ae82030a3c0ca872f0fde5abc2a794a71226019c47081950e5e0a3c2a78e0f0fde22ac4b494a70de2197c01b81012c11038e31880e2801b536432c800c973f0c5c1954179842a05e25ccd1bf216244048de8a0723852e36233832a91633aec1b088b095df3eac8b343b983ce0ee2233c6cd08cd009665d8aef19be2d1c0128ca297170b945c54319863203a25c5d473016d2e260b484128f5b43f4022919a801b00343d6434f801a0d3a5c3c00d1d412e160068f4897070034658482b801a20aa518c00d146112c600684b08b1300342c441f1801a07c221ac00d08691d2600687488a5700342954b81801a35fa5bfc00d1ecd2df60068eee96f700348104b79801a2ec25bbc00d1ba52dd60068d8c8e3b003438e4b73801a2e7a120c00d04812bf60068afc96e300346674b69801a321a5b3c00d19d52d760068c8a969700345d54b45801a4f4259fc00d1a2508160068204967300348b44b15801a3d12589c00d1c6d2c360069296961700349634b09801a35c257cc00d1d392b560068fce8f3f00343cf4acf801a3bfa562c00d19552ac60068ab0958300347024abd801a3baa556c00d17312a260068b6880ff003403f4125801a0492371c00d0dc528ae0068a2a945300345144a27801a289a512c00d1449287e0068a1e9437003450d4a17801a285a4e4c00d139126de00689b692f300344bc4977801a25da481c00d12052086006882094bf003498547e3801a1f8a3ecc00d0fb11446006851089ab003426a4279801a09e2135c00d04d506ce00681b2948b003471d4a39966a198c5994a23ab622b3a4a2cc0917f6301c5fe8945180120fe62683a7164d20760069297004e515a3eac28b29551db63ea80e70ed920462e687db978e5f123eac6b3043e1f3620187bf8f6e0fea3b6c73f067600040f691128ec70034b0c81151d410ed6006817d02fe08941da4727aebe198c3df4725801a28c47e7470d801a0a5c556468780320cfc1c84665971a321220ac297059d0dd61ba87950e490cf61d7833c8827105487881032262104c89e84cb096a131c84b913508ca44e220ac41502061c9c89844158206016c8984103882a40ac172841520560b9c08190f1008e104c89e862f26d5040e89d90f122060aa4209913d0c5e10b43238103221a19c470b8db510d221b443393210a6b1c3434e4103882a40ac23d913308f244dc29a86650da6040c89c8505001a01e423c8535082644f445184e709de44d423286868ccb003423d9133226e1054815807908f214d4209913d1146199427384ef226a19bc44e8687a12e01240669743233a2ac2332c00d082a40ac2ef80790a6a104c89e88a3282e59c430787450cca44d4337889d212e503406697431dae54fa332c4b71511105689d8415107e44ea081c535082644f42678505212e137425b9799226a040c43445358cca44c409a902b0d0e1d8c209913d022e14d2343c1352056199489886870ec7120489d4687a1e219943434727891a44da332c133212e04d48158035022e104c89e84b5098e44d489c8249017e3ec407488292632566c2d685b118bd14d6170910300ca5cc2209c41320560b9c878853508f21994343d43922611996209877d205514d6209902b2f22104c81582e7099a44e489890f117222efc77d4413a27613248988413082b43c4170911f2c8a440a209c4c9227620fc89843c5874630ba1c5cd1b17f50c6e27c8ec2830300341878423078a109426c818112061c9c1de935b064e362452f838b010a0c6c27a8578882302840ea440f85165f24a9d43ffa4ca50e48c542719da2460a134c6470ed9091e05080a914d905d60ba9603165505d66808b66801b05d4263800c818b1994437893506d61d5429e87930e41003629a800d02ea031416287d508221f341348271081e0ba402797bb0f4e105420983ff07f6091a1ffc00d02ea14d406282c505d2113430487db0f9a1d6c208840f07fe06140e88e3088271054208800d02ea14d406282c505d211343e687d5009e5eec3d3860904d209c4209840f04860ffc78e8abd0d0e398429e8bfe8bef21bc49a85f68a6b003402d8174898b38747584415899605d2176c1bb042a0012105c431017e2042006c175091a00320dcc1d1161905d651c81751bd60b9c76580c503723a1cb008f2b1eb60dec1a98eb2837306e40ba8a391bd60b9cb208eca82eb29140ba8af9148a05d474f8a391b8a)))) (q (q (ReplayFast.packedGroup 6 0x3cc2004c0090ba6317a004c301088217640048187037a5fec7ca805b096a3b1412f8fcc837b061c18081bd0462097212fcf1911be21cc31697ec84bb131c7c742318c5a176429f8e7d02a612dc7e48f191c0e237c3ca88731ed6385c7988ebe837b131c7c780412fc63f720c3c3010c5a176413e81bd030e08c425b8e071f0508c60de8187060218b42ec80412fc614fc12e84b70462154a12ec5d9096e116a12bc5d50bae174c6c285c71b0109462ec85d72d1d08c629f8441037a061c13e82510462095c12f849f09da13c412e425f8bae174c12f856f0ff6361212fc5d304be171c6bd8cec84bf17542e98ce70e2e361a12ec1530002006c1da818900ae17542e98ac50b2a352c80f8ce684a3095c2ba82510aaa2da40c242578bb217542e98d670b8e358a128c57b04a2097412f85d3025213c424f87fb1aa62db45e48b0e84631bdc0e8804b04620894288959c830f06f413e8009060218b47ca80412fc63f8412b8de705ce40047628f570eaa061a12bc46300825fac2218fcd117e1644982845d1f6506f613e80090602110406e8217037a3e5402097e304ae3f82231c4812001095e7ca84db0b223ecc2ea85d308c612a412b8d4a88c716447d985d90ba634f412bc47b200106f61808795001211042ec85d504ae094412e87b90ba6118c2508d3d16ca358c2e48bc502d6087442a935f109222cc0de808f16020c9420f8d2089431104180800908c617542e984f90942172463744a18f2a174c250856102d6156c624808f15c5158636f8bbc8ab7095c128825d04be174c0de884710964d7c973821d177a1f5456644a18ba62cc2231c4630e22174c2b78c7888c7175c2e98c6684fb0024180844100b609f438d84c70bb23b14a11886926323c6425a8fcc84fb0c0431680090bb2131c25a8e071f990026180862d0bb21e4c29c852f0a7a09f40048f89096a116e7038fc284fb14e43c9862d0bb23e3c25a8e071f91002618087930b4e18b422080dd0bb2002413e845b096a154a22dc5d9096a5ffc30495a31c0e3e9a13ec2171efa164426d40098f2618b42ea85d3094239940a980091d52116c2e08909260a09f4bf7445b80ae081c0c4427d8bb23ddc7cd40098f2600fc3e085d904a2097c2eb8f3b06da508ca32886910da17cc2fd93052642308c22d84630d36002403389d104f9128625a85d90942154e7038e708943016c2ec84a11c0e3ad2250c5d9007e381c7e98bcd1dca12842ad8dd8894304d403b43018882085c2ec85d50bae154c7d08ffb0602131c802852f0a7a3fa474797ff096a18247eb900d2b4602fc2508fbf11ae191446684632b5a017c3068df28603085c7fd85531f4211042b08fbf096a3f5c18084c720090c0605f82170bb2175418084a11d1e236c02c88ef2602146430497f28ac3085c8068ffb0aa63e8426390050ac212d47eb4561842e17642ea85d70ba602fc18084a11d1e236c46b88ef121e233428c85bf2b5a3fa410386f71be50c0605f85d90baa5f6c1804553842e3fec3198441042e154c7df85611fd215442c88fd7192a327429c8e8f27824014b3e86110aea16540e78ace8b2315442738d0a8ac3085c3198533192a14647eb88ef096e231416590048aa7085c80680410c66110410b85d50ba611ec64397eb286214e47eb8fe9200a16446a54441842e175c2208561091a121c2498f7d20963e6c2a98dce8ac3085c7fd8ff5088218b42eb8f8f0906123c7d68de10ac23d3a220c593088211e431997eb0082085c3138fd71f7e321c29c84b72009189e31997eb00822f6445f88c5260a243caed8fa7096e5fa47d945938882010423c82170b26124c7dc900d1bda2f649c1845c8b2711e431997eb0b2617642e984f51ab9110623c86332fd6121c2208593aff612dc7e444418c665fac0208217088223147fd8fc9121e5f9425b8fee842f085c26485930c6611e434785d90ba612e427e84cd09fe13d461597eb1f9a14e46ae45939f1e085c2eb848709263e6c7be8dcf0c4e154e2b08f3a893f25dc57e93cd0aa6164c13542178992127c64c8c8b09a2387c10b8e65099a3e54bef88db11ae23bc4668ca31f1214bc28c4ca382a6328c7be8ca52bb63e6a652cf9b08fe3c3c6e7449f9932322c319849f192a5fac2998539099a31047f08153194a3ecc651d5a30aa2328c37e92010ae5329623e8f0f1bcd127e64c8c8b042e13446fc849f0a72329224fc49f194b133471c45bd826a36b224fc5d90baa175c2e98ca5117e2314982931911d6243c250849f0a3216f400485f31c5e1e1c2318ca31c49329652796751bfd326664584c909a213347c786332ff6325471a45038096140a645c4b909a238a42648f83042e39c464584cd1f99322e2ea85d3059614e445f88c5260a23ac48785190b7e3f0c1038c991f4e11746ec86f71915326664c8539059622fc47585191f861e1c7e48ca3ab46154430893431a69085e26484b909a217542e98217194a3e0c29f8ca2994b134425c84c91956189c10b8c9d195a32ac3138217193a3292180c5d50ba65f7210bc5d90baa174c70f8e290a7e133499b8e39117e23140ef9319121e129c250849f0b7e382405c866b042e0c0470c83af077a341c7064cab9c7e32c42ea85d319563e0c651c4cd266e3f3465188c4996314fc656c53d099a3e52655cca50c663252652c5d50ba6) (q (ReplayFast.packedGroup 6 0x132447a868f21360b8c5588c8928b214140fe87b100f2122cbf88a3507d60d2c01288b116ae1f4c69292f51a5900960128cc885c7426c26682170972516443d831f099223d407782631b262dec0fb92c91e9a38cc1718b1b12be514c5094217861e29ac43d86ad0dd20c4c47a84b90d0203bc1598d690f6201e438e926b161203bc34082b3065e085c123851e814b1dec189826b061e133418f879f0d021324159805d09723b0457c859b168a206c17486810566272caa4877b016a02b4052818507a22d0451a88b1196d206e189805d09721ba42cd877b05661a0457c8b451d82133418f879f2a92132447a80ef10f61eac4c38c9310361f8c3278d689037310c0c28a7100491e7e1de877b0b7713343d540e38cde10c496680e32cd221a203ac0410c5e21c4436882f118e4c8445a895d0b76592a039c1d100e601d45b8478386da0dbc87d46bf98ee514c61d46878746301a316c79f0fb5118607b80f10d0d02be2658461015e01aa230c6e90996133c27b84bb09fa0d4431f83230dca2004194875b0ebe1cfc35f8231144617645ee878303ee008423088d51d7101ee03d8d9c815f1bac27e832900360b943af80af1d02005400f89b50c5a52521e2cbfb078a2c9a343c68700611f8603984f28f875204210953300e61f823e0c2972ec516ce02185b28f732bcca398ac28b672544438884110d223ac1bb9561301216cc999474b9c66556c78e470fa9020124ba195931292144236fc4eb17b91b264e78a288c870b544d9462d8392073c4bc801b0cba1f8403d89b88c4f20fc5fd461f95a630145ef82930c1b4df45db45f38c66408a2ecc0cd2a7d12a69af84a88baf378c61945d5a68a0c6a2e9c7d70dca2e7ca3945c1a306495c92d90c508ca491a17dc31105f516fe3bd85cd21e916f600089dc8b2722bc1354591860a1cb43644563802e3b8a2b0d3cf2a462ed2004c0090c850e1600483848ab7002455d455580122a1a2a9c00929c114be004931c8a3700247b7451980122622278c0091a1112a6004885e894f0024430426180120982250c0091035127e004885c88c700243e1445d801224a222dc0091249110614b8a3113510e46098839084870a5c1218ef504de2ec21eec3dd0939108603a9532876b05fc38643618e2e09ea197c3e30af50c068c2836123f90b8e2018e33177e100c719851a84fb465c70a853922b102be19180ae84bf158c238425d989e2ba40478b3684a3122403c9742846303240658b84842f124c558857a837315bc0c24077955a05fc4f1403b826a06e2004c009007601dc10b84c71c71085e0048077046237e410b8e43007614f4bfa84b51c5108c603b8009046238bc10b8e430076131c4768e38846300ec004821700ee390c2ea85d304a237fc1188dad098e12d471c8e290f265f8471a88db0dee243c10385c084a301dc01d800900b6123471a4231801201dc01d8e3f00b2085c72185d50ba612d42638e291c725f843c988df11b621cc48795f90b82383410392f680ef132c01dc009042e08c41da80770076094470f8fa11f2a14f473280111d520974434874b1e75097698c84bb2fc23e0a128c03b00ee0ed41188009042e14e42998c412ff6401471c8fe100223b141288869260a4c6422e97e11f6616447e642518e963d5a01dc077076a08c417186330076097c13e801108420944223825d119221cc3a5425184620b8c03b803b04be085c128900484bb085c12e8f6084fb08c417180770076097c1da82170baa174c197844106024c644758519097609f499b8fd7200a232446284a710e6243c78885bf040e5c644a88ed288830b8c03b803b0c6622fc2234421842e3b1412e8ed2865f085c741825d1d1d0b8e10b8fa104623e54bfa8f83001212ec70f40778462002410b80771c3e3e847ca82e32fea12ec7c142e380ee373c1188f950012387c1da853d0a5e3e3c732832f1f1101de1da823105c601dc29c853318825fec6f38fe1065f58ac37b825780ea01cc30f407785c60ed4118821700ee401412b8e8300223b14023825084af085c1189005008a094612b844080ef0b8c10b8077008a09746f98217008a09741da900d0092011412e801b042e321c7fd8fbf092601e405b81af0396074c4bc8f6100620dbc09c832e80ef0b8c1da821704a210840238077002239f474797e51cba23b4484890b0eaa39dc98c93072b4e5f8473585911ce1108610b825d190e3a3c6f98ffb1e5e3efa128c217201a1084023825c80ef085c7698ebf1c9236dcbf2962b00ee242403c8e95260a094475744219d12004476642e38462002410b8e431c7236b429c88ed2fca097c4848045008e4c146ff82e31c060944aec43b5876a04cc00485bc876b08c400483b50012108422d8539026638e222dc03b04be095c12e844189763f3212ec63304b9108600482170266390a1dac1331c3d0c0623e845d27061c3a13ec633088e231448782572fca3f847e68fb30b223fba12fc6330012085c7218e3904bb1084bf242579c825f82118c009042e133c25b8e431c3e38a4316866f2fc2237c46b931910e6233445f8937266e37e41188a4f088e37fc01d82e71b5908c600482171c8614cc7178e3502a608c46ff8f311c321e5412b85511c4a0b841288e028463002410b8e43271e386411e8e130dee1d2c6d641bd92a20ddc54f418782a6) (ReplayFast.packedGroup 6 0x41435e819909be24b449b8e6f0e121a7226fc6ed00ce10bc982931910121804ad6959b0272493c2a18a3e833302fc01a862505521914033847f085e09cc49195151242543440a881f1052236443b87e7192253dcae9959b01260a2c0f187670a3101b605f863d09be138401a82a90c8a019c21786250cce3decb5e806d0dae21f443c92f310ee0664412882f11ba4c844968921192253dcae9959b0d3a39bc39985150516078c3b394bb0ab914c626384b509961702295c8f3206d14a604e836d14cd08be111822f036514365ef8c0515a63a4c603447b9dea4f0a22fcaab0491097e277825e82b7056cb7043c184d60f044db444d92060ba21b8c04306e2579a21fccb30bd510561c383de86ff2e4422f8c0885f702d49ce41bf938a280462f41bd81fa0484a1b94d081cb043420a406f80de12fa04ac48f012a0394265805b2149039626384cb01ca002404a90c7218614c42d940e58012025417281bd12a221bc49a84cb218e14f43c98585216e2bec293968501c906f63be84cb21950256172877d010e002426380950c6a12d40de925f249a085414141bd80120ddc01e895110e220bc0de8a9b2ba614f492441bd80122544436932110d24c641bb8635007a037410a820f1fbe3d4c8e192490c8e19bc53e8a771e324e1c7b186ef26621b5c2aa8832812b131c247877d012a016c8c44095891e016c25a8095091e037409a8009230e4614539917f0a7a1e4c05f844d0c1206f464485290afa566cb7185c2837b123c06e877d04862f445dc93dd24022f2c5e794790cc6253a0a3c6310505025604a848f05ca131c25a805b001206f4928853d028d06f6004803d01ba05043788537037a0ddc9958b99042a3f7c3238a77249106f68c2918722c645fc154903e828f037454a81bd23010256004877d24aa131c25a925f249a281c1bb82e72311002604a8009098e4482004c009225e133404a400980124254267809480131a3c004847b2051002689680410c5e10b472c84810a2e50e445f88c921de4bcc41385f905c2046c08c91010552191c55780651cea3dec5d2809703261cc4182800905d6192c9ca9125111a224405f889b04c220240a3837e801344b4240943921de0b848808517117e010455782a90c5e17e408d88c3264223244189313085a02542d38e59221619c405e82f7116a0024b2540958a5640a4286912f012a425417d9121008210fc896859b17b2232441388bf25e618bc89582e10bf2440408d8aaf00ca39d47bd809703260af49ca923f037d14ae173843e8a1b44b421f84b9224a1434814868f012a425417d9121225639642cd852b096702fc28b88c910621dbc45f931925e618a4020864700ca2abc43f8e751dba2e943ab87ef0232064c39886b90aa652ec33a84a485f70bec02d843f8966025484a90ef225613248978465096a4492092c9110351025626884cb224202548778047225644bc3c985f31192230c4399321239a442c0928db0812b132c890912d0b3644bc3178e21087e22fc46482e725e6209c04a90288b3712042cd4095a676025231ed30f1eed17e6170887f2201166e17390288a570b84880450d8efa1432290c56d1785147e000801b0c0a183c4bd450d899a0b9c259d0ef224238846da447b8a3e448423d84792872143223dc2e5225a147c8908041225e0b9c87792fd10da4c844349319287211ec89191291b6a04d4259912513e246c478c44b38bbe01e425b84e7096644ac23887450a5a449a28fd12f096a131c892912b08ca143617390ee823f0ef4458409581ba0b84896910100ca3dec73a8095012e0a2c07e8193023d122e14d8bb285f7123489441259722049445841a5840e1432092c3bd1ce6033459d861705f60d34b0b8b3f003206940928718884f1bcc1b1937687a30124b1443cb832a5aea15ac3d10d5a1a941e5926b07a21aac34783cb1e160ac415a872d11f62ebc3e9930d16b10f462e687db07973c2c8a1432fa6060d4217cc2e1281d043e16c810e85c70ba431e806a842f098c90f4181809617b409685f92b2603243f140a58a4e5a141254025804a552c06a801f01de1ba4195868105fa23d40528d350d5e017410b82b305c60be479e818085f30ba45358b8485c74dec2148bc7053e0cba159c7c5084a0f4a10bd54b01aa009c077832b0d020bf447a83bd0796085c401842700520cbc52f8572842f03bc214829f065e0d2c0bad6c110890296aa580d501de1ba4195868105fa1ffc3cf87b4804b0c3c174802500ba12e437486810d5e0c3c2668313063e132447a80ef05661d640ba877b05f2029410b8747014202a456a8031039a35a432783d1068a09f48ed94971261085e05286e90d02009402e86af063e0c4c26684b909a21324340805d05661d640778d690f6201e438e9533161209f45c88cd50752446a052c30f06261ba447a831f099a009402e84b90d021abc159875902ea03bc05a83e30f4202920bac68100ba1abc2cd84d1099203bc159872b004e085c05a808707c61e843ce87490a563b044c38a1702ea14844cf42178e561a0428f805d01de0acca408a270fc61d1c6b4864f172209f479390dc804b0c3c47a80ef0d0229ac43d80250e56147c5c240258dd2085c25c97a3061e29ac43d80ef004a575c3d88504804b0c3c26686e9042e12e4bd18d3514d621ec07784d1063e))) (q (ReplayFast.packedGroup 6 0x6a4047950529ba4d940e18d97130a246406e9143074630c407492e7181a1f5439f825901fa37445f281610d9e53c416992b723d25a845d741a98fd60a3c0d483990746303456c827f2d5e244c9b1832117ca0acc27c8c3085673d449fc82c5210d06a60d4942d051e5abc48988e12fa2260c07487eb0f0e11e41598c370b561aa44b496c9186a303427c93c51c450ace0fc85c913ea23940b083fb2b0e516ca2c8259294a30c20d4c1a904ff30ec1948ad883535b540d441c3838653720d4cadf065231820c1cc6318be2ffc6098975165504c664d952681cb05842d3821503510346232918e818b228c9eb80cd044208b4098803108760c4413c4093891e039402797bb00b6024c26384cb01a1024e26380e50826016c5c88183178e013cbdd8bd5018a49fc9158093231903163c9853d19c1024e07284130086016c02793010c46060c3a68b91057e0314049886924ea0b948e380a50016481a0c1c05b009e5eec0728b911812016c5c88835098e1eba072c04f00b6039453f818303a235143af818902a23f8a072c8a301ca08b411080f501e214444dc87c281cb04d402789c30142131c17f40d1a502104c1249191153a14f45cb40938bee2542005c1df25e60dec70d800b0125024614f8091042e3dcc0684091900a0004282829f08521f2413f82b303ba012c21583d301a20244072442b853e0acc0ee804b100a000428288a309d612b40508ad48567201414f8429038e0acc215427f900a0004282829f08521f2445184bb04fe51d4068427f853e035400081dd02560f4c13f948700610f4e03c87e084ff03c44dc40d5802e2d1a026c04d00ae076a068c29f0852034405480a10f921f1440280e711320004451847315aa0f4c06a8c6d099e09fc52f8acf2a4218442cc8b1319a6549a06ac8050002141406880a101520a7c451847315aa12b421487c907a603544df854903b1035618f829f146203540d18acf0c1e111417e4473900a000406880a101520b9c18f808701ce1fc408381312592107630f8c0887a700041a78ad481a3034414f8429100a0ace45182b2869f0d3c28242b3853e07740cf831f03b624bc9ab939d0f9200041e9946b1e0211d4174860f0022015c6b989c105660bf4a2f43d3a736076c0008ca900b214144e0834f895a13ca068c00701a20a7c21487c5100a000418f83d303b64e6c9ce81dd125e067c1a78d7305c2481493d81b723890d3e75b841d07aa0d3c8c58007240a0d4c5fd441d85d211ccaf443d3863e001c068829f08521f14402889905ce02a417280a1231649ec8e283d308260dac6a2841c87a7021c00088a3038e115c2418a1b14da4bdc1e94483a19a462c8f0975b189e03a46248c4b17ce16e438a447393fe280c56d8c49189601b45f340d1853e10a43e2889911462e5418f844508e607640ee80a90142091c3f183d307aa03440984473853e10a43e487c5100a0004136827507aa192c2854445888a0a7c21487c50f8e51aca39847304da06741e98ff7159d11ce18f829f08521f1445181d903ba091caeb87e307aa183cb6d4445853e10a43e287c711464e940d193510ace0b94123938d296d10ae07388991a850c4e3aa8444840b0c9418f82050563194433c42058d5a35a418f83131e160ac43ff842b07e61e943ce842309b2336c10286a50c4212e43c0442b8ffe226415883e30d4a32e2189c2db0cf20ac418986ad13610c4e15887ff1e4a09aa055c1a128e1028e05180ab14d90666512940d14621cac18989990365065e5ac832108e61adc35c8be8831715ec00340e3a9d20614004407586da29e2036c8372f8d001e003906305ca001c83191c1032e460c0c5925b0c6249640368199246e038c70b86d30dd621b44359321260e27c449392472e7e12dc27380790976495c56090c51b6a4b7403a85971f7647720ccc197031614c2071c06d032e460c0039063026a062c92d9237008e385c43488712632231c07190c517b25cfc28284dd09ce0662071c197230648dc70b8871118e011c8e092590c8e062c92d8631055212ec92380e312b901b60cb800720c6123c03641999e32491a0c5c4cd000e418c3be818b032f001c1739062831748dc92b85391ef101b623c93c6800f001c92c405589ce1412003c00700da47041709183033250e42989236800f01b48e082e1230600e4215819924b6001c23f8481032e490491b9247207a015426e818b218910ae215924700da47041708479096a4f1a215c19924b619bc21880870c4a01b48e082e123060a9c01c842b2482125432284cb218a3eac05f886909be219a215c47909064f1a0ccc19900da4d720ccc4c9246e12049e3406d810e0b14174819900da496c21584e1033201b492d8edf218a3d2c25984cd24ad13860cc806d24b61204215c4c9246d066692381990972496a0ccd24703324d1a036c66f00d9066601a9247032e066421588bf17b2232a215d2470c8e4bcc7bd8305119610b43a884e0833317ec2158199246d138632591dc885712d492341978902232a036c4310c4a191c03282a91e9610ac4918863124220b446c9321118e21dc34c851701261b5491b84cb218a00d405f806d1e32574c40b8fb12b3603fc272828503d2065c24f88e88857066491b82c5010e25f20ccc64709022e94384842a80db1894154847f1e9600d405f806d0c7a) (q (ReplayFast.packedGroup 6 0x137a122c44118d2318421d80e918ee000457280e718fa1cbc5db8917122623dc47f82450b9231c424d85cd18fd126e28485b5120109160738c7d18ee008c630844118d2122c1228c2903f225ac638443b893631fc0008ae5050a318463b85b70bca24549af843b053e301cb819673185110ee103843b0d7d126e24d8c60888331dc630853701d216dc2718c3b0bc2110463e83a5180d11062208b330eda30641cb8c0689c715a427185ab240231f22d5c4e308822ccc60385b700022b941498995122a4d7cb81825b185115a639e8c7d0a931c5c603453789c6173427185371e16110459984e30b7a30eca779201183231f41cf944e8a6f138c2c783d907ee1afa271cc6109bf31fc24dc71b180d110663b849b18fa258c61d84411e1631fc3888c608937126c19284b398761a1ca278c768937126c6258ae5011e31dc22084b3289e0e8461d8f0b18fd12ce24d8c77189611040d782b518fe070c603449b945a1fec4018c7f08af30ec35f83e9180d11066038441073230640748c7718c2294461d83a7043e31f2220c1af01c510ee61d83e7180d091e0ea8087048e048407d81b2884f108c19543cb91620db42a443b58b56290a1aec63b16290cce18f8bea85c7109c2e1964507910916011829704890b664b0948b0615090e19987bb079508a6000826304da115c9ea422580361b220e4c023052e15841148f7282ff008c202417d8046090a041c7ff0105056e25983928047008c785813100460c9c0be817f052e000400d80e70ebe15c411240238046056c0e441f183e22f02112cd15143d07c64078365005d0726000802305c607243db876d07f6276c197832a8393008c3db8001044a07240f885710ade0b64171d20108760f7216cc17d02fe000400d8ce119da331c65a8c8d19a233943fc829527f2393c66b8ce913c607e456241c98046056e3af817d02fe07440e485710ade17d40ad82e300f908960be817f03e207440e482d9044a17d452682e385d2351c2204225844a30143f5820700020b8ca298cbb15da30b45208c85198616d4455930c85c70b64112802303e215bc2b881d1180a1e1c3db817d02fe0a5c000801b100226dca0082e30c0a183c65c42e385c6181c980853707f62f042ed42e39002006c65c82e31206514c0fc849a85b35b0401142258f0e2eac01141f18ebe008a0d5c9031db20b7a086c6250ead042e1ae8a4680ef139c26d4023826205f40bf82970002006c011808703a202d40508421137204344d98a3101a603ec4f194df28de01dc0038af3292e528426f81ef052604849738919176e17942d48d3080ef028417280b500022e2c9f1874303e1008e000801b0046068408582d900ee0ed2085c17f0e060f74a394077800205f40bf810b00464b5c2f1817d02fe000400d8ca10ae60b644e78b7d00ee537c4eb402382fa05fc000801b09c615342b9802305d20cbc0d580770a0906ae2b9801b139e06ac28240238ae607242fa95eb0ad209bc11282230b1e5dac01187ae8ad357ac0e482970002006c562807f120626e4302860f0c22034c2b4946f2799138e000854d0392138c17485e30beb000400d86428bc713f419544e38a9a072414b817d02fe000419782e10e060cac0858a1f09c51536551800682b7000400d898f1365043e33085e31635008e14b8001003605fc1368ba703ea27044e781f903ee088c7c0817d2326056c292810f0e021bf42b780230aa20b1416a86e30d1e254c2a685f5195e25c4017898b15e6137c8ae84ac8beb2f046a145c3a166424c4f690ae884f406c80a90110eaa109a2e0c49f123d0f9e1f380e887930f2486c45bf86da485a005c3570015039606e80e4882b0fb441d43d18dfe1052093c1270dbd04be09783d08b6718c425f4411833e1042139c2a904e516ae1b491108b370da482a44698e8211a22cbc3f50b7d09460978250857f0ca415f45938556234a0a2c1450a49152e101854a8b0b0db468f45678a7e1f722aec6ad0e9115565b98a44823f047c5c8455391aa0e1c1e0454986ae0dbc876453d871206ca29bd5d728d601aa051c0a32739103e04791a904b2103a298c57b053e5d8a28cc31f05bd040e1b583650205095e02485d91bea095c062451581fa1392285c83728491396be3891326c64c6c18644e1ac4e4a445a683a516dd12ce9f187431d1512b625684b289bf137c6418af51811137e6478c850736325a259ccf719860e6c69b44ad994e2a8224dc49b19750a1e14382911591123e2cf859d04da4cd2241d72d16cd11ce9f6841f19da2e6c4d78ce6888b1fec2c94421838e1082058c0b1187110ee00d86e713b910ae000818505322e1a1b3c9cd06ce131c2158445202627341b384b52b3e18245e3856f2d6e10ecbe281bf08e6010c01f909e88e742ac01e90fa888b404c4e68367085604d425a96c10922111423989cd06ce404c21584910ae911ce8f286eb0a09111627c83d30c3510ee4e6836720261c7c215d09d008642a21b3d099214e00f487943018c8a2c4203ac07506010bfe39f89c6857f1b1436196ca85671bcc2fa4255803e00544a4812d2b2614420e1c7eb035209540e18325056509560d4832504aa0ace38d8ade84ab06a43f5808f29ba4d944c289131232037407488a525ce1f5412a825901fa37440b0835506ce28bcabe831f17c506a63f58787035e) (ReplayFast.packedGroup 6 0x4dc192902d092e0584194817509f204dc103812902660924192842b00024214a2380b103861fa412c818d187231540e0833314b2000a1efc16d001104de09b812902660c941ec8f1d282a17f40b083a9831a0c9400080b086b738cc0fb8f1c84930c9480741ad987e0e8c59b419783522c62077c0ef09fe1a3c000832907520c940998129026e138427c84cd1a6a1d7c5e38575035a0f7c7ba832106b618eca638249076a065c35d435b826e04d419083a9064a13845e380ef02520ca469a84f909fe00043af8575035a0f7c52e8f1d1eea1a3c21582e923b61e245e0835a89c304d4bab86a50d5a49ac1d4c325064213fc000857b000e1a3c19484e1075244fc079867f261a0a3c14a8b6314c62d8233fc4ff000215ec003842b056a13340c2827c88af3e7452d87bd054a115a22fc001285d0bde47f96e4820f41a482d82f7202d000e91190bd022e000c28b40db820e036a215c45f00b204a4215445f9ed2117a33cd03d05d106b69e281ad0cfe06ca22fc3250d0e19e426384cb099213fc000845f17211a1e33c8687064a132c26384c909fe000422fc45f0fb615ea343c3250996131c12484c90f5e423233cc0070ebe0c940009142832f00041928b170652065a33ad2611f56462222fc45f080519b63fb8d33187902c61948175210a00ae01580b08beb008c2bd459380460ad2036c32500d9095e096825685bb17d4b4b420f80b217d2037c0bd0ce21a640378593126e082410793130a8a402c7a0813b066e0c1c16e4669ad82479457e4667932603a21bac53f06e9193e13d90e50e4e193c61c46558caa2c22327d7591cfe09ea321c6db180918f6000801b02261c949a245c18ff618f2255c4ab09e50f861ab91748773008c3369024870b008c44243338d6e4d34a3642f797a6411a135c729130e054c13e41e580424b14a2841a59c4615ca04fc26912c101b604f8b2b034a06140368b9729d200241cc821f174101b604f81a51656176c56f806d18be0614a748175066600243fa8b2b0e9a103435c80fd0f1622444a58961272a087c36e873514ca19c4312864704d64dbc5e481e503ce0bdc3349307110509ae67e839919b101b60d2809f030a2b7c59585db02ea01b45e58cdd02d200241cc8cff1e5a5a1418f8d41058a2fac0478ec680db0694074831f17d609ac0d2809f030a2b7c595817517fe05a420983e1141a28440368c2484d72b7c04f8b2b034a176c13583f317fe31940e18f2d188509ae0c280e907b205d439e88030b823564030935b0ad64f1419697c71226229461281e707721d943de826b0d9e2fac07e83848b832ffc6098b2b02d20e6400441a595be027c0d28c5f02ea3c6c1f883f70fea11e4595828b0e9a0c7c7968beb081a1ae407e930d1d265f1c3128c65184a316c48989190ed24d8c22d92e712c21cdc1348120834b317c0ba85d91af2027c595828b063e2fac62180fd011e4fca04fc175053e006c0d287b700463c2c6bc8adf18ca309462f876905260c7c5f586b901fa10442e0854f013e021c054947513c2169c2ee45c18eda304c205856f1cbe316c489873708b5069607481a502ea1db418f8beb081a319430d8fd118be1fd41448c1315be316c61280fd033653740f385c08c7b3c1c3ae93a7088a4f720d2cc5f02ea039c18f8beb034a0a242dc86b901ce0f645068a1115be03f48bb94251d2227843488913122a037c0708bff26c64d7c0b2c16505b106963c381a48c3f06142f0461b8ade3e62300c023278517e651e8a348bef2f7c6058ad317f203f48d445638ac61d8a1e7c3cf021117d601192f68813154420445e380f22dfa2f0c3ed1711176e4de8ab71f09176600d8bc710225b0422242cf80460a5c20889ef01520b3a2e5c7fb2bdd170e374881084bf4b14410818902a6097a002c8430a7e00122d5c12d0bb115a62b48bad20ad15a623e84812429153e01181da8a93008c50c42bf857e28aa16ec2611151007e00a801f05ba271a039c0732fe1129e09092e7094d14de00d81cb03a602a40508a1b14da356c55844e3982224cc62b42bf868e0afc5ba44df97f23024a3c8c0483af008c0eb44b3991254cc5c195648953200c8f2449bac6a001a05bc0b707a61412238c3172bd511be53d8dc088af4fb4a158d2314b634e2220c3d5242219f221dc3a9000d102623784710c225f9a123c04d29f109165a080068487008c0c441958ebe30220bacc610a9211046348245166631dc0ca8c7d048e200c21d80e902ea31fc2048c2907e6115c2d385c718c231c40f487b327be245c48988f711fe090a22bc77b0f5510266038c7d087603a40f38409048e11046348245166631dc147819507c20c9418f8ae517de318407e85b709524e5a20ac28f284e4d842a7417598fa10ec0748247048a2ccc63b87eb2a6e16e44898915114a4d7c4a0817503ce153c1f287691f4a29d4a5c86e1169e1bcc391893b097d05d66038c29048a2ccca9b891526be200c20a898318e20e643c28175183110ee1238c07048a2ccc63b845718fe10ec1cc821f1831115e7858246887711046348245166606543a98c60848f09142598b32848b31840008ae5088231a44fc843b01d2008c14b8c770526091461d86bf13220f6448b891911ee4b9c22b8c7f0ac2172c6388e4f011a30a460c81a1048d115e22b824598c210ec074824507ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1498c880904e62064acd85130dda150c9e0927680ab01cc83b809303b24a0c17091c900ca000c00890cf006a3dc424b81ed0232046c25a926906a210b4317927b03d62f6c3ab88bf036a4c1402a92710b5e241c35e8dfb0afe34ea02ac48700a907ae0398093096a000c0f541ed843a01cc83b809303b24a0c17091c900ca000c21e973103d70d4423c805517810766b3a8093a31e07ac0ec868f0dd2024c2d3824324120d4c3218174812749fc264809324d107ae26781eb099649a20f5c43d03da463a049ca6f1b6901ce11082e704fe433c0499269231e18dc0018f5d10e2231c93d80730dee49fc0f5927684ff024c934800304fe11e40954221812649a40018023053a0044116822104a21444b168a8304fd0a76173809324d2463c31b90cf0082081c0ec80251eba478cb288870853348b41738413012649a429f82879346463a039c49300e509fea1c918e832b35140ca424382a209fc02b8243280d09fe0a895b9219e0764269926904fe463c01f8635245a0db416088692632134c934853324ee2ad457d92730afa575401291e284ff36d48c7421d896a49a20ecd0cf231e4a0c0b081d9096a49a425b81ed9b6a29bc93f41d9af3221b49908871105e21a498c8631007e49cc23280bf0cde3ec4ae98f19270e1a74acd828503d21adc10e885725f1031602880c4801f000c86780110826011429f80531ee24cdc45f88c9118a4c6442189351dbe12ec94192730cde076400784a32b36133c93f87930d2a0b242c187210d6e1bbc3f7852e83c32bec904400f801e02e49c280f883b30dbc91641c395c6528461c8bed0c2631e20e0c1d903da113c19381a50652021c27b81c106320ca419181e1038630e43f98c7883c30ca436981e1286a09fca3c8ae683c320cc97388e1116e24e40f041c189ee505c329903d03da0c9c19480870f720704a5041a5850e02d40d281ed041f0c9c1078aa30493069414380b503b30b949c641a5841e0a1c0508329003602a44e780b5064e0a5c01184f71ee6092455181a10646076411285dd0b920692124c6e90491083e14380a10652006c05489cf09ee0a64191820e85330a1c0508329003602a44e7829700463dcc1ec84f7012a02d419382992ce2068c0ec85511cd2364214cc2870142008c194801b015217742e685a7012a002405a8327010e0b9c19197850bee0ddc6e3428789fa03ca0e0c3230526070460f8bb7073e246498f8be484b3124c003424990221efa107c2970652006ca3a8a2881e7083c1948323064e021c12480f3000d0926107857a81e707f489f80f3158618340e0420f841e09220f6cff303d909261948323064e021c98b961b0636001c55282490b01083e107857484931f4c1ce8c1e841f20048f241bd837a3e7c20d41c398722b8c43a8c5482571f0c0118421025654fa0e0cc3d15ce31e40f78bf0835314fc319847d1a322c0a0d3ca3b0ec5067e011847a832f41fc95684812515063e15a800682ff3e2ca98415f9682062a0a7c789280504de2bb8006826b5e847ba40ab8046158a027c001039e1d7a000c001080a013c02c800102fe2082027c0010ae202d49cd4001815650040008505096a013c3af97ff03a2016c302813504de044c226413580b607442b796c11df1013e3af8001096a1414055804f029e15bc09a805b1f0d04d62638001096a1414055804f09e61f442b7801b031e053c0d393d50b462722027c56f098e000400d8a61009e567c0af8609026902ae107875f026e00042b88505029e12d42b780ab03a906461bb800881570004282819f2d8213cc45e86110155063e00085710a0a053c9ea856f0c0a112c56796c1069e394a0a7c4b50ade567cb60860509e60f4c45e41378002131c3f885710a0a044c13784b50ade149c2cf84cb0456016c1b384c904ea06bc3a681d5010e567c04a86230fb616643c1814f075a04dc20b907d159607bc332414fa3561e3487d41378b324fb46ba8c5f0fee0a741b6828708e6338c2848ce6826b2f1c76a4133831e064440b41298ae6001a08bc0031e3246c49c34101a7c62ebc1ca40efa5c60db473440b1802a053a001c0030002045c15a810101620c94077945307b2172c1f390d2822f02c4a27810189fe000c192800102021fec740800300020c940808f99000e1f4c39f8ff8820344fc0c540f58af2001a058c32518720c940008b25064a2fe4192832902ea1fd40588c0d0732064c35495868163000c3598379065205d414783250002045c8a18c3d0e4e30bc27d8321051e30c4af6891311c24d8c48b88490e4e27dc4fd8be503c23d4450e88d123aa0402001c003064a000409980b1163e2cdc1f4845e816300040018133025202c414c8325085604d4b4e84ff09f203d41e293c528a60f6478e93af10a232a2099c325000204ca058c003064a0004058813397f230e45928c3f09fe06a41e240b18002000c0588129980a0e8c59840b1864a38cca2940038162169c27f8325000638cc1248001065205d4074910f02524ffc3fb8859166104a661c8197187d02c627f8325000638cc1248001016203a48878c39187e16e40cb40b1885603bc09984db092e0c940008003162e38cc20c88b911ce13e4a298c5529a20c845f6400384920c94000800313ea06fcaf983df2109000e094813301de10ac0b0800309b60ea45b4400389fe) (q (ReplayFast.packedGroup 6 0xf3600d86a0878b000ca4343ad80361d1a1d5c00315950ea6001942c8747000c4da439d80363b021cac01b15a90e2e00d8f2486ef000cb8c4367803627aa1a9c01b15110d460018c6c869f000c203401d80360072091c01b0245080600d8200866b000cb96433380361b1a195c01b09a90ca6001869e822b000c08a432580060caa151c00305450c860018af08063006c018431380062b7a177c00315d10bb60018ad28597000c57142c980062ae2160c00315b10a760018ae68533000c56b42878036188213fc00315a109260018adc8487000c56d423180062bfa110c003160908760018ae08037000c00d416b82d6131207cc3f1259e094a072c60f08ea12aa008c153009615245a8400b801641ac00884c920f10046005906b002229248394011801641ac25a906f00224064072907508ca40e2072c00b098e41aa068c05705b9002e82c80050016104c3aa853f18c6034478d8b0681a3000c56f80112032039483a800501d2037c26684b7076241e4837866f117e230c98c9321094a3f642be85468017034481c805705ba034481c82e120b241441ab821d20e200143aa843d208a0f34005837b01f211e4b9b88a10756154472a421d800a1d540089019008218a421e853305de1b641898543208a11e481d4129890e040e001850481f3001432380112032010421e8bc10eaa2c42068c01120320014094887110e6231c07c9075099a12dc83c80d120dd03e600882cb2031011e29d960e80230874008882b008d0046265906b002240e40818230808f0874265906b000a004481c862b008e088422188c910e603e42c6421da0e6132c10e422189965cdc8358231002240e4110882b020508862659737043b41ac11880112072040c10e82210be908c60088221000a132c118906b2b5e1e42118c01109a241e481c84cf0976132c83a906f20d619bc02386948207040c82c421d802211e4265906b207236cc4648873008e4bf400240118462001482c80030022104c26784cb20ea41ac3aa821c8443001482c84cb20d6088481c836d008e0cd443888c7099e17cc83a422180060044209822104633b7c83c4221a0b2132c835874d099e41d410ec7930acd083e0018896841717ec29a844682e705cc0ba41f18656122cad841ed885a4f4c5ed41298c563eac7ae901881f341640ed80232072385c835805901f2385c8358a0b057241e401f84d7203103e61a992f720a102be839843d2e6e06bc312875700ca4714170843d2e6e0ffa006c4cf09fa13dc37284cb065e07b4006903d05d20704128400d8dd243d43bc87fd0eea5364197832702e602bc3c38329003607c4172804901e6083c00680f928e608c455196b3025107c637486d303e2203c4408cf883db1ba419784cb02e61ff43c3832900361b4c9ee863f155207b4105880f19f2407c440420b8dd21ff49ee83290036132c197863f155207b427b867883db0ca438782e503821b020f5c5692426482c23f905283c3336c17441d9834209243004173865e0c8c0b981d9082e454c0f083d9200d07860ec81ed03d603740b981d906522b6c62681e117cd07ae0b981d9082e454c37486d303d607b485e9179245e4e8c8eb41ed97f6105c37497a707160f6c2cb8c2083d7192c0f581d9082e0e2c0b991530dd21b4c85e9179245e2a3491241eb8c9605cc0ec841722a61ba410381ed1f8e2dac0f541ed840e192c0b981d9082e454c374859703d75e9c85e9179245e051c91241e18fe6400a0b9c173064e17fa0b9c17303b30c9c6174173864e170c0b981e1177a2ee45dd85a903b24fb20f0c32702e607646248d3f27d907662e1838a82e71ba440086148297200c51b414187ea1eba096c6e912a5046e72b857a822f109474040738cb22cac67883991975015672b875e808b008c2b04013825a08c4a9f400fa8b21a247e3951e800b48b493d807324d2001402a8413008a003c867801324fe14ec4ae88c91086045c176829920ed045e02a809386de104a009c00f219e001402a841300e649a402284b724e602fc009895d117e2324461931910864c84acd857d0126045c0b982070b9e1e1c7ec4117800a003c86784b724e601cc934805508260114009895d117e4c6478c84dd000606bc0dd9077092603ccaac4093828204fc0f0927680270154209807324d2003c86784b724e602fc002804501a220c4ae9816701260154209807324d2011421682e105ce472483b82a900ca004a068c62f1192237c49f8bdb08f2045a049c00f219e0014039926900aa104c8c7836b1c7a49fc25b880b24e5003e267927f012601cc93480dd001d024e02a841300e649a429d811a800b49ec94186e900aa104c03992690006133425c84d124fe49cc8678a8b0a76024c28284dd01a241dc0dd814b06de00120a5c0bf1192237c2f78fe4823701cc9348055050e104a068c055082601cc93484cd24fe14ec17382868127133402a841324fe01cc934804508f2124c24391cb20ee49c446481bb1b9501ce03984c9250501ce26584c724fe49ec24690cf096a49cc02d80d080ab024c02a8a4924f501560ec928300aa49cc039907701260b848e480650552000c00890cf006a0d4493d811b090e141426e84ef0416136c1219209029649dc2a8967d0aea1654562411ba4d218bc33780bf086241dc03282a9006a49c45e08bdb117e) (ReplayFast.packedGroup 6 0x1ba400d8f0706a5006e00d815900420d2c1a386e91a6a13345198244804f1ba469a401b833205640108347028602d43af801b00464e6c2888159049600841a586e91a6a13341a38a33064a1824308868f0cfa0c741ec86b125ee11244c3949702ea05ec619402182fe008416b815102b202dc02581db004e006412586e9062e0c7c0aa86170c120d4c22381fb968203d20aac159069200840bf831516720c7c18b80272ad605440aa80b70096076c12582a3025a51ac2b287c70f9e07ec5858078804305640bf80210dd2097a05bc0210dd202dc12fc32505be584c0c797a2816f0b940a881430042009c00c82d7062e0c7c18a8b390546097c1a480b708d2135c662425f82a2050c010824b068a085c5028244842f1324662417f82fe066602582e882ff1d7c0a8814302b2091437483db08462ce418f84f50955056e1b7836d21f10566374815902b605fc18f8199042e09ac12f8019004e0cfc17f89c70f8e0f6c21184f5089909ae374817f070e3a9c02e8b15084a0f6a12fc05d0332056c10b834d0442116409842218dd23f54bd1826d071219f42128b14842f1ab4352828705b645bc1328155251106660ac815b063e1ba469a834306821ffc27a8b0c831f1334519417f816a24ba0adc1590dd210e4192817f016a050c9ce94730342180428f805d02b61d0c107896f0cf905fe37484392d0a0c943af83db041e063c69a853302fe066431c84492e0229320ccc199047a494c21d420f87f2100c1a0877b0d5a1a941c587a1141e0a1a0ebc6e908710666135843a82b3134403c41458dd210e417440798ebe01e209ec04b0dd2083a03cc02500961ba403c813d25ae0514192909b228603d20a2c0790dd23c2c69a8145233e3a2a0a2c6e91e1634d414d84cd093104f603c804b0dd204f4785831f2f4634d43d182e8827b01e402586e905d2117c05b94df1a6a51c40eb815e816f1ba4a948349145634d43d08cd480f3012c37480791a6a1dd437f84cd05d202dc09e845f1612057c9ce81db07aa54a209ec31f1466584a05bc04b0dd201e4174870508720c7c997892f199a03d431384c9195101e603c80b7012205142668159027a4bb20a2c04b016e0c7c03c80910dd25e8c17487a3027a0d34b358599099a066209ec01916be24f409e40b780f2012c3748325016e0ba41bf8439014d02de35684cd02b216442c792b680f3012c374961705d201e416683f90872100c22f84f90ef61e841ff87e480f3108c212831f17020b6c1c38a2500ba0a1a025c14500961d7c098404b8dd2040c05b804b0f3a1e8435286ad0a261b3c03c841a816f02dc35686a50dd20b941d6804b084e13341929673015202842de814505ce085c21095290efa0884091825f130e2ffc62185bf1b75088605b86e90152085c2de9310842f133402586ad0dd20c949bc80b70152028421381450fe2085c1ca84d10972036a05bc145099a012c269879d0f421a9435686e9016e0edc1ff839d01ea126c55386b904410ede358822180961ba405b832509663c2c0a284cd09a61a3c3be827d02ea2fac59580a31f3a08846bb828d1a8105f63748102816f0b94173831f02f9012e02584cd028a13441ef8f0b01220edc4f3842a8097051402584cd09a20eda025c04b028a1ba425c805d2e02051417386e9016e0244172817c83332f5c29a8c08828b051417282e70332045c0be419983322f1cb6086e907be12a440185e30852099c23943df85ca0b9c0be4199828a15ea0bec6e9020600942ea414583a6072c29b82e50dd25e8c0a2831f0a5e575ca0b85570ade4d144038198828b1ba419285371a6a02a40e880a105ca1c7c173814517220f2cb0b80a501de32841a490df07e205f41ef85990f063c7a0bec4c12c7905160a284cd09a205f20a2c6e90a6e5e8c04381452bae15bc20e41458dd214dc3478103099a36e405481d101421c7ca2d84431562150c7108a351dc2051404d961e8a871ba4192854300da30222a1c0870e9a107229bc2e505ce021c37486ad0d4a040c01285d5268a1ffc08d81d103a60eb4b398b4b08320f2c20e4535a4ae1d5495f453395220c7cb5043138626317c64f8c5082231ba4289811108e514be37481030a271b3c089812c8a2359d4012400f8c96003a286c6e906491426039944f197514163aa8008893f103407e849e89ff1ba4369923d23b245ec9d190be89f70a7c05a935088d711ac3d841f1980a3a445ef4003800607c2096c0030259031600180c48387000c0e144f980062e32055c0030155069e00181a689e7000c29b40a38006176a00dc01b0145138600d93b489ab000c57b44d380361702262c0030bb112ce00184b2884f000c21340b7800602da112c0030449111600d84448907000c24140d58036035220ec003083912ae00196ca894b000c286446180361182095c003025511f6001870e80f7000c03d425d8006097223dc0030ba511ce00189528843000c210431980060c6222fc003173d113e00d870c889b000c40e444b80365252223c01b134d110e00d8a6c8873000c889442b800654ca166c0030599106e00d85888833006c9354407800610e20ffc00303fd1016001864887ff006c2ae43f580362aa213bc01b04ed07f600181fc87d3000c6d74029800600a21f3c01b26790f8e00d8d1c87bf006c2d043db80060f8a1e9c00316cd))) (q (ReplayFast.packedGroup 6 0x5d44f282ed13d230142858bde812310941e040698b322f5a033c01709de13b4012831d0dd234d4019801b2b4600a426484cd00ce30245ff89d9013a198c18f95570959019eb3a831f0dd2100c4038439175100ce00b80250052012c26484cd003600cc27684ef00ba0c74170857b00ce5d8c5c8829f080500963748c6b0049019e5ff8c1b0ae5017600b804b003614c418d40338052012c26484cd005e065c700836f250d00a602584cd09a2006c0cf857a804f149c97140178052005c01386e9020600cc02e815100361ba41928a6b0872019c7e580a680cf0c5c2a9405d80521094013803302a21ba40818017003629ac18f82b10aa500ce37484c909721334013868f1b1601a2014c02700661ba469a80170036040c012802909262f1c1748771043e075a019c01b0dd2040c35686a5083200a200bc033002e009a010d1432f5a2a8a00bc6e902060b84a7c80170c76006c374848700ce0c94aa5805d01221104131826d277610a4a6d80208123006c3749633043e00a2033c01b090e1334a7c8019002e59d476f86e9063e019cb19834d0e561d0ca788d35256e3bd41814067863e59d4981863b00ce024433d85910d9a5b04b74834120d902461708091063e53e400c96751dbe18ec18e88d504de08ac107844081231f1c3e492b7063a008413787a12761019e31d801b0dd21a040588c6a806753e4019863b1b4e59d49818edf00361ba403382e1064a0c1425c8103099a11e42438091015902c620c83bd005102b685f90c12192405c85886290b5d024600480911fbe48ec925925d2ba6541c8e54091812202b428b91bb247248cc7bd821510fa20bcae940ada0ca472c82d4091917e2324979883101223decb30905c812346f454991c280cf009cb3a8edf099a049402ed4f9063e0cd4266863b0dd2109c212844d16f20efc51982210365009e0be801b0dd21a3c23c80270992124c24384d1099a12e4170802500ce15c42b596c1178e1114bd18d351daa5adc040866100ba024421c81fd14ba2d6422b87d281231ba4036821f146a586428c40818dd24b24294806d1ee9019e01382e1099a134400d8493099211e4374802907b2019c21c808101222a8c9e585391bdd024680794a11682525ca29819f1725020603a8aa327d5019e01386e9040a04c202ec09d218e492492191fd20ca48e49288041133602fc033814d117d009e00d8493004e006c37482e90c7659d425c805d18d634d4bd084cd010215c42b58baf2d6e148c51a806d18be3dd41da850881031ba402e84cd004e0ba431d97012f4231ac00d94f92cea00a47ba831f0846109419a835d0aaa28d43748d352f46006c08085210305017601382e92cea18ec76f94f9006612e402e83b50f4a006435283e708320204067801b0dd21a3c2b693d504ee1494034ca3500d102063d286e90d1e3884034c31302e901763c3801b090e009c26686a507ce106402e819f1e16434a02ec4791812017440986e902ea01a4040800922124524819914d0a1e4472040c08123fe0acc91d40818102473c950921306f608545c7408193da415c0d4921480d33024282865f0eaa3884034923902f247e2034c0690566413a034c3b11192210c0348081055a04fc3c78e2d0182470c54b887e81030ec4462890f23fa46dc2ad85c5051e563202ec05d01020b8c80b90b7217e1bcc52b4081a1b242ec4f690c880bb14148504027803612444be401b80361ba43af805d0122009c964824707b5009e013805d0ebe006c040801b0122017417380270dd202d41e580ad084e13d40d340a38162001a048c4c900ba11e43af8c0901220b9c138977b05ca006c575409180ba009c3af801b0103132427a84cd092a053c1748081048e59d413e818280bb009c3748325012202dc05180270ebe1ba40258427084a0ba402e81fe8123028c013875f0dd203d404881fe81eb009c28640b78ebe028c01386e9048e07fa051c0a300360b8405b838f071a1f5c13a855f025902de05182470ebe033c0c540a3804e1d7c00d86e925920f2c025832505d2109c212805d016e028cbd186510ca902de9ad80f5016316fc1f040a385be02c4481405d8dd24e744978abd264606aa013c02700961d7c02e82e9063e0b4c2a64079a73a0e1202ec63b004e1d7c00d9303048e017418f82e1268a1a041f3815e80bb009c3af831f00ba32a4ac4800680bb4f1412240278ebe0c7c26484cd00ba091cb3a802680bb01e437484c9092a134427a831f00ba1d7c00d887b05d20514a01847101464b241ed819505f60b3c1e740a38dd20ffc09a407985ce009425c875f0036134418f80b5015a0b941f182448037006ca7c8019002a59d498182e105ce1ba403c80212f4634d4b428cc508ea494c6548c4280f301e400d94f9003259d4123930305c21ba434787ff1e16063c26689b70bf22cac358817501463e7462f407980361d7cb3a824726061334013c27d087500863748d350d4d006e00d815900420d2c30486170c220d1c3748079004e117c203835305ca02dc10b40798dd2063c69a402782b200841a5875f009602dc0fd81db004e04f40288078827b0564010834b0dd2006c37f834708be101c09e8b0910a502de00d815900420d2c37f86090c220d1c12586e9055e1594af5847104da3cd4187867d0f42201a00dc15900420d2c30486170c22) (q (ReplayFast.packedGroup 6 0x4a491e411d807647e4020806b22f636949198121217e04bc8ec811d259a010c00482bb06b20604911411d818e00ec85f806b002a48f48bd8da510d221b498c811d2642133c0749239027f375cacd411d807648ec020806b002a48f40d281750daa1b5c04a866f086245ec6d282a71e6e4c4c43393a10df21bd4198845b10660474176412fa3f2005491e917b1b4a095c2d584cf0012081c91c813f06be0dc49949223035e09540978006824300ec0358015247a48cc337843123f245ec6d2923b054e3cdc01f80bf025221a4438886d263220bc9908f191d3603ac7d893870d3a03fc3b3828502421b5c36a8f391066116c32286f510cd04a6bcc917a821712dc91c40958c8e0252083d223247a48e43cc917b246610c49938339277a24fc1d786ed10e62afc6e640bb807601ac00a923d0f3245ec01f8da524763d74b32887110de21b441788ad264203ac54280bb0dae51541b983ee812b0b948dd406b85ce010201dc041012a00ec00340418082416c03584c920d101ae020905b00d6055481b406b8082416c03584cb202d01ae020905b098e419423284b520bd014610a803d2b7d012e16e804a8083010400a90688083014421e804080a310f4083806b144240dc0288db480830b84020406b887a010417090370012416c0858db480a301ac29d852d0012001c8308051016e2d42020d04320ce191c154905b0c5e10b4174804114424cec25d905f0cde04a44ae88bf10ce1bb437986f1209e41840ae84cf0ba25a141a54129801214ec035c4cf20c90106174904320ce191c154905b0c5e10b4020810b00120344786904f0a72054c37990651e62002c3ca88150cde12dc82f4041a0b6419c821901700820bac32382a90c5e370c7bf88bf11824c149799319260e01ac82e802f1032241c4e995a72cc21cbc35b86d7299637ec44780bf0cde566c231876b03d901ae82d90171efe01ac45f9319202e001c09484dd09ce3c6482f410b8a7e416a083d03702b20ba2020d017208e416c15e906502f20024020810b206e05640af404182f2411c82d9017057a02f4020862f0d1e3dfc9a981071c9a22fc46181e72626162c7a080fd041905e682d9641206e0b840afd043202e411c05e86710556416c020868f20ce0ba4323815f1e82402c18383af02f20dd429f8e630016041c3c38207080105e6823905b202e0af483280bd008218bc347800902163dfc08388c303ce162c1068e4c82173c340688187209e042c005415f8c5e10b4443931325e2231c49b820b1245056680b905b28725e64434931908f200bc345903d1ffe417a0aaca49000d030e163814481131ae407e840d05265abcada930d1d2601a4489891f0112022c9b1939512c219c405e8133005b030c0a6802c8267146c2508e75026621f20a6c0fd0299053e0328144829b079c0f182d8828b19c405e8035012e093440f88232626219c2c58337201505060e783d28237046c3af80150fb6131c3fd875b0e721acc23c8145026a05042b784c5025a0f640a6816f029e0e5c00481e503a24d64017414f828204b41ec8145029a4ff460b414da8a6317a08dc75f08f2046a0a2cc39186605042628319026a005409683d90ff616dc0b785e5122a4d7c7228615186d050626280e8827b040c25a87b0826b131400a812d07b2301482480e9051204b41ec87fb064e0fcc0ba8bf70fb61fd40f385a710b618546018bff29d2393c30d8c00825b1fec2e58bc70b75049e41b942680db0c9c036412584ce120a088c0b50381043e369866c81eb25cc2d540ed804627ba072c56d09f5034e3478ee8819f034c09340c1802a0f7205bc0230cb902c600a89ba815b0054305409d802a0502048c01507ee1ffc99f4081919e0f2a030cb090c59017615f8b4a809740d42954029811e0e8200dc0230895005e14482850595005602e801501021ffc0c791e500ba005404087ff1e1612e4014804b0d4a1ab41e68017003615ec2988899053e068cb3a92c50f3a2c24342843509da0ccc0308eb6810312e402e80150d4a1ab41e6801706361b3c84d846b06562a8c02e8015002e0c6c08984b90f6211b400d86ad08d61a941e686cf065615642a88ab306ce0c6426695c10dd21324014809d1a56135467a817501da1c9c693405d80ba0052034d5b32881019e033800906ae445487f958d204d019e1b1836f27e2413cac691b680bb019c02e801a80cf1ab4352841880bb00a42b94033a22a06dc8824015802a00a627a8016804b09e405380912c2e14f200ac04b002a0ba426684c90dd2009400d80172f460054014851328d612a421c8485061e5884089801b09522f1c3748d3509a212e42ce80330372029c11780810e96043a019ca3507d62c1a014c04b2d821ba4192821f09520ba4a358110802b012c374801b004a5b0400b863b2cea53e463582e10d5e00549a28325069e12a4072826714c2045c2144025802e0094014967505c24d1402e40298066005c0128029099212e400d806702261b3c28984770aa20c7caab97a70806451c23740678dd205d4150868f17ce066435c82c50dba222c8ae894b049e08c448d843e806700a402584c9099a00ccb3a8067032e407c9434067806659d4033946b0331019e3748d350066006cad1801709da59d401484b9099a155c033831b033257ac3c481511d16123c048859900d2) (ReplayFast.packedGroup 6 0x11e4193897f058a40f401d8c11007a314c04d8c5509c6513a01ecc590fda0fa4a428737033623e447e888f113e22ec1848383083e3e4c175832d07b2199c152403b83b203a4a488c54807300c427b800d064e046c62b8039074a2ff201cc4f7289e3152018c003007211fca4988e9112600c47a840398d7a00342f38031858a25fa006c4f706460c9c0018c3117ca0b0461c8293006250d49738919001900c6160829308fe524c4708913001b397c006400f85820a4c2d6800f266211fca969492801f0b0497389191c4e003661f8bb7023630f2001c4fd09ee003c3698173000600344bf903d065e42b4265880e801b0034369817300060b9c07990ad0142044425d84cb099e469c6dd919b236619bc28190fd0f5a011a007c003001e25fc17391af0006003c4bf82e722ca03cc08891a300e2193421780a1034a03a4764832301ba003437486d30a0613cc87e823b22d600f410984c71db601ba007d03d05ca0034369817300060cbc1939041101e00d425a84c701a6469c05f91b30da625649c38219126e4c6458385b12b35003600186e9065e46d2001c0430dd2000c00690eb017e498400791f500720c9c01892c1098e4b0c06791611d9e188c1418f5d043221a45839319174500e627e80030dd203cc0508039001a010c87580bf24c2131c96180cf22c2140c9604039801a003c0d280e9002e021c02186e9000647d433b90eb017e00fc24b82a72eee136c951960d1eba169c27e943910d203cc9899319022237a4aea87df255e114c22a933104220bdc419400f80061ba400784f709fa03cc19184f32581003e01c803100061ba419184c72586003c0df403980620c8c26380391f8e600201cc77b300100c615b897f0dd2000c01d84f709fa35b2006c327006200e40068402807300141938031001a38ca018c00d0dd2000c804926100860c9c0d280f101ee25fc191908f00360b1405d81fd006200141b2803923ea2474ad884af03ee01ac11a822d258645840dd8b4880730d9401c80c7057221a498993192742225425183af076604147a89081112206d4130403180061ba40d2908f0072010c19180bb12fe03dc078820724c208fc11c822704664b0c8b0807f00d60dac0dd803123ea04e4063932902e217c441e931911d6128c5ce84dd257a055c112400380861b4c337800326e501ae07b80f1123a183c35a84f700f5017eb4d83bd0b260fea001c6d300860db43378631270e37c449f88731c2e000a021c6d300860014035805f24960d943ca888080bf02540358043000a1b4ca0d805f06ca43249d191de80bf506c021800500d61b4c9b988810ce21e6402f84bd23e5025625d8043000a01ac318924b13aa21b4990809480d7010c00286e9256a1ba403584bb21d501ae374941b23ea49841b280bd1532086403540438dd2010c95a84b50171033e1b58f168173010c37492a32eee0adc95a8327283647d425d90eb1c2e36d4b06886910e24c4c41788b5050a02e417884b709ee4b0c2db81bd18a902e610383af07f1010e3698043096a12ec02f85b30ce224fc44e88731c2e436202fd41b0c621b4c8f394391c2e36d423c886d26421a6c3c384f7096e47cc42681a500bd010e92586310da602e48a7836b008637549b98b2110d217ec33591ed03be0c8cb6782fd067a486205cc0b9256608f436984cf21c25e6443693210d361e1c50a40b98dd2169c05c914f019e4a4c26d8db5001a08e442640cf8da6132c4ce90e08173492c31886d306d6010c6ea9373164221c433591ed105e5274870821501d602e4a0c40bb8cd619dcb5340958da612fc9c38699150a19ac04a84c3293a47b204ad49d23e501ae25b92c280bf385c43693211b6a12fc25b91f30a0247c4296840923dd01460968e3280771ba495194392369004618c854f03f9000e01d806b22f6010491d8da5002a48f400880512466017c85f809505ca46ec06780090006010c0e2830510d202eca87931300e2225491891d904a20c4407a8ba6819f02540958257016a476430c84cf020d000e6d28009038a21a498c80bb034a0c9414d84cf2472000c245837123b2488c3ef842509ba113205dc86d264221a498c84cf01d23fac91c80b9027d017e0288041007601ac00a923d246619bc008917b1b4a48ec1728f5d028e227454791bb10d20a1432392f326323c6479c93310176526cb304051802200ec020806b002a48f48bd8da5247612ec85f803f00a24764338805f019e0b947ae91bb09fe21a44368647064a4c4c2c580bb2752488c91883af084a109c2ef848909ce4f145ae40bb885e00fc1728f5d237621a4038827326264bcc2a282d10dda4ea409c83791f19017e00a923d0ce212ec85f80bd22f60c1445382f480a300ec25d90bf0022596491184b72472086405d401180760104035811d097642fc8fc8015247a45ec6d2923b024221a44388129012a20bc97984bb217e0044004805f23b20144085405f9496192c8dd83052cc248c424484e70646040a008c1df097642fc02f83050c96476400884331bb50046008923480bf00fc9c591d914964eb406c91bb075e543c427805f024648d2094c4bb217e048443492f3247602548fc8015247a45ec6d282a706b20d7c9118009002248d421986fb10ce1d4433591d9281a324c525864b0fc646ec18284b32cc212249184121802a)))) (q (q (ReplayFast.packedGroup 6 0x12404083d71d4e29a2024c80304da110c1df831f11c6014c02481e0802702441f88001013a200c1d18013017a09b41e38443077e0c7c471805303c102f6048800107e20fcc00e809d078a5bcc0408803043e2f1cb6088d507ad004e249847c800302744018091003a0fcc1f8814b0eda0a7c00080bd0ae220ac009806d04520314040c377010103161e280c52772133c51a40c5803a18247ac8705058603ba05ec0d5274e0ca430e8b551a91027604883f30261024604881f7053602745108f72813b02440fb82530f8a0f543e380f9017a0334773833f003a0314844809c817b02440fb82530f8a0f5418f8d990c2e03e4053807a81230244c08867301960f543e28429053e1632048c3c500f60ddc02992a506a20f543e787c50efe10a4170826512c901ee5c8801c80a32cac38b801c808b122c2678a2e803f105c01d401d97fe01ec5ef82ed00a2301400e83d91f82034a00ec07b17be034c6028051012a0bb4a12891f11762464973807b17be02f407484171f821e6c00e8c09025a01141ad8f1d163e5a7439f82d329e2099413a809101b601ec5ef801f017a11840744091810e259c120401d8e9a5b4c5518023052e10440d0909b0042366c00e4051980a16a42da807b017a03a45ef8c0b180601840489467098a137c551909b00a101ee05e8c0500f616a407580f101d2024460140f1980a01ec2da8c0a81d7301403d85b5017a02545fc82ed01fa0a5435c89912b6a3a149868069122600d4312936302924e5203dc0bf060a30140758c0905da0a4c03d40eb817a0bb404a86b9180a0a4ca128e910e2a244cb44943b0c4a025435c936312c201949ca86710556229401a80c3100630143fa80e913d2302c4ab802d1cce13c41ec837c818704b41fb80e8817b03ac0788c050b6e0254176871501860a249c886b91232251c39a891326c625843238ba501ee3024079820723f616dc38a808705124e4448c92e72a8603844a387f52b2a244c9b193950ce202f415586b9122e23c448f820701ea0584104849f031a53a414f81d481ef0bb41d78c050b6e030c07880950d720a249c88919128e4b9c4899363122e23c43fa939501fa550c38a89612b2a1cd415595bb017a19c401a864726262e9449b938f01ea059c4f482d881eb16dc42d854108660532079cc05051202549c8820717f24fb4a4883d9025a0eac52a8a53106e05da078cbdf01d60c7c5fc80c31812301414480950b6e4e4448f88bb040e03c40078fc081e32fe47c9832081d7030c09a8c08818703ac0618c05051216dc1038bf50e9a301400a807b063e0b4c5fc908d22861694a3994530ef61f1c1ec87a880f727944f482ed180a02549c88913114a4d8c078807b17be07c423c865b0cbe1ae49ca930d0e2a2584044814e81d7301414480950b6e4e4448f88bb122622949b1820705da27a44f2879b17f20c7c07180f100f62f7c0f881af08f2031c32d865f0d724e54986814f12c1030e0758c05051216dc18f89e513d20bb460280952722244c452936301e201ec5ef81f108f2196c32f80fd272a4c3418687150112030a075c0eb180903c604a8bfb0cc601ea075cbf9073e0ff2022c12d0f6e3c747d4804480c30184a3740dd816a153a06dc459175e0ba406891e881b31274a39402d92c2019405e80350059034e18f8bf8818f0964020403d862e00f2060d17b043648f2059c8c9118621cc99080b32c9619d2059caef23bd02b60b793ee813b0f2c08f965a80c312ec056803b013a02c4060826f03e607d411181f9016613a418e82e10e760182060c01501821f243e884b70f4d03060608023052e1902060c2b5015a00ec04e8015018e0b8418e84b704ea08ac3ed805701822d445598006818f0ad405880ad002a034c0b0941f01b20b1402387db018d0366535800681a702c4056803b013a018418e84b70455018615a803b002a011c18a800901a61f6c09a8061046e0f441e540d38306434c067c16d2109031e0fe838104f502b614d83f7012212dc0568777097613d4bd9409d8b9a02749d640bf860a00ea05dc14f0619018e3fa8e971232251c9738913114a4d8c48f81e90b5a0a4c20686b901fa127c18693952a861c54aca968900c6191c05e80e10c4a04cc0a240b982e6090c624902f17cd000e001813c8137000c06d404f8006013a000c00300010256001817480ff000c4a6407b80061292038c0030b7901be001845e80d7000c51c405180062512023c0030871010e00182cc807f000c203403d80061b4201dc003064900e60018102806313ac255401b80460502007c3d900a1003600d861c80071b4c00184fd02e5000e27b8323065e0c9c0018479001a021c0d282e501e602a40508111063203a40188c3117ca0b0461c81bd286a003c24b92e7186e24641009537131a30fa018c479006250d441992e711c2246445b8f930072046c04d876d150100e601c8c5517da070c228968518cd00e63fc8d0c806309fc12482cb0ff24fe410e968501360a745639478801b13dc191800d006209fc124897f058a3d44448891b13220b2a018c3230062003499284f7064600c45f480ff001a00e458e87d525ce24644c88bec807300e41918031001a1db45f0839717bd00e6191803100061d545f84031801a13dc018803903de315201cc4f7006200e462c808f1652000c23f800d0522) (q (ReplayFast.packedGroup 6 0x18ebb9964500650146062801d003254a40514035803a4c0c174961301460064062402f8036007c04a82c90ffe005423c8b31134226940288b35018618540318b2e803711e400f80650592025400d8b31166e26844d28b3501261ae48bb80831d21006e00f80651e5a006c1ec874d012a0b2423c8b2d16622cdc4d089a5005e00d407483f116461da404680938b6a2caa046c7f50d7245dc38a94251b061a4c489891b26c6038c04f40358fea03f420685b92a6e00d438a808d13bd006e4018095003e0b2407e8479081a10a4733828101d22cc459b89a1134a1fd42dc850b272200d438a89df0036023648981e701c2037c060885a80cb307409840358d7203f48bb87151d225094348803512264d8c186830b00ca4ea4ad48096810703f435c94252d121c5448986250cb64d8c45280bb2729015e2dc8126809f0b2435c80fd0d2254dc2dc85e9122624547488715135626b49b1935f01be03840b2401f8076007c04683f30105007e02b804f0126007c01d873f10063c6c3b0801d00322c742f080e8803f024c02b804f003a007c78d80e90c3e2c7200fcbed00ae0074049801f167a323c1cc81930ea62faa049c057009e039c01d4057812600ec02b80cd17e5024e01d808d97c60234049808381062fca049cb1d1e162264074801d07b22fb404a81e70fea02b45f5408d97da025402b801501062f8c3fa8bf30fb6169c00e84150185020e00e871b17d5015e02b8bf080ff00740b483a700f5015e02b801c80f7001c00c800880b3021cada40578e2e2faa027c01d0e262fc2025c80d003224ba018c01d25ca006403d402f85260a3c164402582b6001a011d143000d006e59183e5166d006600e802b0046073c0e880b7004a006402b9303298e59d40688b7705c24bac0c486050c46181c9f1826f281a012c017803100360c7c6078c2f086e22141dd8c20806304e407d81af022600c440984db0b4e00bc0b980e9048627fc6218be7189202e44aa95b5017a1ae40598913122a00d406f867126c64d7c0b182d8809713bcb9440198056008c96280250032013c32b946b012a03a40dc801700961464551864e809700ac0118019004a013ca3581b9039e011c84d80f901dd00f628c8aa304f500660158025003a01646218019010650040258c0e8033013c0128059188600ac01192c501d200f400c801d00fe020e38b8c4c80ff00743b68c490696303cb5686110a3230ba02cc02b007a01640e88075a03e0072027d5470055012e01180e904860a1462181730ade311462487f50bd6245c48a88f726be02344828163188e141c2a58c20807b00acaa3802b0046073c41082dd258a009418a803b007a5ffc02786050a324d6c2b9403d8056073c0118821062a03ec16e802503a206bc00e80151db60254025901f0196420c62484e517cd0096015802301d215c400e8161007a0f6401281310b8e01d463c8c7300fe3c8a03ac0950fde1c5c62f8f2318b90096012803d00ea00ac00a80b701260f6427a8023078615c400e808327ba2c1ca778aa306c101d601580230f9500f601580150ae200f43d78130807b009401585710b4e00f444c8015003a1274a778aa306c257ca01ec02b0ae204c2012c02b0ae2073c01d8025277604c2012c02b00460f0c96284f5022a2b1400d803b002a02dc2128025012602ac12d861527b10096015803b084a073c01183c3258a0454246801501aa29ac56284b701ae00f426c80250c7e005400e83f50c0601d2055c02b00464b141e184010b9e13d41018115158900ae055803b003a00ac8a1857721360d840c1402b81fe02acb0c8a3b092605842b58101020a02548428c150055041600e810386d202465ab80908203011c39f94ad072102ae0c28f0b0262087c0c28f1b283e03fc14d80130202015c18f84f5015504060c2880304a654a4785801d178e19a403a8f03037d03fe2bd80ff10063a0207fc03b0af60614262801d0aea5bd401481ad0e3601ca014c095075242148729447081e00a461c40f9a07a13bc27680250ee503de04a81fd2286193a012c4250fb2009203bc48700ed03d65e38b7e81e755cc32740f1812a320463d82ef12562fca077c899026103ae1b6819081c7102c39b845c8183046425081b102761c2a059c51d2f8d01be00a806f026a1f6c09686b30b4e0f6407184050fa63f04048d715164901be0378091012a043c0749085075202cc0608c1718be30e40c9816a81830254be38997122e30cc6068849130102ce1709685026d024617c8b4080df12340c28a6b00760b5c187830500de011c2498479002a02cc5a087db178e480425b8739012102ce00a8edb0f0e1b2c059908512b6030463a40dbad0a04042bb96a10e7e5b0495b40d5824a2dda066c3f30259024e24684da80a70da4049400d80a6033400640d3800a120402d922281974f2c2c29170805f00bc1ab81ea80ef01dc01c4049809200ba064c3b50039027617380a101522ac40e882012f2a0272062c08114c22dd205ecefd216a1d5c1e490be813b161c00e40918d1a18fc14340818796007201ec6830ca200f2024c36f1c01000614d801d0026000473387c70f8a01ec02992ef05c20c7c30483b50e9e2cfc3b880c9138d004e00e8a21077217b400981512591004e1dc8d9e800302441f883f3078a0e8c00e809d10060004b798013274e) (ReplayFast.packedGroup 6 0x254002812d01ce004a002c003003a0064028800108460034173930305c200140d7876d029610440ea8a61000601b400c8803002a412cb6080f5148a3cd402486a31cd2441cbb9836f1c9600ca009cc7b04ba56d2002c003100603f404a821f23ca0014ada805504b900160018c7b18922cc46818f0b07e6023c002400d8006108c00c880300a2000404a802718f60fcc01080810eda0172000c003003a004c011800d0f0e014400d8001000e003c01440018006007400c85e101d2399c02280010f8e47a45c880c905c20e4cb19400d80060144011801301de003404a40238006004c0118f1b01d2039c3c3801d00a2006c2f0802b0ebd008e001801d00263c6c07483ed01ce014401882e7260600dcb9b8022806f000c00e803126060b9c0288013002a3c6c07483ed100610a414080e7012a1fa400c80230bc23ed459889a51342015c0274031800600740098f1b01d20fb4049800300a2004c78d80e901ce025400e8019004e1784598401380060144009878700360074012800f1bed00a61d38c788027000c012842300620b9c00e93030052014401b803b00ce27f4026939d03ba4d5c01c84ed0d2e157c00984e1010a026a01dc003004a108c01882e700b600a201bc713189900c60018051004a025400e8df7004f03f4013402980060094008c09500a2003600880231d260034035402780b21452011c02301290096001801d0e3601b2011cc4913fe280c0448b268043045c0014011812a3124598828d18f1003e04a97c71226238405982ab011210bc73c84f514110036145808f0017025435c800b05965d7c14e400b812a1ae407e95b513a231e2002c2cb184e018a001c01500060074011800b016a008417d80dd028600341709303183a001424e94731ae64efc0849573004d001600e93030046413401e8004801b008c06e82fb004202d405f801d05d20234023875f2ae6017c82693b10211002e00a8003003a008c0d7800b03b6153c0b080e9001a0b84981875f001e01dc8a98d050075003e0018023001600343af8037000d0036001800b0022025400e82e9008e1d7c079400b800602fc01182e501520284005800305ce009400e400b838e073405180388007002c00a801d0046000c010803105c24c0c00680d92ae601ec007806101d1003e00e816f0bae2c1a006c0230ada007400c801500a5000e0058043003a0064011800305c2003418c8065194255ca006c7c10045000e00580410046007400c804314c2025405f82e90006011c01f80792ae6020a005c00f00de008c2b8856f008602fc00182e100160034014400f823601ba005c023002a00743e680ed001e002c03a4003811a000a037c0230ae2007487283692059010e05f8023016a0b9405480a103a6072c01c8097008606cc2278da1013901860e482ce8083454c8724029812e00e2011c02900461d7c014c02905c201840208015004200548a19303005601bc06494470f2e169c052941280c30074014930300560054020856b004204b4029c053288e1e5c03885a72be5010601482e105ce00740208e2b0205010602083a916864392014c029002a0084018402981ee0074014849305d201840238102805302fc00e802b0b3600c404096c10072010c02a80292d42027c048406f816201ba038d2d30191018603080c70e9a11e42468487210a0ea4038807301160c0203bd73706d201ea033c06705ce32a202dc0192ec5002e173800b000a120419d805b17825cdc03b8019096e173c209809906aa480a03ac2e701a60102001c07d000601d201dc2e702aa00ea017c305005d006e182801a806b0c14078401f860a00d2001c003003d028e31e801e80fb01f400f409faaae007a04bd345003d0176182805c810b0c14042406780ce36ea03cc367003d01ce033917c80e3019c8bd406180ce461a02fc06722f1010e089801e807b4994057927c80770104002922f244624340864027800a48bc057922280430084249875f004202d48a18258804300f401382e100860064981805f00420ad4037402180763074530802115460a5c9f194732d3652f202fc019003a0f6403d805f012e2c1a02fc3d9183a15b45308b0702de03a403084b12ee9010e013875f000e450c01bc01d05c2076ca638609006e017c9f19572806f4e6c0ed803b00f20c7423d80a6804f00f43c3803b05d221ec1698071003a006401b95730ae215ac246802700e500de020807b006e019c23c918922ce19c4246896d22f500f61ec801d007a00ec17080430262307406d8b070122025e067807a80871d7c201854f004500f600e83d900760fec02182e910f60ebc23382d3012e006401e856b160e1234013403d80ce00ec169809505aa0c14ab991872312459c31282ab0ce21234a23803d05e645ec384865b111210b443240978806153c3af8b53000d009e03380270101024e033918a811b21ec00f40838632193a038c2e9008e1d7c2a6406780ce058400e836d00f5019e075801c80cb193c04a40638516103407e84a680a30c7c00f4035807600be00d802f053e01c405a825b0096014401a80191bbd00d600d802f04b602d402587ff053e01c407280512c660b8401a80e9003a11e45308065148a019c0b786a3220e018c734406583aa067453080e9003a00543eb87d11cda171c4e4870700ce51440b786a3220e))) (q (ReplayFast.packedGroup 3 0x5b40048399000e3a4c059930d2b6a18941348671011625b401393032611001e63d86b3182d0016001800100a20014003800d1132004a003c00300220034211800500a2000404a8013000e3c2c07480170016009c1738ddf13f9002e0018051003a31e4624839b0016305c043804a8023000c0068423000a014407e80950d721034000801900220a4c01397c72b6a02cc0348f9d05ce244c155867103aa4d8c0c684a100263c2c1f980e903ce27cc0164013806a313a008c00301fa025435c840d18f231ec624975d1e160fcc4a5894301d2309c41c801709422d6c0c69488801b000c00880058ebe000c02880fd0002) (q (ReplayFast.packedGroup 2 0x5c03f943f003e090a003c01d00020014389829c800b000c04a800105961fd400a801d004a0bbc09687db018603341ec85a7002e0a64a1381e7122a4d7c9cb806c8003000c003800500a200bc000800f000631e463d807f1e1603a2003c75f000600143a68051005e0a2c07e84790002025400e801900da) (ReplayFast.packedGroup 0 0x1805100020b2c04a8005053a001c1778f0b01d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38852 : (runProg 6 (evenMask 217) (s38852,get4 s38852 0) p38852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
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
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h44 h58 h84 h86 h88 h90 h92 h102 h104 h106 h112 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3295 127),(R Z6691 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z659 79),(R (R Z4274 u22 22) u86 86),(R Z7576 u92 92),(R u79 Z659 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5334 u22 22) u86 86) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2522 49),Z6036,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3517,Z6846,(R u65 Z129 65)⟩,⟨Z758,Z4548,Z7728,Z758⟩,⟨Z1834,(R (R Z5417 u22 22) u86 86),Z1834,Z1834⟩,⟨(R u113 Z2733 113),Z6154,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3735,(R Z7056 u92 92),(R u15 Z315 15)⟩,⟨(R Z1074 u86 86),(R Z4879 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5636 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2955 113),Z6316,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z506 u90 90),Z3950,(R Z7232 u92 92),(R Z506 u90 90)⟩,⟨Z1366,(R (R Z5082 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2302,(R Z5853 u112 112),Z2302,Z2302⟩,⟨(R u127 Z3164 127),Z6538,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3352,Z6727,(R u65 Z25 65)⟩,⟨Z702,(R (R Z4305 u22 22) u86 86),(R (R Z7624 u44 44) u116 116),Z702⟩,⟨(R Z1631 u24 24),(R (R Z5353 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2540 113),Z6064,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3581,(R Z6898 u116 116),(R u84 Z175 84)⟩,⟨(R u79 Z792 79),(R Z4680 u112 112),(R Z7763 u116 116),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),(R Z5511 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z6188 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3765,(R Z7108 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4939 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2128,(R Z5728 u112 112),Z2128,Z2128⟩,⟨(R u58 Z2988 58),Z6428,(R u58 Z2988 58),(R u58 Z2988 58)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4057 u22 22) u86 86),Z7261,(R u79 Z544 79)⟩,⟨Z1404,(R Z5120 u106 106),Z1404,Z1404⟩,⟨Z2344,(R Z5934 u44 44),Z2344,Z2344⟩,⟨Z3218,Z6563,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,(R Z6761 u116 116),(R u1 Z42 1)⟩,⟨Z718,(R Z4379 u90 90),(R (R Z7655 u44 44) u92 92),Z718⟩,⟨(R Z1734 u38 38),(R (R Z5374 u22 22) u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2594,(R Z6092 u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R Z6973 u92 92),(R u1 Z206 1)⟩,⟨(R Z889 u22 22),(R Z4747 u112 112),(R (R Z7846 u44 44) u116 116),(R Z889 u22 22)⟩,⟨(R u102 Z1958 102),(R (R Z5538 u90 90) u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2837 127),(R Z6216 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,Z7129,(R u1 Z415 1)⟩,⟨Z1274,(R Z4966 u90 90),Z1274,Z1274⟩,⟨(R Z2158 u44 44),(R (R Z5770 u106 106) u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6460 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4116,(R (R Z7338 u44 44) u92 92),(R Z589 u44 44)⟩,⟨Z1480,(R Z5165 u106 106),Z1480,Z1480⟩,⟨(R Z2372 u38 38),Z5980,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3244 63),Z6596,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R Z6823 u92 92),(R u1 Z89 1)⟩,⟨(R u15 Z741 15),(R Z4456 u112 112),(R (R Z7685 u92 92) u116 116),(R u15 Z741 15)⟩,⟨Z1789,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1789,Z1789⟩,⟨Z2659,Z6126,Z2659,Z2659⟩⟩,⟨⟨Z258,Z3680,(R Z7013 u116 116),Z258⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4793 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1990,(R (R Z5571 u90 90) u106 106),Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),Z6256,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z459,Z3869,(R Z7170 u116 116),Z459⟩,⟨(R u58 Z1297 58),Z5010,(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2236,(R Z5824 u112 112),Z2236,Z2236⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6487 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z618,(R (R Z4254 u22 22) u86 86),(R Z7439 u44 44),Z618⟩,⟨Z1506,(R (R Z5314 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2470,(R Z6011 u44 44),Z2470,Z2470⟩,⟨(R u127 Z3262 127),Z6659,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R Z6701 u116 116),(R u1 Z8 1)⟩,⟨Z676,(R (R Z4283 u22 22) u86 86),(R Z7585 u116 116),Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6043,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z146,Z3525,Z6870,Z146⟩,⟨(R u15 Z762 15),(R Z4624 u106 106),(R Z7736 u44 44),(R u15 Z762 15)⟩,⟨(R u104 Z1851 104),(R (R Z5424 u90 90) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2744 113),(R Z6159 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,(R Z7065 u116 116),(R u79 Z331 79)⟩,⟨(R Z1150 u24 24),(R Z4888 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2084,Z5653,Z2084,Z2084⟩,⟨(R u58 Z2966 58),(R Z6332 u44 44),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z3988 u22 22) u86 86),(R Z7236 u92 92),(R (R Z510 u90 90) u106 106)⟩,⟨Z1383,(R (R Z5086 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2313,(R Z5865 u112 112),Z2313,Z2313⟩,⟨(R u58 Z3182 58),Z6547,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R Z6736 u92 92),(R u65 Z29 65)⟩,⟨Z706,(R (R Z4312 u22 22) u86 86),(R (R Z7638 u44 44) u92 92),Z706⟩,⟨(R Z1655 u92 92),(R (R Z5360 u22 22) u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2544 49),Z6071,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3595,(R Z6912 u44 44),(R u84 Z181 84)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4708,(R Z7787 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5519 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2791 102),Z6195,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3773,(R (R Z7113 u44 44) u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4944 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5735 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z6436,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R Z4068 u90 90),(R Z7278 u44 44),(R u79 Z555 79)⟩,⟨Z1413,(R Z5131 u106 106),Z1413,Z1413⟩,⟨Z2349,Z5946,Z2349,Z2349⟩,⟨(R Z3225 u122 122),Z6572,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,Z6783,(R u65 Z62 65)⟩,⟨Z722,(R (R Z4396 u90 90) u106 106),(R Z7663 u92 92),Z722⟩,⟨(R u102 Z1751 102),(R (R (R Z5378 u22 22) u86 86) u112 112),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2607 49),Z6103,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R (R Z6979 u92 92) u116 116),(R u65 Z221 65)⟩,⟨Z935,(R Z4754 u90 90),Z935,Z935⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5544 u90 90) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6221 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3830,(R Z7134 u116 116),(R u1 Z424 1)⟩,⟨(R Z1283 u90 90),(R Z4974 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2209,(R Z5775 u112 112),Z2209,Z2209⟩,⟨(R u127 Z3063 127),(R Z6472 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z595,Z4132,(R Z7350 u116 116),Z595⟩,⟨Z1490,(R Z5173 u106 106),Z1490,Z1490⟩,⟨(R u102 Z2383 102),Z5986,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),(R Z6611 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R Z6827 u92 92),(R u1 Z100 1)⟩,⟨(R u79 Z745 79),Z4484,(R Z7694 u116 116),(R u79 Z745 79)⟩,⟨Z1800,(R (R Z5405 u22 22) u86 86),Z1800,Z1800⟩,⟨(R Z2671 u20 20),Z6134,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3688,Z7032,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z4798 u22 22) u86 86),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u104 Z2006 104),(R Z5580 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6270,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z471,Z3878,(R Z7197 u44 44),Z471⟩,⟨(R u58 Z1301 58),(R Z5041 u106 106),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2241,(R Z5838 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z6514 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4259 u22 22) u86 86) u90 90),(R Z7458 u116 116),(R u15 Z622 15)⟩,⟨Z1513,(R (R Z5319 u22 22) u86 86),Z1513,Z1513⟩,⟨(R Z2478 u40 40),Z6016,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),Z6667,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,Z6713,(R u1 Z15 1)⟩,⟨Z686,(R (R (R Z4287 u22 22) u86 86) u106 106),(R Z7592 u44 44),Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5344 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6054 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3542,Z6884,(R Z162 u20 20)⟩,⟨(R u15 Z766 15),Z4640,(R Z7743 u44 44),(R u15 Z766 15)⟩,⟨Z1859,Z5433,Z1859,Z1859⟩,⟨Z2755,Z6164,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z344 79),Z3756,(R Z7095 u92 92),(R u79 Z344 79)⟩,⟨(R u88 Z1158 88),Z4903,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,(R Z5704 u112 112),Z2095,Z2095⟩,⟨(R u58 Z2977 58),Z6343,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u15 Z517 15),Z4004,Z7246,(R u15 Z517 15)⟩,⟨(R Z1390 u92 92),(R Z5103 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2326,Z5872,Z2326,Z2326⟩,⟨Z3192,(R Z6552 u44 44),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,Z6742,(R u65 Z34 65)⟩,⟨Z710,Z4340,(R Z7643 u92 92),Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5365 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z6080,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z185,Z3614,(R Z6920 u92 92),Z185⟩,⟨(R u113 (R u65 Z853 65) 113),Z4724,(R (R Z7809 u44 44) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),(R (R Z5525 u90 90) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,Z6200,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z393 88),Z3799,Z7118,(R u88 Z393 88)⟩,⟨Z1242,(R (R (R Z4948 u22 22) u86 86) u112 112),Z1242,Z1242⟩,⟨Z2143,Z5745,Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z6444,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z567,Z4078,(R Z7285 u44 44),Z567⟩,⟨Z1452,Z5138,Z1452,Z1452⟩,⟨Z2355,Z5958,Z2355,Z2355⟩,⟨(R Z3229 u122 122),Z6586,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,Z6807,(R u65 Z66 65)⟩,⟨(R u15 Z730 15),(R Z4412 u90 90),(R Z7674 u92 92),(R u15 Z730 15)⟩,⟨Z1770,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z6110,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z6990,(R u65 Z232 65)⟩,⟨(R Z941 u20 20),(R (R Z4784 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5550 u90 90),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2855,Z6226,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R Z7158 u44 44),(R u65 Z440 65)⟩,⟨Z1289,(R Z4978 u90 90),Z1289,Z1289⟩,⟨Z2217,(R Z5784 u112 112),Z2217,Z2217⟩,⟨(R u58 Z3082 58),(R (R Z6476 u44 44) u92 92),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨Z606,Z4152,(R Z7365 u44 44),Z606⟩,⟨Z1495,(R Z5177 u106 106),Z1495,Z1495⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R Z6618 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,Z6833,(R u1 Z104 1)⟩,⟨(R u79 Z749 79),(R Z4500 u112 112),(R Z7702 u116 116),(R u79 Z749 79)⟩,⟨Z1813,(R (R Z5409 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u49 Z2707 49),Z6139,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3710,Z7042,(R u102 Z282 102)⟩,⟨(R Z1044 u22 22),(R Z4825 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2013 104),(R Z5601 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6282 u116 116),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z480,Z3884,Z7217,Z480⟩,⟨Z1305,(R (R Z5073 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2288,(R Z5845 u106 106),Z2288,Z2288⟩,⟨(R u63 Z3140 63),(R Z6521 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4266 u22 22) u86 86),(R (R Z7480 u44 44) u116 116),(R u15 Z634 15)⟩,⟨Z1529,(R (R Z5325 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2511 49),Z6022,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z6676 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z6720,(R u65 Z21 65)⟩,⟨Z691,(R (R (R Z4298 u22 22) u86 86) u112 112),(R Z7609 u116 116),Z691⟩,⟨(R Z1627 u24 24),(R (R Z5349 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2535 113),Z6059,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3561,Z6891,(R Z166 u20 20)⟩,⟨(R u79 Z786 79),(R Z4664 u106 106),(R Z7756 u116 116),(R u79 Z786 79)⟩,⟨Z1885,Z5463,Z1885,Z1885⟩,⟨(R (R Z2776 u22 22) u38 38),Z6174,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z354,Z3761,Z7101,Z354⟩,⟨Z1167,(R Z4917 u112 112),Z1167,Z1167⟩,⟨Z2104,Z5712,Z2104,Z2104⟩,⟨(R u58 Z2983 58),Z6406,(R u58 Z2983 58),(R u58 Z2983 58)⟩⟩,⟨⟨(R u15 Z525 15),Z4028,Z7253,(R u15 Z525 15)⟩,⟨Z1397,(R Z5110 u90 90),Z1397,Z1397⟩,⟨Z2340,Z5915,Z2340,Z2340⟩,⟨Z3197,(R Z6558 u116 116),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3397,Z6753,(R u1 Z38 1)⟩,⟨Z714,Z4360,(R Z7648 u92 92),Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6087,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z194,Z3618,Z6961,Z194⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4735 u22 22) u86 86),(R (R Z7834 u44 44) u116 116),(R (R Z885 u20 20) u22 22)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5534 u90 90),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2815 63),Z6210,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,Z3813,Z7124,Z406⟩,⟨Z1257,(R Z4952 u90 90),Z1257,Z1257⟩,⟨(R u58 Z2153 58),Z5751,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u127 Z3045 127),(R Z6454 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z577,Z4104,(R Z7332 u92 92),Z577⟩,⟨Z1470,(R Z5150 u106 106),Z1470,Z1470⟩,⟨Z2364,Z5964,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R Z6591 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R Z6818 u92 92),(R u65 Z70 65)⟩,⟨(R u15 Z735 15),Z4424,(R (R (R Z7679 u44 44) u92 92) u116 116),(R u15 Z735 15)⟩,⟨Z1783,(R (R Z5396 u22 22) u86 86),Z1783,Z1783⟩,⟨(R Z2645 u116 116),(R Z6121 u92 92),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R Z6998 u116 116),(R u65 Z239 65)⟩,⟨(R u84 Z951 84),(R (R Z4788 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1970 102),(R (R Z5566 u90 90) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2880 u40 40),Z6242,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R Z7163 u44 44),(R u65 Z449 65)⟩,⟨Z1293,Z4988,Z1293,Z1293⟩,⟨Z2224,(R Z5817 u106 106),Z2224,Z2224⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6480 u92 92),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z614 u92 92),Z4172,(R Z7424 u92 92),(R Z614 u92 92)⟩,⟨Z1500,(R Z5188 u112 112),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5999,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z6624,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,Z6837,(R u65 Z118 65)⟩,⟨(R u79 Z753 79),Z4532,(R Z7723 u44 44),(R u79 Z753 79)⟩,⟨Z1818,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1818,Z1818⟩,⟨Z2724,Z6148,Z2724,Z2724⟩⟩,⟨⟨(R Z294 u86 86),Z3721,(R Z7048 u44 44),(R Z294 u86 86)⟩,⟨Z1063,(R Z4855 u112 112),Z1063,Z1063⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5606,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2930 49),(R Z6304 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z484,(R (R Z3911 u22 22) u86 86),(R Z7227 u92 92),Z484⟩,⟨Z1341,(R (R Z5077 u22 22) u86 86),Z1341,Z1341⟩,⟨(R Z2293 u112 112),(R (R Z5849 u106 106) u112 112),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u127 Z3153 127),Z6528,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4270 u22 22) u86 86),(R Z7568 u92 92),(R u79 Z648 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5329 u22 22) u86 86) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2517 49),Z6031,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3274 63),(R Z6682 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3297 127),(R Z6692 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z660 79),(R (R Z4275 u22 22) u86 86),Z7578,(R u79 Z660 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5335 u22 22) u86 86) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6039,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3519,(R Z6851 u44 44),(R u65 Z130 65)⟩,⟨(R u15 Z759 15),(R Z4564 u106 106),(R Z7730 u116 116),(R u15 Z759 15)⟩,⟨(R u104 Z1845 104),(R Z5418 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2738 113),Z6155,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3737,Z7057,(R u15 Z318 15)⟩,⟨Z1075,(R Z4884 u106 106),Z1075,Z1075⟩,⟨(R u104 Z2075 104),(R Z5639 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2956 113),Z6320,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3954,(R (R Z7233 u44 44) u92 92),(R Z507 u106 106)⟩,⟨Z1367,(R (R Z5083 u22 22) u86 86),Z1367,Z1367⟩,⟨Z2303,Z5856,Z2303,Z2303⟩,⟨(R u127 Z3165 127),Z6539,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,(R Z6728 u116 116),(R u65 Z26 65)⟩,⟨Z703,(R (R Z4306 u22 22) u86 86),(R Z7633 u92 92),Z703⟩,⟨(R u88 Z1646 88),(R (R Z5355 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2541,Z6066,Z2541,Z2541⟩⟩,⟨⟨Z176,Z3582,Z6899,Z176⟩,⟨(R Z810 u112 112),Z4684,(R Z7766 u116 116),(R Z810 u112 112)⟩,⟨(R Z1894 u38 38),(R (R Z5514 u90 90) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),Z6190,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3767,(R Z7109 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4940 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2130 u106 106),Z5731,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u58 Z2989 58),(R Z6430 u44 44),(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4058 u22 22) u86 86),(R Z7262 u116 116),(R u79 Z545 79)⟩,⟨Z1406,Z5126,Z1406,Z1406⟩,⟨Z2345,(R Z5935 u44 44),Z2345,Z2345⟩,⟨Z3219,Z6564,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,(R Z6767 u92 92),(R u1 Z43 1)⟩,⟨Z719,(R Z4380 u90 90),(R Z7656 u92 92),Z719⟩,⟨(R Z1735 u38 38),(R (R (R Z5375 u22 22) u86 86) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2596 49),Z6095,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3635,(R Z6976 u92 92),(R u1 Z211 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4749,(R Z7849 u116 116),(R (R Z915 u86 86) u90 90)⟩,⟨(R u102 Z1959 102),(R Z5539 u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2840 127),Z6218,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3826,Z7131,(R u1 Z420 1)⟩,⟨Z1277,(R Z4968 u90 90),Z1277,Z1277⟩,⟨Z2189,(R Z5772 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R Z6462 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4125 u22 22) u86 86),(R Z7339 u92 92),(R Z590 u44 44)⟩,⟨Z1481,Z5166,Z1481,Z1481⟩,⟨(R Z2373 u38 38),(R Z5981 u92 92),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3247 63),Z6607,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R (R Z6824 u44 44) u92 92),(R u1 Z90 1)⟩,⟨(R u79 Z742 79),Z4460,Z7688,(R u79 Z742 79)⟩,⟨Z1791,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1791,Z1791⟩,⟨Z2664,Z6130,Z2664,Z2664⟩⟩,⟨⟨(R Z268 u22 22),Z3683,(R Z7027 u44 44),(R Z268 u22 22)⟩,⟨(R u84 Z999 84),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2001 u40 40),(R (R Z5573 u90 90) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2889 88),Z6260,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z463,Z3873,(R Z7176 u92 92),Z463⟩,⟨(R u58 Z1298 58),Z5011,(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2237,(R Z5828 u112 112),Z2237,Z2237⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z6488 u92 92),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4256 u22 22) u86 86),(R Z7441 u116 116),(R u15 Z619 15)⟩,⟨Z1507,(R (R Z5315 u22 22) u86 86),Z1507,Z1507⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6012 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),Z6660,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R Z6702 u116 116),(R u1 Z9 1)⟩,⟨Z679,(R (R Z4284 u22 22) u86 86),Z7588,Z679⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6050,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z152,Z3536,(R (R Z6875 u44 44) u116 116),Z152⟩,⟨(R u15 Z763 15),Z4628,Z7737,(R u15 Z763 15)⟩,⟨Z1853,(R (R Z5427 u90 90) u112 112),Z1853,Z1853⟩,⟨(R u113 Z2745 113),(R Z6160 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3743,(R Z7070 u92 92),(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),Z4896,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2087,(R Z5659 u112 112),Z2087,Z2087⟩,⟨(R u58 Z2968 58),Z6336,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3992,(R Z7243 u44 44),(R (R Z511 u90 90) u106 106)⟩,⟨Z1387,(R (R Z5087 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2317,Z5868,Z2317,Z2317⟩,⟨Z3185,Z6548,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,Z6737,(R u65 Z30 65)⟩,⟨Z707,(R Z4316 u90 90),(R Z7639 u92 92),Z707⟩,⟨Z1659,(R (R Z5361 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z6072,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z182,Z3596,Z6913,Z182⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4712 u112 112),(R (R Z7788 u44 44) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5520 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),Z6196,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z390,Z3774,(R Z7114 u92 92),Z390⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2135,(R Z5736 u106 106),Z2135,Z2135⟩,⟨(R u63 Z3019 63),(R Z6438 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4073,Z7279,(R u79 Z556 79)⟩,⟨(R Z1418 u20 20),(R Z5134 u112 112),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2351,Z5954,Z2351,Z2351⟩,⟨(R Z3226 u122 122),Z6580,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3436,Z6784,(R u65 Z63 65)⟩,⟨Z723,(R Z4400 u90 90),(R (R Z7664 u92 92) u116 116),Z723⟩,⟨(R u102 Z1757 102),(R (R Z5379 u22 22) u86 86),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2609 49),Z6104,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3642,(R Z6980 u92 92),(R u65 Z225 65)⟩,⟨Z936,Z4757,Z936,Z936⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5546 u90 90),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6222 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3831,Z7135,(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R (R Z4975 u90 90) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2210 u44 44),(R Z5779 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3068,(R (R Z6473 u44 44) u92 92),Z3068,Z3068⟩⟩,⟨⟨Z600,(R Z4136 u90 90),Z7356,Z600⟩,⟨Z1491,(R (R Z5174 u106 106) u112 112),Z1491,Z1491⟩,⟨Z2384,Z5988,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z6612 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,Z6829,(R u1 Z101 1)⟩,⟨(R u79 Z746 79),(R Z4488 u106 106),Z7695,(R u79 Z746 79)⟩,⟨Z1808,(R (R Z5406 u22 22) u86 86),Z1808,Z1808⟩,⟨Z2700,Z6135,Z2700,Z2700⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3697,(R Z7034 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨Z1023,(R Z4813 u90 90),Z1023,Z1023⟩,⟨(R u104 Z2007 104),(R (R Z5581 u90 90) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6272,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z472,Z3880,(R Z7199 u116 116),Z472⟩,⟨Z1302,Z5050,Z1302,Z1302⟩,⟨Z2276,(R Z5842 u106 106),Z2276,Z2276⟩,⟨(R u63 Z3136 63),(R Z6515 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4260 u22 22) u86 86) u90 90),Z7464,(R u15 Z630 15)⟩,⟨Z1516,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1516,Z1516⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6018 u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),Z6668,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3322,Z6714,(R u1 Z18 1)⟩,⟨Z688,(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7594 u116 116),Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6055 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z163,Z3543,Z6885,Z163⟩,⟨(R u15 Z767 15),(R Z4652 u106 106),(R Z7745 u116 116),(R u15 Z767 15)⟩,⟨(R u104 Z1862 104),Z5441,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2764,Z6170,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z346 79),Z3758,Z7096,(R u79 Z346 79)⟩,⟨(R u88 Z1159 88),(R (R Z4905 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,Z5707,Z2096,Z2096⟩,⟨(R u58 Z2978 58),Z6344,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u15 Z518 15),Z4008,Z7248,(R u15 Z518 15)⟩,⟨(R Z1392 u92 92),(R Z5104 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2327,Z5874,Z2327,Z2327⟩,⟨(R u58 Z3194 58),Z6554,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R Z6745 u116 116),Z35⟩,⟨Z711,(R Z4344 u106 106),(R Z7644 u92 92),Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6082 u44 44),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨(R u84 Z186 84),Z3615,Z6922,(R u84 Z186 84)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4728,(R Z7812 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R (R Z5528 u90 90) u112 112),Z1923,Z1923⟩,⟨(R u63 Z2808 63),Z6202,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3800,Z7119,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1247,(R (R Z4949 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u58 Z2144 58),(R Z5747 u112 112),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u63 Z3030 63),(R Z6450 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z568,Z4080,(R Z7287 u116 116),Z568⟩,⟨Z1455,(R Z5141 u106 106),Z1455,Z1455⟩,⟨Z2358,Z5960,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z6587,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,Z6808,(R u65 Z67 65)⟩,⟨(R u15 Z731 15),(R Z4417 u90 90),(R (R Z7675 u92 92) u116 116),(R u15 Z731 15)⟩,⟨Z1771,(R (R Z5391 u22 22) u86 86),Z1771,Z1771⟩,⟨(R u113 Z2634 113),Z6112,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,Z6992,(R u65 Z233 65)⟩,⟨(R u84 Z948 84),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1967 102),(R (R Z5559 u90 90) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2859,Z6227,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),Z3848,Z7159,(R u65 Z441 65)⟩,⟨Z1290,Z4980,Z1290,Z1290⟩,⟨Z2218,(R Z5785 u112 112),Z2218,Z2218⟩,⟨(R u58 Z3084 58),(R Z6477 u92 92),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨Z609,Z4160,(R (R Z7389 u44 44) u116 116),Z609⟩,⟨Z1496,Z5178,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5994,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6619 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R Z6834 u44 44),(R u65 Z115 65)⟩,⟨(R u79 Z750 79),Z4504,(R Z7709 u116 116),(R u79 Z750 79)⟩,⟨Z1814,(R (R Z5410 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u49 Z2712 49),Z6140,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3716,Z7043,(R u102 Z286 102)⟩,⟨(R Z1045 u22 22),Z4827,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2029,Z5603,Z2029,Z2029⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6286,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z481,Z3885,Z7218,Z481⟩,⟨(R u58 Z1306 58),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5846 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3149,(R Z6522 u116 116),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4267 u22 22) u86 86),(R Z7483 u116 116),(R u79 Z645 79)⟩,⟨Z1530,(R (R Z5326 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u49 Z2514 49),Z6023,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R (R Z6678 u44 44) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z6721,(R u65 Z22 65)⟩,⟨Z693,(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7618 u44 44),Z693⟩,⟨(R Z1628 u24 24),(R (R Z5350 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2536 113),Z6060,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3575,Z6895,(R Z167 u20 20)⟩,⟨(R u79 Z787 79),(R Z4668 u106 106),Z7757,(R u79 Z787 79)⟩,⟨Z1886,(R Z5469 u112 112),Z1886,Z1886⟩,⟨(R (R Z2777 u22 22) u38 38),Z6182,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z364,Z3762,(R Z7102 u44 44),Z364⟩,⟨Z1168,Z4920,Z1168,Z1168⟩,⟨Z2107,(R Z5713 u112 112),Z2107,Z2107⟩,⟨(R u58 Z2984 58),Z6410,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4032,(R Z7254 u116 116),(R u15 Z531 15)⟩,⟨Z1398,(R (R Z5111 u90 90) u112 112),Z1398,Z1398⟩,⟨Z2341,Z5918,Z2341,Z2341⟩,⟨Z3201,(R Z6559 u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,Z6754,(R u1 Z39 1)⟩,⟨Z715,Z4368,(R (R Z7649 u92 92) u116 116),Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5370 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),Z6088,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R Z6968 u116 116),(R u1 Z195 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4737 u90 90),(R Z7837 u116 116),(R (R Z886 u20 20) u22 22)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5535 u90 90) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2820 63),Z6212,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3814,(R Z7125 u116 116),(R u1 Z408 1)⟩,⟨Z1259,Z4953,Z1259,Z1259⟩,⟨Z2154,Z5763,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z6455 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z579,(R Z4106 u112 112),(R Z7333 u92 92),Z579⟩,⟨Z1471,Z5152,Z1471,Z1471⟩,⟨Z2367,Z5968,Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R Z6592 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R Z6819 u92 92),(R u65 Z71 65)⟩,⟨(R u15 Z736 15),Z4428,(R (R Z7680 u44 44) u92 92),(R u15 Z736 15)⟩,⟨Z1786,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1786,Z1786⟩,⟨Z2652,(R Z6122 u92 92),Z2652,Z2652⟩⟩,⟨⟨Z244,Z3666,(R Z7004 u44 44),Z244⟩,⟨(R u84 Z952 84),(R (R Z4789 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1975 102),(R (R Z5567 u90 90) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6246 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R (R Z7164 u44 44) u116 116),(R u65 Z450 65)⟩,⟨Z1294,Z4989,Z1294,Z1294⟩,⟨Z2229,(R Z5818 u106 106),Z2229,Z2229⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z6482 u92 92) u116 116),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4176 u112 112),(R Z7426 u92 92),(R Z615 u92 92)⟩,⟨Z1501,(R Z5189 u112 112),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6000,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6654 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,Z6842,(R u65 Z126 65)⟩,⟨(R u79 Z754 79),(R Z4538 u112 112),(R (R Z7724 u44 44) u116 116),(R u79 Z754 79)⟩,⟨Z1821,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2727 113),(R Z6150 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z300,Z3722,Z7049,Z300⟩,⟨(R Z1070 u86 86),Z4857,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2063 104),Z5607,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2932 49),Z6306,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z485,(R Z3918 u90 90),(R Z7228 u92 92),Z485⟩,⟨Z1343,(R (R Z5078 u22 22) u86 86),Z1343,Z1343⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5850 u106 106),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u127 Z3154 127),Z6534,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4271 u22 22) u86 86),(R (R Z7573 u44 44) u92 92),(R u79 Z656 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5330 u22 22) u86 86) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z6032,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R Z6683 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3299 127),Z6695,(R u1 Z5 1)⟩,⟨Z669,(R (R Z4276 u22 22) u86 86),(R Z7583 u44 44),Z669⟩,⟨Z1553,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z6040,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z139,Z3521,Z6852,Z139⟩,⟨(R u15 Z760 15),(R Z4576 u112 112),Z7733,(R u15 Z760 15)⟩,⟨Z1848,(R Z5420 u90 90),Z1848,Z1848⟩,⟨(R u113 Z2739 113),Z6156,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,Z7058,(R u15 Z320 15)⟩,⟨Z1129,(R (R Z4885 u106 106) u112 112),Z1129,Z1129⟩,⟨(R (R u104 Z2081 104) u112 112),Z5650,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2958 113),Z6328,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3980,(R Z7234 u92 92),(R (R Z508 u90 90) u106 106)⟩,⟨Z1381,(R (R (R Z5084 u22 22) u86 86) u112 112),Z1381,Z1381⟩,⟨Z2304,(R Z5859 u112 112),Z2304,Z2304⟩,⟨(R u127 Z3166 127),Z6540,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,Z6731,(R u65 Z27 65)⟩,⟨Z704,(R (R Z4308 u22 22) u86 86),(R Z7635 u92 92),Z704⟩,⟨(R u88 Z1647 88),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2542 49),Z6067,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3589,(R Z6905 u92 92),(R u84 Z177 84)⟩,⟨Z811,(R Z4696 u112 112),(R Z7771 u44 44),Z811⟩,⟨(R Z1896 u38 38),(R (R Z5517 u90 90) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),Z6192,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u88 Z382 88),Z3769,(R Z7110 u92 92),(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4941 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2131 u106 106),(R Z5733 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u58 Z2990 58),(R Z6432 u44 44),(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4059 u22 22) u86 86),(R Z7267 u44 44),(R u79 Z550 79)⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨Z2347,Z5938,Z2347,Z2347⟩,⟨Z3223,Z6570,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,Z6768,(R u1 Z44 1)⟩,⟨Z720,(R Z4384 u90 90),(R (R Z7657 u92 92) u116 116),Z720⟩,⟨Z1736,(R (R Z5376 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u49 Z2597 49),Z6096,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3637,(R (R Z6977 u44 44) u92 92),(R u1 Z212 1)⟩,⟨Z917,Z4750,Z917,Z917⟩,⟨(R u102 Z1960 102),(R Z5540 u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2841 127),Z6219,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3828,(R Z7132 u44 44),(R u1 Z421 1)⟩,⟨Z1280,(R Z4969 u90 90),Z1280,Z1280⟩,⟨Z2203,(R Z5773 u106 106),Z2203,Z2203⟩,⟨(R u127 Z3061 127),(R Z6464 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4127 u22 22) u86 86),(R Z7348 u44 44),(R Z591 u44 44)⟩,⟨Z1482,(R Z5168 u112 112),Z1482,Z1482⟩,⟨(R Z2374 u38 38),(R Z5982 u92 92),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3248 127),Z6608,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R Z6825 u92 92),(R u1 Z91 1)⟩,⟨(R u79 Z743 79),Z4468,(R Z7692 u44 44),(R u79 Z743 79)⟩,⟨Z1796,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1796,Z1796⟩,⟨Z2668,Z6131,Z2668,Z2668⟩⟩,⟨⟨(R Z269 u38 38),Z3684,(R (R Z7028 u44 44) u116 116),(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4796 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5576 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6263,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z465,Z3874,(R Z7185 u116 116),Z465⟩,⟨Z1299,(R Z5032 u112 112),Z1299,Z1299⟩,⟨Z2238,(R Z5832 u112 112),Z2238,Z2238⟩,⟨Z3124,Z6494,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4257 u22 22) u86 86) u90 90),Z7444,(R u15 Z620 15)⟩,⟨Z1510,(R (R Z5316 u22 22) u86 86),Z1510,Z1510⟩,⟨(R (R Z2476 u40 40) u44 44),Z6014,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3264,(R Z6664 u116 116),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,(R Z6703 u116 116),(R u1 Z11 1)⟩,⟨Z680,(R (R (R Z4285 u22 22) u86 86) u106 106),Z7589,Z680⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5341 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6051,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z154,Z3539,(R Z6878 u116 116),Z154⟩,⟨(R u15 Z764 15),Z4632,Z7739,(R u15 Z764 15)⟩,⟨(R u104 Z1855 104),(R Z5430 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2750,Z6162,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3745,Z7071,(R u79 Z341 79)⟩,⟨(R Z1154 u24 24),(R Z4899 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,Z5671,Z2089,Z2089⟩,⟨(R u58 Z2971 58),(R Z6338 u116 116),(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨Z512,(R Z3996 u90 90),Z7244,Z512⟩,⟨(R Z1388 u92 92),(R Z5088 u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2318,(R Z5870 u112 112),Z2318,Z2318⟩,⟨(R u58 Z3188 58),(R Z6550 u44 44),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z6738,(R u65 Z31 65)⟩,⟨Z708,Z4320,(R (R Z7640 u92 92) u116 116),Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5362 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6078,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨(R u84 Z183 84),Z3602,(R Z6914 u116 116),(R u84 Z183 84)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4716 u112 112),(R Z7791 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5521 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2796 102),Z6198,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u88 Z391 88),Z3793,(R (R Z7115 u92 92) u116 116),(R u88 Z391 88)⟩,⟨Z1235,(R (R Z4946 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2141,(R Z5737 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3023 63),(R Z6440 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4075,(R Z7283 u44 44),(R u79 Z557 79)⟩,⟨(R Z1420 u20 20),Z5136,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2352,Z5955,Z2352,Z2352⟩,⟨Z3227,(R Z6583 u44 44),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,(R Z6790 u116 116),(R u65 Z64 65)⟩,⟨(R u15 Z727 15),(R Z4404 u90 90),(R Z7665 u92 92),(R u15 Z727 15)⟩,⟨(R Z1762 u106 106),(R (R Z5380 u22 22) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2610 49),Z6106,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R Z6987 u44 44),(R u65 Z226 65)⟩,⟨Z937,(R Z4764 u112 112),Z937,Z937⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5547 u90 90) u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6223 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R Z7142 u116 116),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R Z4976 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2212 u44 44),Z5781,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,(R (R Z6474 u44 44) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z602,Z4140,(R Z7357 u44 44),Z602⟩,⟨Z1493,(R Z5175 u106 106),Z1493,Z1493⟩,⟨(R u102 Z2394 102),Z5990,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3252 127),Z6615,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,Z6830,(R u1 Z102 1)⟩,⟨(R u79 Z747 79),Z4492,(R Z7700 u44 44),(R u79 Z747 79)⟩,⟨Z1809,(R (R Z5407 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u49 Z2705 49),Z6136,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3701,Z7040,(R (R Z273 u22 22) u38 38)⟩,⟨Z1037,(R Z4815 u90 90),Z1037,Z1037⟩,⟨(R u104 Z2009 104),(R (R Z5583 u90 90) u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,(R Z6276 u44 44),Z2912,Z2912⟩⟩,⟨⟨Z475,Z3881,(R Z7215 u92 92),Z475⟩,⟨(R u58 Z1303 58),(R Z5053 u112 112),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2277,(R (R Z5843 u106 106) u112 112),Z2277,Z2277⟩,⟨(R u63 Z3137 63),Z6518,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4262 u22 22) u86 86),(R Z7465 u116 116),(R u15 Z631 15)⟩,⟨Z1519,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1519,Z1519⟩,⟨(R u49 Z2509 49),(R Z6019 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R Z6674 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,Z6718,(R u65 Z19 65)⟩,⟨Z689,(R (R Z4292 u22 22) u86 86),(R Z7602 u116 116),Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5346 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6056 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3553,(R Z6889 u92 92),(R Z164 u20 20)⟩,⟨(R u15 Z768 15),(R Z4656 u106 106),(R Z7754 u44 44),(R u15 Z768 15)⟩,⟨(R Z1868 u116 116),Z5454,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2774 u38 38),Z6171,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z349,Z3759,Z7097,Z349⟩,⟨(R u88 Z1161 88),Z4909,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2099,Z5709,Z2099,Z2099⟩,⟨(R u58 Z2979 58),(R Z6402 u92 92),(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R u15 Z519 15),Z4020,Z7251,(R u15 Z519 15)⟩,⟨Z1393,(R Z5105 u90 90),Z1393,Z1393⟩,⟨Z2328,Z5882,Z2328,Z2328⟩,⟨(R u58 Z3195 58),Z6555,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3394,Z6751,(R u1 Z36 1)⟩,⟨Z712,Z4348,(R Z7646 u92 92),Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5367 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6083 u44 44),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R u84 Z187 84),Z3616,Z6923,(R u84 Z187 84)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4732,(R Z7815 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5531 u90 90),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2811 63),Z6203,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3808,Z7120,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1248,(R (R Z4950 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2145,(R Z5749 u112 112),Z2145,Z2145⟩,⟨(R u63 Z3031 63),(R Z6452 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z573,(R Z4093 u106 106),(R Z7290 u116 116),Z573⟩,⟨Z1465,(R Z5144 u112 112),Z1465,Z1465⟩,⟨Z2360,Z5962,Z2360,Z2360⟩,⟨(R u63 Z3233 63),Z6588,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,Z6809,(R u65 Z68 65)⟩,⟨(R u15 Z732 15),(R Z4419 u90 90),(R Z7676 u92 92),(R u15 Z732 15)⟩,⟨Z1772,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2635 113),Z6118,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3661,Z6995,(R u65 Z237 65)⟩,⟨(R u84 Z949 84),(R (R Z4786 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1968 102),(R (R Z5562 u90 90) u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2860,Z6228,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z446 65),Z3849,(R Z7160 u116 116),(R u65 Z446 65)⟩,⟨Z1291,(R Z4984 u106 106),Z1291,Z1291⟩,⟨Z2219,Z5786,Z2219,Z2219⟩,⟨(R u58 Z3086 58),(R Z6478 u92 92),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4164 u106 106),(R Z7411 u92 92),(R Z612 u92 92)⟩,⟨Z1497,(R Z5183 u112 112),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5996,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6620 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,Z6835,(R u65 Z116 65)⟩,⟨(R u79 Z751 79),Z4524,Z7719,(R u79 Z751 79)⟩,⟨Z1815,(R (R Z5411 u22 22) u86 86),Z1815,Z1815⟩,⟨(R u49 Z2717 49),Z6146,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3718,Z7044,(R u102 Z288 102)⟩,⟨(R Z1046 u22 22),Z4836,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5604 u112 112),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2927 49),Z6288,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z482,Z3886,(R Z7222 u44 44),Z482⟩,⟨(R u58 Z1307 58),(R (R Z5075 u22 22) u86 86),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5847 u106 106) u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u127 Z3151 127),(R Z6524 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4268 u22 22) u86 86),(R Z7486 u116 116),(R u79 Z646 79)⟩,⟨Z1536,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2515 49),Z6024,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R (R Z6679 u44 44) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z6722,(R u65 Z23 65)⟩,⟨Z694,(R (R Z4302 u22 22) u86 86),(R Z7620 u116 116),Z694⟩,⟨Z1629,(R (R Z5351 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2537 113),Z6062,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z172,Z3578,(R Z6896 u44 44),Z172⟩,⟨(R u79 Z789 79),(R Z4672 u106 106),(R Z7759 u44 44),(R u79 Z789 79)⟩,⟨Z1891,(R Z5509 u90 90),Z1891,Z1891⟩,⟨(R (R Z2778 u22 22) u38 38),Z6184,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3763,(R Z7104 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1181,(R (R Z4937 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2108,Z5716,Z2108,Z2108⟩,⟨(R u58 Z2986 58),Z6414,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4036 u112 112),Z7255,(R u79 Z539 79)⟩,⟨Z1400,(R Z5114 u90 90),Z1400,Z1400⟩,⟨Z2342,Z5922,Z2342,Z2342⟩,⟨Z3212,(R Z6560 u116 116),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z6755,(R u1 Z40 1)⟩,⟨Z716,(R Z4372 u90 90),(R Z7650 u92 92),Z716⟩,⟨Z1712,(R (R Z5371 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2577 113),(R Z6090 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R Z6971 u92 92),(R u1 Z200 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4740,(R Z7840 u116 116),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1955 102),(R Z5536 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),(R Z6214 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3816,Z7126,(R u1 Z411 1)⟩,⟨Z1260,Z4955,Z1260,Z1260⟩,⟨(R u58 Z2155 58),(R Z5764 u112 112),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u127 Z3050 127),(R Z6456 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4108 u112 112),(R Z7335 u92 92),(R Z587 u44 44)⟩,⟨Z1478,(R Z5153 u112 112),Z1478,Z1478⟩,⟨(R Z2369 u38 38),Z5972,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3238 63),Z6594,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z87,Z3460,(R Z6820 u92 92),Z87⟩,⟨(R u15 Z737 15),Z4440,(R (R Z7682 u92 92) u116 116),(R u15 Z737 15)⟩,⟨Z1787,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1787,Z1787⟩,⟨Z2653,(R Z6123 u92 92),Z2653,Z2653⟩⟩,⟨⟨Z247,Z3668,Z7005,Z247⟩,⟨Z960,(R (R Z4791 u22 22) u86 86),Z960,Z960⟩,⟨Z1977,(R (R (R Z5568 u90 90) u106 106) u112 112),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6248 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3866,(R Z7167 u116 116),(R u65 Z452 65)⟩,⟨(R u58 Z1295 58),(R Z5008 u112 112),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2230,(R (R Z5819 u106 106) u112 112),Z2230,Z2230⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z6484 u92 92) u116 116),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R Z616 u92 92),Z4180,(R (R Z7429 u44 44) u92 92),(R Z616 u92 92)⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6008,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6655 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R Z6843 u44 44),(R u65 Z127 65)⟩,⟨(R u79 Z755 79),(R Z4540 u112 112),(R Z7725 u44 44),(R u79 Z755 79)⟩,⟨Z1822,(R (R Z5415 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u113 Z2731 113),(R Z6151 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3724,(R Z7050 u116 116),(R u15 Z308 15)⟩,⟨(R Z1071 u86 86),Z4858,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5632 u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2952 113),Z6310,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,Z3930,(R Z7229 u92 92),Z486⟩,⟨Z1356,(R (R Z5080 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2295,(R Z5851 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6535,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4272 u22 22) u86 86),(R Z7574 u92 92),(R u79 Z657 79)⟩,⟨(R Z1549 u90 90),(R (R (R Z5332 u22 22) u86 86) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2520 49),Z6034,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3292 127),(R Z6684 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3316 u112 112),Z6696,(R u1 Z6 1)⟩,⟨Z671,(R (R Z4282 u22 22) u86 86),Z7584,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6042,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z141,Z3524,Z6854,Z141⟩,⟨(R u15 Z761 15),Z4580,Z7735,(R u15 Z761 15)⟩,⟨(R u104 Z1849 104),(R Z5421 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2743 113),(R Z6158 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,Z7062,(R u79 Z328 79)⟩,⟨Z1141,(R Z4887 u106 106),Z1141,Z1141⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨(R Z2961 u122 122),(R Z6330 u44 44),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z3986 u22 22) u86 86),(R (R Z7235 u92 92) u116 116),(R (R Z509 u90 90) u106 106)⟩,⟨Z1382,(R (R Z5085 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2312,(R Z5864 u112 112),Z2312,Z2312⟩,⟨Z3177,Z6546,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,Z6735,(R u65 Z28 65)⟩,⟨Z705,(R (R Z4310 u22 22) u86 86),(R Z7637 u92 92),Z705⟩,⟨(R u88 Z1652 88),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6068,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩⟩,⟨⟨(R u84 Z179 84),Z3591,Z6907,(R u84 Z179 84)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4700,(R Z7782 u44 44),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5518 u90 90),Z1897,Z1897⟩,⟨Z2790,Z6194,Z2790,Z2790⟩⟩,⟨⟨(R u104 Z386 104),Z3771,(R Z7112 u92 92),(R u104 Z386 104)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4942 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2133 u106 106),(R (R Z5734 u106 106) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z2991 58),Z6434,(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4060 u22 22) u86 86),(R Z7269 u116 116),(R u79 Z551 79)⟩,⟨Z1410,Z5128,Z1410,Z1410⟩,⟨Z2348,(R Z5942 u116 116),Z2348,Z2348⟩,⟨(R Z3224 u122 122),Z6571,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R Z6781 u92 92),(R u1 Z45 1)⟩,⟨Z721,(R Z4392 u90 90),(R (R Z7662 u44 44) u92 92),Z721⟩,⟨(R Z1737 u38 38),(R (R Z5377 u22 22) u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),Z6102,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3639,(R Z6978 u92 92),(R u1 Z213 1)⟩,⟨Z934,(R (R Z4752 u22 22) u86 86),Z934,Z934⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5541 u90 90),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2846 127),Z6220,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3829,Z7133,(R u1 Z423 1)⟩,⟨(R Z1282 u90 90),(R (R Z4972 u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,Z5774,Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R Z6470 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z593,(R (R Z4128 u22 22) u86 86),Z7349,Z593⟩,⟨Z1483,(R Z5172 u106 106),Z1483,Z1483⟩,⟨(R u102 Z2382 102),(R Z5984 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),(R Z6610 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R (R Z6826 u92 92) u116 116),(R u1 Z92 1)⟩,⟨(R u79 Z744 79),Z4476,Z7693,(R u79 Z744 79)⟩,⟨Z1799,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1799,Z1799⟩,⟨(R Z2670 u20 20),Z6132,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3686,(R Z7031 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4797 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2004 104),(R (R Z5577 u90 90) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2900 88),Z6264,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z466,Z3875,(R Z7190 u92 92),Z466⟩,⟨Z1300,(R Z5040 u106 106),Z1300,Z1300⟩,⟨Z2240,(R Z5834 u112 112),Z2240,Z2240⟩,⟨(R u63 Z3127 63),Z6512,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4258 u22 22) u86 86) u90 90),(R Z7450 u116 116),(R u15 Z621 15)⟩,⟨Z1512,(R (R Z5317 u22 22) u86 86),Z1512,Z1512⟩,⟨(R Z2477 u44 44),Z6015,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),Z6666,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,(R Z6704 u116 116),(R u1 Z12 1)⟩,⟨Z682,(R (R (R Z4286 u22 22) u86 86) u106 106),Z7591,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5342 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6052,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z159,Z3540,(R Z6881 u116 116),Z159⟩,⟨(R u15 Z765 15),(R Z4636 u112 112),Z7742,(R u15 Z765 15)⟩,⟨(R u104 Z1857 104),Z5432,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2753,Z6163,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3746,Z7072,(R u79 Z343 79)⟩,⟨(R u88 Z1156 88),(R Z4900 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2093,(R Z5683 u112 112),Z2093,Z2093⟩,⟨(R u58 Z2972 58),(R Z6340 u116 116),(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R u15 Z513 15),Z4000,(R Z7245 u116 116),(R u15 Z513 15)⟩,⟨(R Z1389 u92 92),(R Z5102 u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2319,(R Z5871 u112 112),Z2319,Z2319⟩,⟨(R u58 Z3189 58),(R Z6551 u44 44),(R u58 Z3189 58),(R u58 Z3189 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,Z6739,(R u65 Z32 65)⟩,⟨Z709,Z4324,(R Z7641 u92 92),Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5363 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6079,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3613,Z6919,(R u84 Z184 84)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4720 u112 112),(R Z7794 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5522 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2801 u86 86),Z6199,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u104 Z392 104),Z3794,(R Z7116 u92 92),(R u104 Z392 104)⟩,⟨Z1236,(R (R Z4947 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u58 Z2142 58),Z5742,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u63 Z3024 63),Z6442,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z565,Z4076,(R (R Z7284 u44 44) u116 116),Z565⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨Z2354,Z5956,Z2354,Z2354⟩,⟨(R Z3228 u122 122),(R Z6584 u44 44),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R Z6806 u92 92),(R u65 Z65 65)⟩,⟨(R u15 Z728 15),(R (R Z4408 u90 90) u112 112),(R (R Z7673 u44 44) u92 92),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5381 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6108,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,(R Z6989 u116 116),(R u65 Z227 65)⟩,⟨(R Z940 u20 20),Z4767,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5548 u90 90),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6224 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,(R Z7149 u116 116),(R u65 Z437 65)⟩,⟨Z1287,(R Z4977 u90 90),Z1287,Z1287⟩,⟨(R Z2214 u44 44),(R Z5783 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u58 Z3073 58),(R (R Z6475 u44 44) u92 92),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨Z604,Z4144,(R Z7359 u116 116),Z604⟩,⟨Z1494,(R Z5176 u106 106),Z1494,Z1494⟩,⟨(R (R Z2397 u106 106) u112 112),Z5991,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3253 127),Z6616,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,Z6831,(R u1 Z103 1)⟩,⟨(R u79 Z748 79),Z4496,Z7701,(R u79 Z748 79)⟩,⟨Z1812,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1812,Z1812⟩,⟨(R u49 Z2706 49),Z6138,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3703,(R Z7041 u92 92),(R u102 Z277 102)⟩,⟨Z1038,(R (R Z4819 u90 90) u106 106),Z1038,Z1038⟩,⟨(R u104 Z2010 104),Z5598,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6280,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨Z478,Z3883,Z7216,Z478⟩,⟨(R u58 Z1304 58),Z5054,(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2278,(R Z5844 u106 106),Z2278,Z2278⟩,⟨(R u63 Z3138 63),Z6520,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4264 u22 22) u86 86),(R Z7476 u116 116),(R u15 Z633 15)⟩,⟨(R Z1526 u22 22),(R (R Z5324 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2510 49),(R Z6020 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R Z6675 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R Z6719 u92 92),(R u65 Z20 65)⟩,⟨Z690,(R (R Z4296 u22 22) u86 86),(R Z7607 u44 44),Z690⟩,⟨Z1606,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6058,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3559,Z6890,(R Z165 u20 20)⟩,⟨(R u79 Z785 79),(R (R Z4660 u106 106) u112 112),Z7755,(R u79 Z785 79)⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨(R Z2775 u22 22),Z6172,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z353,Z3760,Z7098,Z353⟩,⟨(R u88 Z1162 88),Z4910,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2102,(R Z5710 u106 106),Z2102,Z2102⟩,⟨(R u58 Z2981 58),(R Z6404 u92 92),(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4024 u106 106),(R Z7252 u44 44),(R u15 Z524 15)⟩,⟨Z1395,(R (R Z5108 u90 90) u106 106),Z1395,Z1395⟩,⟨Z2338,Z5886,Z2338,Z2338⟩,⟨(R u58 Z3196 58),Z6556,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R Z6752 u92 92),(R u1 Z37 1)⟩,⟨Z713,(R Z4356 u112 112),(R (R Z7647 u44 44) u92 92),Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5368 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6084 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z189,Z3617,(R Z6959 u92 92),Z189⟩,⟨Z864,Z4733,(R Z7833 u44 44),Z864⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5532 u90 90),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2814 63),Z6204,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3810,(R Z7123 u44 44),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1254,(R (R Z4951 u22 22) u86 86),Z1254,Z1254⟩,⟨(R u58 Z2146 58),Z5750,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u63 Z3037 63),(R Z6453 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z576,(R Z4096 u106 106),(R Z7320 u92 92),Z576⟩,⟨Z1467,Z5147,Z1467,Z1467⟩,⟨Z2361,Z5963,Z2361,Z2361⟩,⟨(R u63 Z3234 63),(R Z6590 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,(R Z6815 u116 116),(R u65 Z69 65)⟩,⟨(R u15 Z734 15),(R Z4420 u90 90),(R (R Z7678 u44 44) u92 92),(R u15 Z734 15)⟩,⟨Z1782,(R (R Z5395 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2636 113),Z6120,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3663,(R Z6996 u44 44),(R u65 Z238 65)⟩,⟨(R u84 Z950 84),(R (R Z4787 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1969 102),(R Z5565 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2870,Z6234,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z447 65),Z3854,Z7161,(R u65 Z447 65)⟩,⟨(R u58 Z1292 58),(R Z4987 u112 112),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2223,Z5788,Z2223,Z2223⟩,⟨(R Z3096 u44 44),(R Z6479 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z613,Z4168,(R Z7423 u92 92),Z613⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5998,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6623,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R Z6836 u116 116),(R u65 Z117 65)⟩,⟨(R u79 Z752 79),(R Z4528 u106 106),(R Z7720 u116 116),(R u79 Z752 79)⟩,⟨Z1817,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6147,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3719,Z7047,(R u102 Z291 102)⟩,⟨(R Z1048 u22 22),(R Z4852 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5605,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2929 49),(R Z6302 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z483,(R (R Z3910 u22 22) u86 86),Z7223,Z483⟩,⟨(R u58 Z1308 58),(R (R Z5076 u22 22) u86 86),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z5848 u106 106) u112 112),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3152 127),Z6526,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4269 u22 22) u86 86),(R Z7567 u92 92),(R u79 Z647 79)⟩,⟨Z1542,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1542,Z1542⟩,⟨(R u49 Z2516 49),Z6030,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3273 63),(R (R Z6680 u44 44) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z6725,(R u65 Z24 65)⟩,⟨Z695,(R (R Z4304 u22 22) u86 86),(R Z7623 u44 44),Z695⟩,⟨(R Z1630 u24 24),(R (R Z5352 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2538 113),Z6063,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3579,Z6897,(R u84 Z173 84)⟩,⟨(R u79 Z790 79),Z4676,(R (R Z7760 u44 44) u116 116),(R u79 Z790 79)⟩,⟨(R Z1892 u38 38),(R Z5510 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6186 u92 92),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3764,(R Z7107 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2125,(R Z5725 u106 106),Z2125,Z2125⟩,⟨(R u58 Z2987 58),Z6418,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R u79 Z543 79),Z4040,(R Z7260 u44 44),(R u79 Z543 79)⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨Z2343,Z5930,Z2343,Z2343⟩,⟨Z3213,Z6562,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z6760,(R u1 Z41 1)⟩,⟨Z717,(R Z4376 u90 90),(R Z7654 u92 92),Z717⟩,⟨(R Z1733 u38 38),(R (R Z5372 u22 22) u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2593 u116 116) u122 122),(R Z6091 u116 116),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R Z6972 u92 92),(R u1 Z201 1)⟩,⟨(R Z888 u20 20),Z4746,(R (R Z7843 u44 44) u116 116),(R Z888 u20 20)⟩,⟨(R u102 Z1957 102),(R Z5537 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2834 127),(R Z6215 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,Z7128,(R u1 Z414 1)⟩,⟨Z1273,Z4964,Z1273,Z1273⟩,⟨(R u58 Z2156 58),(R Z5769 u106 106),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3051 127),(R Z6458 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4112,(R Z7337 u92 92),(R Z588 u44 44)⟩,⟨Z1479,Z5156,Z1479,Z1479⟩,⟨(R Z2370 u38 38),Z5978,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3241 63),Z6595,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R Z6821 u92 92),Z88⟩,⟨(R u15 Z739 15),(R Z4444 u106 106),(R Z7683 u92 92),(R u15 Z739 15)⟩,⟨Z1788,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z1788,Z1788⟩,⟨Z2658,(R Z6124 u92 92),Z2658,Z2658⟩⟩,⟨⟨Z249,Z3670,(R Z7006 u116 116),Z249⟩,⟨Z969,(R (R (R Z4792 u22 22) u86 86) u106 106),Z969,Z969⟩,⟨Z1989,(R (R Z5569 u90 90) u106 106),Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u40 40),Z6250,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z455,Z3868,Z7168,Z455⟩,⟨Z1296,Z5009,Z1296,Z1296⟩,⟨Z2235,(R Z5821 u106 106),Z2235,Z2235⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z6486 u92 92),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z617 u92 92),Z4188,(R (R Z7431 u92 92) u116 116),(R Z617 u92 92)⟩,⟨Z1504,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6010 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6656 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,Z6844,(R u65 Z128 65)⟩,⟨(R u79 Z757 79),Z4544,(R Z7727 u116 116),(R u79 Z757 79)⟩,⟨Z1828,(R (R Z5416 u22 22) u86 86),Z1828,Z1828⟩,⟨(R u113 Z2732 113),(R Z6152 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3733,Z7055,(R u15 Z309 15)⟩,⟨(R Z1072 u86 86),(R Z4864 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z5634 u106 106) u112 112),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2953 113),Z6312,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z496,(R Z3946 u106 106),(R Z7230 u92 92),Z496⟩,⟨Z1364,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1364,Z1364⟩,⟨Z2300,(R Z5852 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6536,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4273 u22 22) u86 86),(R (R Z7575 u92 92) u116 116),(R u79 Z658 79)⟩,⟨(R Z1550 u86 86),(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2521 49),Z6035,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3294 127),(R Z6690 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38852 ok38852)
