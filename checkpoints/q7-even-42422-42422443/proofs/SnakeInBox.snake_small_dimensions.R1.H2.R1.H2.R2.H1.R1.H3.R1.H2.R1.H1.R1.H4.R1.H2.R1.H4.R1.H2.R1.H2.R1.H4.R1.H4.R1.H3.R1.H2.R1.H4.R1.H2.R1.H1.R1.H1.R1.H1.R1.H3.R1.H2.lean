import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 1098989367538040852) (lf 57349)) (node (lf 10847144907794660253702) (lf 702640711807500304) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59928551710733) (lf 123157785346106) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 945864779774967878) (lf 1957999) (lf 1957999))) (node (node (lf 10268778629) (lf 3359055) (lf 828760191998033970) (lf 10268778629)) (node (lf 11289920813158069854226) (lf 1245260) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 103367511432038939215151126) (lf 9150593972437638709312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724918087124272316468) (lf 828737101985120264) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805715085) (lf 3219847) (lf 9003056044246666379320) (lf 10805715085)) (node (lf 66524279119913) (lf 95667980976156) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353181) (lf 122604674023432) (lf 16980353181) (lf 16980353181)) (node (lf 8389615731) (lf 9003074032256896827400) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569869) (lf 12886237248) (lf 8560235117180634153034) (lf 51131384569869)) (node (lf 614467) (lf 819754091852234792) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1004411579695415334) (lf 16577798375) (lf 16577798375)) (node (lf 1958079) (lf 990868890010189836) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3260715) (lf 7231925408891845099558) (lf 1204363)) (node (lf 7046897705) (lf 113259361976336) (lf 7046897705) (lf 7046897705)) (node (lf 16040714443) (lf 16107044940) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 990902975072010314) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3342681) (lf 8560172053591711318066) (lf 13624369291)) (node (lf 33538661834773) (lf 1135006072345428020) (lf 33538661834773) (lf 33538661834773)) (node (lf 189124053827673) (lf 1135026961187029068) (lf 189124053827673) (lf 189124053827673)) (node (lf 16980549813) (lf 8117315064743311228936) (lf 16980549813) (lf 16980549813))) (node (node (lf 1243008891726479364) (lf 13087408144) (lf 945866977925742652) (lf 1243008891726479364)) (node (lf 1116994424628740248) (lf 8855247889082935050268) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 17248821469) (lf 1004410478438940684) (lf 17248821469) (lf 17248821469)) (node (lf 2072701) (lf 7231871351402665394188) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 16912769148) (lf 1062977062656868440) (lf 778273)) (node (lf 47834057990151) (lf 1008911876090232872) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040680) (lf 882803388063408178) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17249050817) (lf 1044926379994693652) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 1098969576328626214) (lf 9463472261)) (node (lf 1053937981793255562) (lf 7896134284241535614992) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131956429406352) (lf 131956428636256) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952557) (lf 120952655151192) (lf 17248952557) (lf 17248952557))) (node (node (lf 79174300680324) (lf 3162467) (lf 8707854092572713254962) (lf 79174300680324)) (node (lf 134152768102578) (lf 136349643374668) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003542139035) (lf 9150566962934502342742) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781975) (lf 828737104132898824) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 10939990092) (lf 1098999263142838332) (lf 14429642887)) (node (lf 35738222026805) (lf 1080949679992700956) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 1098955282677751820) (lf 1990887) (lf 1990887)) (node (lf 141304224719069) (lf 9002839847275296391180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826967) (lf 1008913531397734458) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 1080983764853276712) (lf 13356277897) (lf 13356277897)) (node (lf 7315742763) (lf 1044957721445335096) (lf 7315742763) (lf 7315742763)) (node (lf 3318163) (lf 1098976173398310932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 8707908129171172032550) (lf 13355835527)) (node (lf 12953444497) (lf 1080949682677350428) (lf 12953444497) (lf 12953444497)) (node (lf 16443482323) (lf 8855401025763917086774) (lf 16443482323) (lf 16443482323)) (node (lf 16577896691) (lf 1099008059235991647) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 3457393) (lf 882806687940509752) (lf 11745222795)) (node (lf 135801968418983) (lf 1117015863091724384) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 74773166194696) (lf 68725987057741) (lf 68725987057741)) (node (lf 113643749955258445145505848) (lf 8707745983091911983112) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361555) (lf 107212853313564) (lf 1044942872669519940) (lf 10537361555)) (node (lf 1581247) (lf 9298239962830412316700) (lf 1581247) (lf 1581247)) (node (lf 893029) (lf 122609640030228) (lf 893029) (lf 893029)) (node (lf 974959) (lf 8707745985290935238668) (lf 974959) (lf 974959))) (node (node (lf 15101075617) (lf 1117010368419266646) (lf 15101075617) (lf 15101075617)) (node (lf 99740291179273090748661770) (lf 105565196386356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 909834883244310596) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375377) (lf 120952453562388) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 90119) (lf 3227941) (lf 127550328864788) (lf 90119)) (node (lf 819750800901554310) (lf 810727101253877776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468941) (lf 12885524544) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 990900776048754758) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3490127) (lf 9002839868166017318962) (lf 2885787659)) (node (lf 133602945179827) (lf 15033630816) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 963883575726948428) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114419) (lf 909801896485748744) (lf 16712114419) (lf 16712114419))) (node (node (lf 1319057) (lf 3441021) (lf 945863679390810172) (lf 1319057)) (node (lf 106115288719541) (lf 105563585773596) (lf 106115288719541) (lf 106115288719541)) (node (lf 778331) (lf 1062924286098661384) (lf 778331) (lf 778331)) (node (lf 8255332411) (lf 76969840640012) (lf 8255332411) (lf 8255332411))) (node (node (lf 121506572230797) (lf 1597516) (lf 1062960569982320714) (lf 121506572230797)) (node (lf 1663171) (lf 963869282075574312) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015)) (node (lf 8658067569) (lf 8560280119092047478796) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7231952430489609371686) (lf 7158066364012550996100)) (node (lf 1400875) (lf 131951059927056) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 119860592590926) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242088) (lf 1062960569982378058) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559947) (lf 3490139) (lf 8560181060790966075442) (lf 15944059559947)) (node (lf 64324987412501) (lf 105563317436480) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978123) (lf 1117024657037197388) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147479) (lf 765686707470549000) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243022086335799300) (lf 981891930814890000) (lf 1062960569982206012) (lf 1243022086335799300)) (node (lf 33539064487979) (lf 8264979100320919928860) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 1004413776973873164) (lf 876645) (lf 876645)) (node (lf 68727329366077) (lf 8707610877302113878028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614215221262) (lf 1116999921649516590) (lf 9003056064037875679324) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 113254932774952) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803303) (lf 122607492595762) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248952545) (lf 93462515236884) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543577607) (lf 3277117) (lf 8560172046994641551398) (lf 1543577607)) (node (lf 25841409253391) (lf 8265123208911926280208) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026183699) (lf 138554572243056) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974505) (lf 129749620613208) (lf 1974505) (lf 1974505))) (node (node (lf 1171471) (lf 3309923) (lf 9003074055346641010738) (lf 1171471)) (node (lf 1499191) (lf 1008919576429985870) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 9150666042126304673878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 9002839845076273135624) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349897) (lf 117660831645782) (lf 7453376426261984362564) (lf 101715631349897)) (node (lf 68723570860085) (lf 8265069172313467502620) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 97862910623764) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975724) (lf 945832893065166860) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6509830173) (lf 119859854393420) (lf 6509830173) (lf 6509830173)) (node (lf 1908933) (lf 1135030259721961512) (lf 1908933) (lf 1908933)) (node (lf 16846266603) (lf 122608700391484) (lf 16846266603) (lf 16846266603)) (node (lf 3383707) (lf 909828284765110292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 9002812842170206535722) (lf 7305658333200028598407)) (node (lf 12886327440) (lf 98966247473192) (lf 12886327440) (lf 12886327440)) (node (lf 14765670596) (lf 9150449853951027707962) (lf 14765670596) (lf 14765670596)) (node (lf 16577880275) (lf 6567671468958578475016) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 3178869) (lf 891813887195267128) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 810733698323644444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861196) (lf 1004403881100640264) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 136905775456441) (lf 8560199052099731406856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 1008913529384468508) (lf 8707908145663846449220) (lf 12550627475)) (node (lf 1581121) (lf 12214255656) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 122610311200788) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 8117459182130410602508) (lf 2105591) (lf 2105591))) (node (node (lf 1466531) (lf 1135026965952036954) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 119858847760436) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429734148749317144652) (lf 107758515585092) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522833) (lf 891820483057057812) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1062970465587003412) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1008885487810969616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1062958370959122502) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 3277139) (lf 1044932977064640562) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 819754098428919860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 1135020364117164108) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028069) (lf 1098953083653881864) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 3383707) (lf 1062957271447273532) (lf 5570453523)) (node (lf 136902151184567) (lf 119857237147676) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 76972189450252) (lf 1827035) (lf 1827035)) (node (lf 16980599003) (lf 945832893064839180) (lf 16980599003) (lf 16980599003))) (node (node (lf 120957017759898) (lf 14362894422) (lf 9003056054142271029322) (lf 120957017759898)) (node (lf 1459208065340948484) (lf 100060658843688) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 9076870068535266164902) (lf 891806191083634730) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658034785) (lf 9003074034455920082956) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 73733) (lf 3309875) (lf 9002839861568947552294) (lf 73733)) (node (lf 1342130966965346314) (lf 7896071233846752313360) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1695889) (lf 138552290541646) (lf 1695889) (lf 1695889)) (node (lf 1657395039200723048) (lf 122609640079442) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42333143965709) (lf 3318163) (lf 945853784188928050) (lf 42333143965709)) (node (lf 7852204085) (lf 1080969473886650432) (lf 7852204085) (lf 7852204085)) (node (lf 104575551798932480008470554) (lf 8265105228598277226574) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986798647) (lf 7231925392399170682888) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 1335448) (lf 1062964968028782652) (lf 5838921751)) (node (lf 138001260109995) (lf 8265006121918684200988) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 122604942458892) (lf 942187) (lf 942187)) (node (lf 114852675792889672658419772) (lf 9002812825677532119052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564833) (lf 963877534721294388) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 136347495530536) (lf 15503843527) (lf 15503843527)) (node (lf 16175145189) (lf 1099000916571226162) (lf 16175145189) (lf 16175145189)) (node (lf 3162371) (lf 97860561813524) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 7748542329347709157414) (lf 4764917767)) (node (lf 11745452199) (lf 85772107841564) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 981883680853688372) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255348851) (lf 1044957723861254236) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301739535) (lf 3260777) (lf 101160975827000) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 1008923974476496982) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 9298276025712291807322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077753) (lf 945830694041911304) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101165338640520) (lf 131954482806896) (lf 909834882774548548) (lf 101165338640520)) (node (lf 68723839311901) (lf 8855401011470265925660) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 14965768212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609204256988) (lf 1062926485121630220) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10805813401) (lf 136352529055820) (lf 10805813401) (lf 10805813401)) (node (lf 127556637982856) (lf 98967723868206) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943787) (lf 14965997628) (lf 16040943787) (lf 16040943787)) (node (lf 3227913) (lf 1044936275599491092) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 828755795830571050) (lf 1188959098322862084)) (node (lf 131954281660560) (lf 123155503644712) (lf 131954281660560) (lf 131954281660560)) (node (lf 16376365252) (lf 981890277923455040) (lf 16376365252) (lf 16376365252)) (node (lf 16309182643) (lf 7453115184498247565320) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 3342709) (lf 945857082723811384) (lf 1224988445433233416)) (node (lf 35737953558581) (lf 85767007567900) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218715) (lf 1004410478170505224) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185273) (lf 8560235080896750436360) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698373275) (lf 1335336) (lf 8560199086184591867974) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 13825065000) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 129757338238996) (lf 15906676933) (lf 15906676933)) (node (lf 2056439) (lf 7748542315054057996300) (lf 2056439) (lf 2056439))) (node (node (lf 160535408967720) (lf 810731505474502672) (lf 160535408967720) (lf 160535408967720)) (node (lf 1053955576127045770) (lf 138550545711156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 1044942872669577284) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277077) (lf 1044942872669356052) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1099008059235991572) (lf 1597573)) (node (lf 31338833174537) (lf 98965710602256) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322848423038629232654) (lf 13825065036) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943791) (lf 945866978798223434) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 3490135) (lf 7453367409167124955186) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 963869286505037876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 1117010363385823308) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641205941) (lf 7231871349203642138632) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 3506559) (lf 990900775847247932) (lf 12013756563)) (node (lf 136901614280857) (lf 138548935098396) (lf 136901614280857) (lf 136901614280857)) (node (lf 12987084341976450695256) (lf 1004400582834143244) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846250203) (lf 1098955282677137420) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 16107462768) (lf 8707908153360427843666) (lf 270363)) (node (lf 1876165) (lf 1008908577555300392) (lf 1876165) (lf 1876165)) (node (lf 66527500738601) (lf 1098971775352168490) (lf 66527500738601) (lf 66527500738601)) (node (lf 8657838145) (lf 882796790993436692) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 91265371176998) (lf 4630618117)) (node (lf 129204361715851) (lf 963849490866470928) (lf 129204361715851) (lf 129204361715851)) (node (lf 1974497) (lf 138552827412566) (lf 1974497) (lf 1974497)) (node (lf 16175194345) (lf 1044957723190165586) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321394720907) (lf 3473761) (lf 990889780731117618) (lf 86321394720907)) (node (lf 64325524299797) (lf 117657945423948) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 9298140911126400680014) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130775) (lf 8707664918298619166728) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 107214464548916) (lf 129749620555836) (lf 14429659287)) (node (lf 1126004372998078634) (lf 927827290380402716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 1044912086343999500) (lf 1990885) (lf 1990885)) (node (lf 139105067245805) (lf 828739303156154380) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564827) (lf 963877534855512118) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 981902372551442472) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1004410481391730744) (lf 1925227) (lf 1925227)) (node (lf 3252619) (lf 97862440861716) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 1044926379995103270) (lf 10134560903)) (node (lf 16040452263) (lf 85772108136476) (lf 16040452263) (lf 16040452263)) (node (lf 16309248211) (lf 7600923349557583544374) (lf 16309248211) (lf 16309248211)) (node (lf 7986896947) (lf 1062977062656868447) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 3244397) (lf 1098979471933276216) (lf 5301985295)) (node (lf 101717107859607) (lf 1008926173499752538) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 122606687084582) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950943320) (lf 1062924286098374664) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3959660571) (lf 10940022812) (lf 9002920942854914785348) (lf 3959660571)) (node (lf 532543) (lf 9150566931048665137180) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 122608834625556) (lf 7047258181) (lf 7047258181)) (node (lf 1056863) (lf 7748515293456293724172) (lf 1056863) (lf 1056863))) (node (node (lf 10805780625) (lf 1135020368882270286) (lf 10805780625) (lf 10805780625)) (node (lf 43435877294091) (lf 136351119769646) (lf 43435877294091) (lf 43435877294091)) (node (lf 9224444023324234301610) (lf 134148203995196) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178765) (lf 108856349261844) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188972292932182020) (lf 3244363) (lf 8560172049193664806954) (lf 1188972292932182020)) (node (lf 30240126951443) (lf 12080840756) (lf 30240126951443) (lf 30240126951443)) (node (lf 48934106587159) (lf 1135012667535753280) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329415221) (lf 8707493781512778776584) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956877) (lf 3449251) (lf 1098979471933505592) (lf 9731956877)) (node (lf 66524816023607) (lf 1008892084880736284) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 1004413776705437704) (lf 139103053766813) (lf 139103053766813)) (node (lf 1121531563521933496) (lf 1098953083654438920) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888187405) (lf 12080930868) (lf 1098987168514900038) (lf 18143888187405)) (node (lf 1153027620231119008) (lf 16107044904) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 1004400584578973734) (lf 7047274567) (lf 7047274567)) (node (lf 2023663) (lf 8707773006888699510796) (lf 2023663) (lf 2023663))) (node (node (lf 1368103) (lf 1116976280136253456) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 131953610063926) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 1098986069003329604) (lf 131957302051044) (lf 131957302051044)) (node (lf 3490077) (lf 1044943972181000212) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 1044950569250865172) (lf 90117)) (node (lf 10847144912192706764806) (lf 8264843985735028801552) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59929625468997) (lf 131953878499386) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 1004418178912763974) (lf 7584211051) (lf 7584211051))) (node (node (lf 10268844169) (lf 3408207) (lf 7231952437086679138354) (lf 10268844169)) (node (lf 11289920815357093109778) (lf 13825671246) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103367511432038939215052822) (lf 9298167925027583557696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101522781798452) (lf 74770817384456) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10805715085) (lf 3375485) (lf 9003074058645175894072) (lf 10805715085)) (node (lf 66524816023593) (lf 98966515908636) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232520860) (lf 990866691188293640) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615707) (lf 747674506507747340) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127537679366701088780) (lf 13087801408) (lf 8707809069770579001418) (lf 85837127537679366701088780)) (node (lf 680003) (lf 837768490630152232) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1004413778718703654) (lf 15638257863) (lf 15638257863)) (node (lf 1827007) (lf 1044912086343942156) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1335435) (lf 3309867) (lf 8707664934791293583398) (lf 1335435)) (node (lf 7046766601) (lf 117657408552976) (lf 7046766601) (lf 7046766601)) (node (lf 13893197967) (lf 16643981388) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 1004423676739420234) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3359067) (lf 8707746006181656166450) (lf 13624500363)) (node (lf 64325524299827) (lf 864791194214334518) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 1080987063388209228) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 8560036922513145774088) (lf 16443547829) (lf 16443547829))) (node (node (lf 1243022086335799314) (lf 107212048007184) (lf 111056580591676) (lf 1243022086335799314)) (node (lf 1116998273120780440) (lf 7084369465202851627036) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101304993) (lf 891789698409218060) (lf 15101304993) (lf 15101304993)) (node (lf 68727732084845) (lf 7453232280287582666764) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 16913031292) (lf 1099005860212703320) (lf 221199)) (node (lf 56630687883271) (lf 1080969471201902632) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196222757368004648) (lf 1004410480989077554) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17249018097) (lf 1098969576328445972) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 7453367402570055188518) (lf 13221601413)) (node (lf 1053944578863022218) (lf 8265069165716397735952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 122610311200856) (lf 17248952557) (lf 17248952557))) (node (node (lf 85771571798154) (lf 3195235) (lf 9003001997752602951730) (lf 85771571798154)) (node (lf 134152768102578) (lf 138548666662988) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003407855819) (lf 9298140915524447191126) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781943) (lf 8117396129536604045320) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 13087473740) (lf 1062977062656868412) (lf 14429905047)) (node (lf 35738222026781) (lf 1116978477548535836) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 91265840758804) (lf 1892547) (lf 1892547)) (node (lf 141304224653533) (lf 882782497342455820) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627507527822) (lf 1116999922454822970) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1908935) (lf 1135026961187029032) (lf 1908935) (lf 1908935)) (node (lf 8255266891) (lf 1098979471933562936) (lf 8255266891) (lf 8255266891)) (node (lf 3326211) (lf 101159096746004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 9003056034351061729318) (lf 11208417415)) (node (lf 16174817455) (lf 1116978479696379932) (lf 16174817455) (lf 16174817455)) (node (lf 16443400389) (lf 9150593966940080570422) (lf 16443400389) (lf 16443400389)) (node (lf 16846332147) (lf 1099008066416705644) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 3482023) (lf 8117450199120411656248) (lf 13892706443)) (node (lf 135801968418967) (lf 1135030261601239136) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555702301) (lf 122604673466376) (lf 53332555702301) (lf 53332555702301)) (node (lf 113643749955257345633878072) (lf 8117459179931387346952) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361547) (lf 927848736091652124) (lf 1062957271447437380) (lf 10537361547)) (node (lf 1564859) (lf 9298275991627431346204) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 6376062996) (lf 7852564549) (lf 7852564549)) (node (lf 909407) (lf 9002893890470824935436) (lf 909407) (lf 909407))) (node (node (lf 8265006124671490523280) (lf 1135024766928781398) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 99740291233316286277107722) (lf 12080218164) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722662989) (lf 1004413780731969604) (lf 62129722662989) (lf 62129722662989)) (node (lf 3440913) (lf 127550328635412) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 129749620555796) (lf 155655)) (node (lf 1035927981531652258) (lf 864770297587630096) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249052438445024641036) (lf 113262583201856) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449927727) (lf 1004423676470984774) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 3539279) (lf 882803388063383602) (lf 5033271307)) (node (lf 102816485367955) (lf 16107372656) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164759) (lf 981897974504865868) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549875) (lf 990866690986377224) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 3506557) (lf 107758045659196) (lf 1204243)) (node (lf 101717107974297) (lf 10469605404) (lf 101717107974297) (lf 101717107974297)) (node (lf 778327) (lf 1062972116733624328) (lf 778327) (lf 778327)) (node (lf 8255135803) (lf 882782497342128140) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 13825761358) (lf 8560280153176907939914) (lf 121506840682637)) (node (lf 1728707) (lf 1008905279020367912) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1062972118746890278) (lf 16577781959) (lf 16577781959)) (node (lf 8658067553) (lf 8707854071681992327180) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3506479) (lf 828753596807315494) (lf 1089541)) (node (lf 1342104577880973322) (lf 136349106503696) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 8781650092016033906830) (lf 123159127523406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 1062972121162809418) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626571) (lf 3178845) (lf 9002902918560800620594) (lf 42332338626571)) (node (lf 4094107701) (lf 927847086555775040) (lf 4094107701) (lf 4094107701)) (node (lf 51133398212635) (lf 1135039055815114828) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 765686709349597192) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1116999919636250640) (lf 1098989367538040892) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 945832893937762316) (lf 942181) (lf 942181)) (node (lf 68727329235005) (lf 7231889365801174908940) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319067) (lf 1135014320159031342) (lf 9003074085033454960744) (lf 1319067)) (node (lf 12027736550504384708614) (lf 117653516156968) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 1004423675128807474) (lf 16175145191) (lf 16175145191)) (node (lf 17248952513) (lf 1044928579017981972) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3309885) (lf 8707745999584586399782) (lf 2617319431)) (node (lf 61026049810471) (lf 9150566924451595370512) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668972421186) (lf 138555109113976) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105585) (lf 129757338239064) (lf 2105585) (lf 2105585))) (node (node (lf 1140973579) (lf 3342691) (lf 882806686598266936) (lf 1140973579)) (node (lf 31339772796967) (lf 1117005967487074382) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 9298239994716249522262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440295513) (lf 882780298319200264) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 828750302635278472) (lf 119859854901338) (lf 7748524331441874059332) (lf 828750302635278472)) (node (lf 68723570860061) (lf 8855364982673246896156) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 122607492284436) (lf 1925283) (lf 1925283)) (node (lf 1153060609606975708) (lf 76971720015884) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 4362346513) (lf 123156241842252) (lf 4362346513) (lf 4362346513)) (node (lf 1613961) (lf 1117024657037197352) (lf 1613961) (lf 1613961)) (node (lf 15906726091) (lf 122608834625596) (lf 15906726091) (lf 15906726091)) (node (lf 3408135) (lf 945857082320945172) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1122313) (lf 3211591) (lf 828755793951522858) (lf 1122313)) (node (lf 16107700398) (lf 100065759117352) (lf 16107700398) (lf 16107700398)) (node (lf 16376365266) (lf 9298167921729048674362) (lf 16376365266) (lf 16376365266)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 3195253) (lf 909828285704781880) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 819740897712603164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406604316) (lf 74771019038728) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 141303956283625) (lf 8707773004689676255240) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111123) (lf 1080971123422527516) (lf 9003056050843736145988) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 12482723880) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 127550328922132) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 8560181039900245147660) (lf 2105583) (lf 2105583))) (node (node (lf 3557105669) (lf 1135030264486920288) (lf 3557105669) (lf 3557105669)) (node (lf 129207314768011) (lf 123157382692916) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314408012) (lf 122608700555332) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424531) (lf 909834881834975252) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1098999263142838292) (lf 1138821)) (node (lf 3825541159) (lf 1116971880478474256) (lf 3825541159) (lf 3825541159)) (node (lf 61028197556295) (lf 131954281152576) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 1062972120894373958) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 3293523) (lf 1062947375842558002) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 864790094702706740) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951382) (lf 981902372551442508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 6272640657369000624136) (lf 16980582645) (lf 16980582645))) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 1098986069003108412) (lf 82814444134824463330082835)) (node (lf 136901614297241) (lf 123155772080156) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 122604941901836) (lf 1827031) (lf 1827031)) (node (lf 16980598971) (lf 76971719688204) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084556) (lf 14631067738) (lf 9003074068540780544074) (lf 990879889489084556)) (node (lf 11953940561512599404548) (lf 1008906378532012072) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 93464864423978) (lf 1908841) (lf 1908841)) (node (lf 8658034753) (lf 801731996492808212) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 882796790993616934) (lf 4630585349)) (node (lf 10994736881380318601226) (lf 8043645186436697161744) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16175079631) (lf 123159664394326) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200706664) (lf 990907373118521426) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 8117513246216660074546) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 1116998270905679936) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 9150548944137946316878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 7305712368694143107080) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 1245251) (lf 1098993765584617532) (lf 10268893331)) (node (lf 138001260109979) (lf 8855301932278463594524) (lf 138001260109979) (lf 138001260109979)) (node (lf 13060808272824844976194) (lf 990868890211549196) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 114852675792889672658288700) (lf 828739301277106188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826977) (lf 1135006070465912884) (lf 1826977) (lf 1826977)) (node (lf 15503909063) (lf 138546787221544) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 101159298105400) (lf 16712016101) (lf 16712016101)) (node (lf 3187075) (lf 882803388063301652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 8560199068592405823526) (lf 4765048839)) (node (lf 11745452175) (lf 10470227996) (lf 11745452175) (lf 11745452175)) (node (lf 14698602707) (lf 1008905279020564532) (lf 14698602707) (lf 14698602707)) (node (lf 7852679251) (lf 1062970465587028060) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 3309929) (lf 990893079265771576) (lf 5301723147)) (node (lf 101717107957927) (lf 1080981568514555990) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 9298276029010826690656) (lf 1810525) (lf 1810525)) (node (lf 66528305946681) (lf 74772696760328) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 828750302635278472) (lf 136350381834360) (lf 8117477227315245695044) (lf 828750302635278472)) (node (lf 68723570810909) (lf 9298122869240100470812) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 107758515421204) (lf 1876069) (lf 1876069)) (node (lf 1056891) (lf 1098955282677465100) (lf 1056891) (lf 1056891))) (node (node (lf 10805813393) (lf 138551552344140) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 11677564974) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 122610311200828) (lf 16846250187) (lf 16846250187)) (node (lf 3260681) (lf 1062950674377408532) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061023700435124228) (lf 3342663) (lf 882798990016872490) (lf 9740061023700435124228)) (node (lf 16107700368) (lf 136349643374632) (lf 16107700368) (lf 16107700368)) (node (lf 1761367) (lf 1008911876090331200) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 630578720528236552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784716) (lf 3252619) (lf 990893079266000952) (lf 1224996691971784716)) (node (lf 31339772813353) (lf 927827290380107804) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890977949) (lf 891787499385962504) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284712) (lf 990866690986934280) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618171440365453450) (lf 548904) (lf 8707773038774536716358) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 14362001448) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 134153237331988) (lf 16443547845) (lf 16443547845)) (node (lf 2056431) (lf 909804096448970764) (lf 2056431) (lf 2056431))) (node (node (lf 160535408869380) (lf 963853892805378064) (lf 160535408869380) (lf 160535408869380)) (node (lf 1053962173196812426) (lf 105565330604086) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 1044957722250641476) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293461) (lf 1062957271447273492) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 765703200144965670) (lf 1138823)) (node (lf 57728185999399) (lf 102264245534736) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 14362001484) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 1004418179181199434) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3178841) (lf 7748515314347014651954) (lf 11476787339)) (node (lf 1482805) (lf 1008905282778824756) (lf 1482805) (lf 1482805)) (node (lf 1549304248956297302) (lf 1008926169741606988) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712114357) (lf 7305658325498614562824) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 3539327) (lf 1044943972181000252) (lf 14161240211)) (node (lf 136902151184537) (lf 783712102170083356) (lf 136902151184537) (lf 136902151184537)) (node (lf 106390194929471084095537184) (lf 828739303625916428) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846250171) (lf 6567788564747913576460) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 16107724912) (lf 9003056058540317540434) (lf 270359)) (node (lf 1613957) (lf 1135009369000722472) (lf 1613957) (lf 1613957)) (node (lf 66528037642281) (lf 1004403883919212594) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249050873) (lf 891803990382395412) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 172037) (lf 3211577) (lf 990883183661121574) (lf 172037)) (node (lf 129205167022219) (lf 981863889644388368) (lf 129205167022219) (lf 129205167022219)) (node (lf 1843345) (lf 123159932829786) (lf 1843345) (lf 1843345)) (node (lf 1974511) (lf 1062964968028889170) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720901) (lf 3490145) (lf 1044932977064869938) (lf 86321394720901)) (node (lf 7852171285) (lf 119856968712268) (lf 7852171285) (lf 7852171285)) (node (lf 121510733439131) (lf 9150593980134220103758) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130743) (lf 9002812823478508863496) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 107214598766646) (lf 134148203937852) (lf 12282159251)) (node (lf 1126004372998078618) (lf 963856087936237596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 1044957718492545036) (lf 1876163) (lf 1876163)) (node (lf 139105067245789) (lf 8117396131735627300876) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826971) (lf 1116999922186387510) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1080981565829988392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1004411580903374904) (lf 7449976939) (lf 7449976939)) (node (lf 3260675) (lf 990889780730806292) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1062940778773020710) (lf 11208302727)) (node (lf 96218744414351) (lf 963856092365504540) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 8265006136212335362102) (lf 14698569875) (lf 14698569875)) (node (lf 8255332435) (lf 1062977070374420584) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 3342701) (lf 7305793459875714990136) (lf 9731956875)) (node (lf 135802102669479) (lf 1117012564556841050) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 122607492390962) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643749955258445950943288) (lf 1098953083654209544) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 10469531676) (lf 8560235113882099269700) (lf 6107144219)) (node (lf 516155) (lf 9150593952646429409308) (lf 516155) (lf 516155)) (node (lf 860261) (lf 111057050353684) (lf 860261) (lf 860261)) (node (lf 1007735) (lf 882782498684698636) (lf 1007735) (lf 1007735))) (node (node (lf 12953329817) (lf 981902379597906006) (lf 12953329817) (lf 12953329817)) (node (lf 50032947060747) (lf 138550143057966) (lf 50032947060747) (lf 50032947060747)) (node (lf 1941613) (lf 134155384815676) (lf 1941613) (lf 1941613)) (node (lf 3244301) (lf 111055640952852) (lf 3244301) (lf 3244301)))) (node (node (node (lf 84122371432583) (lf 3260747) (lf 9002893906963499352106) (lf 84122371432583)) (node (lf 63225610018867) (lf 12215058486) (lf 63225610018867) (lf 63225610018867)) (node (lf 48934106488855) (lf 8855401031261475225664) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867061) (lf 9002641686692668473352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187983) (lf 3506553) (lf 8560280143281303289912) (lf 1187983)) (node (lf 66524279136297) (lf 1080949679992406044) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980386013) (lf 945830694914506760) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315186360) (lf 8560280116893024223240) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537050976269) (lf 12080144436) (lf 8560280150977884684358) (lf 33537050976269)) (node (lf 1597507) (lf 16643981352) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 1004403883113906214) (lf 7047274535) (lf 7047274535)) (node (lf 2023647) (lf 9002920912068589207564) (lf 2023647) (lf 2023647))) (node (node (lf 30239724216359) (lf 702640709391581200) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 136351656640566) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573168874) (lf 1099000917779185732) (lf 138554573168874) (lf 138554573168874)) (node (lf 3359007) (lf 1098987168514752532) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 1098993765584617492) (lf 155653)) (node (lf 100617059360903) (lf 9297861653864642740240) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458639373) (lf 136351925076026) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 108858027212870) (lf 7584211047) (lf 7584211047))) (node (node (lf 684626317392527492) (lf 3440975) (lf 828760193877082162) (lf 684626317392527492)) (node (lf 102816619602099) (lf 14362542166) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038389123694614) (lf 9150666030031676768320) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724936103172250566708) (lf 882780298318872584) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1187981) (lf 3391869) (lf 891820483057057852) (lf 1187981)) (node (lf 11511308765289750364200) (lf 100066027552796) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1826911) (lf 1004423672310235144) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 801717702841499660) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 1335372) (lf 990902974870650954) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 864790088797028392) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1004418176765280294) (lf 15638257831) (lf 15638257831)) (node (lf 9445859000902036996286) (lf 1062926485121859596) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3326251) (lf 9002812839971183280166) (lf 1597579)) (node (lf 57728185999369) (lf 119856431841296) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040714439) (lf 16912449612) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946281) (lf 1044946171204460618) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 9002893911361545863218) (lf 7453250302387237781643)) (node (lf 3557187605) (lf 100065759297590) (lf 3557187605) (lf 3557187605)) (node (lf 51133398278219) (lf 1117015860944044108) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298276040563618513076) (lf 8707610875103090622472) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1243022085866012676) (lf 927848735286345744) (lf 990902974870536252) (lf 1243022085866012676)) (node (lf 1116998273120764056) (lf 8855256896282189807644) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1153045214564941984) (lf 1004411577950584844) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889492573) (lf 747674509863337996) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 188431) (lf 107214061273134) (lf 1099008059235991640) (lf 188431)) (node (lf 12027736550504854511682) (lf 1116998268757737512) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044840) (lf 1004411580500721714) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 17249018081) (lf 801734195516096532) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 107761535877253) (lf 3522875) (lf 7748515307749944885286) (lf 107761535877253)) (node (lf 8633913991695749628042) (lf 8043744265628499492880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 138553498501216) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974509) (lf 127550328922200) (lf 1974509) (lf 1974509))) (node (node (lf 85771370446980) (lf 3228003) (lf 8707908135768241799218) (lf 85771370446980)) (node (lf 16376045746) (lf 963883580156198990) (lf 16376045746) (lf 16376045746)) (node (lf 120410684874907) (lf 8855446079352376918102) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 8560117987306438590472) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 113262785134670) (lf 1099005860212703292) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 1134992876326453276) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 122606686879764) (lf 1892515) (lf 1892515)) (node (lf 139104664527069) (lf 891789696731414540) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214830097) (lf 113262784528460) (lf 2214830097) (lf 2214830097)) (node (lf 1630345) (lf 1080987063388209192) (lf 1630345) (lf 1630345)) (node (lf 7181262891) (lf 1099000916973879352) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 882806686598234132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 9003074048749571244070) (lf 13355901063)) (node (lf 16174669969) (lf 1134992878205894684) (lf 16174669969) (lf 16174669969)) (node (lf 16443482309) (lf 9150666024534118629430) (lf 16443482309) (lf 16443482309)) (node (lf 16443662547) (lf 630578715964833800) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 3506545) (lf 8560172056890246201400) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 1117024659184746608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1004393985495842824) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775554793) (lf 7748542312855034740744) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 8560280149878373056580) (lf 12550643867)) (node (lf 1564855) (lf 11677319208) (lf 1564855) (lf 1564855)) (node (lf 958565) (lf 14965997588) (lf 958565) (lf 958565)) (node (lf 115457138689183988937637950) (lf 7453376395475658784780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1368227) (lf 1008926176385433690) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 113261777895476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 945863680263340100) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457297) (lf 129749620326420) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 134148203937812) (lf 155659)) (node (lf 1035923583015338118) (lf 79169937801232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153036) (lf 117660629778496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449731119) (lf 1044943972181205062) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 3162451) (lf 97862440943666) (lf 2885804043)) (node (lf 133603213615283) (lf 16644243576) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116066455) (lf 1008919572671742028) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 1044909887320129544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 3539325) (lf 990899676335603772) (lf 3422724115)) (node (lf 136901614297269) (lf 113260167282716) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 1098953083654496264) (lf 778319) (lf 778319)) (node (lf 16980599027) (lf 891789696731086860) (lf 16980599027) (lf 16980599027))) (node (node (lf 87971467575436) (lf 13826023502) (lf 8707854105766852788298) (lf 87971467575436)) (node (lf 1613893) (lf 1080962874132037672) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1099000915765919782) (lf 16577781927) (lf 16577781927)) (node (lf 8658067521) (lf 8707908114877520871436) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3162419) (lf 8560118003799113007142) (lf 872488965)) (node (lf 1342130966965370923) (lf 7084369458605781860368) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1843407) (lf 131955220676686) (lf 1843407) (lf 1843407)) (node (lf 1657386792662171752) (lf 1098989367538212938) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143932939) (lf 3277149) (lf 8560199075189475590194) (lf 42333143932939)) (node (lf 33538930286613) (lf 963875883574804544) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626072694859) (lf 1135043453861691468) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986896983) (lf 8560054936911655288840) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691175955) (lf 1135014318145765392) (lf 990907372917112892) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 864776895462899740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 1004418175020449804) (lf 876647) (lf 876647)) (node (lf 68726792364093) (lf 801717703512834060) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319063) (lf 878304193998700596) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 119852807847976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 1044957721042681906) (lf 16712016103) (lf 16712016103)) (node (lf 17248821441) (lf 1098971775351734292) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 9298140877041540218896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 864790089602433076) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1990771) (lf 134155384815704) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 3178857) (lf 891813885987225656) (lf 1140973575)) (node (lf 93694038668630720082395158) (lf 1135020365996589134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 8855446081551400173658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122649) (lf 891787497708158984) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 87971199107208) (lf 123156242301024) (lf 8707755023276515573828) (lf 87971199107208)) (node (lf 35738221977629) (lf 8043744272225569259548) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990851) (lf 101161445556244) (lf 1990851) (lf 1990851)) (node (lf 1153060609606910172) (lf 990868890009960460) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6509830161) (lf 123158389325900) (lf 6509830161) (lf 6509830161)) (node (lf 15637979273) (lf 1135039055815114792) (lf 15637979273) (lf 15637979273)) (node (lf 15906726059) (lf 111057050353724) (lf 15906726059) (lf 15906726059)) (node (lf 3178761) (lf 101160975794196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541129293831) (lf 3227975) (lf 7231952432688632627242) (lf 22541129293831)) (node (lf 16107552912) (lf 105563317338152) (lf 16107552912) (lf 16107552912)) (node (lf 16376283332) (lf 9298276008120105762874) (lf 16376283332) (lf 16376283332)) (node (lf 16846315731) (lf 630578718649188360) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 3277173) (lf 8117477220718175928376) (lf 1187857)) (node (lf 9076653868811560468630) (lf 837755296490520604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861148) (lf 122604673794056) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283577) (lf 9002920909869565952008) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627467) (lf 1116999920441557020) (lf 9003074065242245660740) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 12885426216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 127558314950676) (lf 15638241477) (lf 15638241477)) (node (lf 2105567) (lf 8707754992490189996044) (lf 2105567) (lf 2105567))) (node (node (lf 6778429481) (lf 1135043458626453624) (lf 6778429481) (lf 6778429481)) (node (lf 1053962173398212802) (lf 131953475846196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788191944845590604) (lf 990899676537126980) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3178773) (lf 945863679390810132) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1062977062656868372) (lf 1204357)) (node (lf 2751782921) (lf 1134986279256391696) (lf 2751782921) (lf 2751782921)) (node (lf 43435743043599) (lf 136352327729216) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 1098987168514957382) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 3342675) (lf 1098976173398392882) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 98966247669812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 1008923970718318668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028021) (lf 6789149491433807593480) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 3441023) (lf 909835981346619452) (lf 12013723795)) (node (lf 106115288703129) (lf 131951865233436) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827023) (lf 1004393985764278284) (lf 1827023) (lf 1827023)) (node (lf 16846315739) (lf 1044912086343385100) (lf 16846315739) (lf 16846315739))) (node (node (lf 120956816408716) (lf 15033720928) (lf 1044950569250914386) (lf 120956816408716)) (node (lf 1459221259480481796) (lf 864793387331960872) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642343) (lf 1004423674591936554) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657969249) (lf 828753594659684372) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 891803990382575654) (lf 1409392645)) (node (lf 102816082649227) (lf 8265006115321614434320) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101190289) (lf 131955757547606) (lf 15101190289) (lf 15101190289)) (node (lf 16175194349) (lf 1004423677276291154) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797105876965343236) (lf 3408225) (lf 8560235103986494619698) (lf 9887797105876965343236)) (node (lf 4094074901) (lf 1135012669415194688) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357895706) (lf 8265123242996786741326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130803) (lf 7748434226463977652232) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 1597592) (lf 120952453791804) (lf 10268893319)) (node (lf 138001260044443) (lf 9150449837458353291292) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1004423672578670604) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672121417788) (lf 7231952416195958210572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269911) (lf 1135014320561684532) (lf 1269911) (lf 1269911)) (node (lf 14430036103) (lf 1008919572671741992) (lf 14430036103) (lf 14430036103)) (node (lf 16712081641) (lf 122607895019576) (lf 16712081641) (lf 16712081641)) (node (lf 3195139) (lf 891810587452260372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79187223900077411688054791) (lf 3473729) (lf 945847187119161382) (lf 79187223900077411688054791)) (node (lf 16040452267) (lf 810733705034629148) (lf 16040452267) (lf 16040452267)) (node (lf 16309215443) (lf 1135006070465986612) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 1062972122370768988) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 3342697) (lf 1044936275599523896) (lf 3154239495)) (node (lf 101717107957911) (lf 1117010365533585494) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 9298276037806919712880) (lf 53332555817037) (lf 53332555817037)) (node (lf 70926621024345) (lf 990866690986704904) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 101165808427144) (lf 136352529318008) (lf 8560199085085080240196) (lf 101165808427144)) (node (lf 11658900736126696767540) (lf 8265123215508996046876) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7315726437) (lf 122608700391444) (lf 7315726437) (lf 7315726437)) (node (lf 1056887) (lf 7305793435686459179020) (lf 1056887) (lf 1056887))) (node (node (lf 12953329821) (lf 963883583041880142) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 113261375242286) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 127550328660028) (lf 16846250155) (lf 16846250155)) (node (lf 3293449) (lf 1098979471933243412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972292462395396) (lf 3162443) (lf 1044928579018129450) (lf 1188972292462395396)) (node (lf 1466419) (lf 138548666662952) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 1080969471202000960) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 8117197971152999383048) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784712) (lf 3375481) (lf 1044936275599753272) (lf 1224996691971784712)) (node (lf 66524279136309) (lf 963856087935942684) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 1004411577682149384) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360888) (lf 1044909887320686600) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 11678277678) (lf 1044943972181147718) (lf 1286173)) (node (lf 12953526433) (lf 14630469672) (lf 12953526433) (lf 12953526433)) (node (lf 1099008067021611204) (lf 134155384815636) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2056415) (lf 8117477196528920117260) (lf 2056415) (lf 2056415))) (node (node (lf 1315106070263562244) (lf 981868291314892816) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8634058124478159274122) (lf 12214435894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 1062957271447494724) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326229) (lf 1098986069003108372) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 8560054953404329705510) (lf 1204359)) (node (lf 57727112241161) (lf 105562780467216) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 14630469708) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 111057050468426) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 3211609) (lf 882803389405626418) (lf 13624270987)) (node (lf 3825639475) (lf 1080962876816883764) (lf 3825639475) (lf 3825639475)) (node (lf 189122443157590) (lf 1080983764853276748) (lf 189122443157590) (lf 189122443157590)) (node (lf 16980549861) (lf 7453232278088559411208) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 107212585435152) (lf 1062958370958917692) (lf 14161436819)) (node (lf 864792845495992472) (lf 810733699934355484) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12987084341976450695200) (lf 122604942229516) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846119099) (lf 6789149493632830849036) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 16644333688) (lf 1044956066809086040) (lf 270351)) (node (lf 1630279) (lf 105558217064488) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 105015306321970) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249050865) (lf 909818389160312852) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 1044926379994873894) (lf 4630683653)) (node (lf 837765199679471754) (lf 1008885487811264528) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1974417) (lf 131956025983066) (lf 1974417) (lf 1974417)) (node (lf 16175177961) (lf 1062972121699680338) (lf 16175177961) (lf 16175177961))) (node (node (lf 702640716170477700) (lf 3514795) (lf 1098976173398622258) (lf 702640716170477700)) (node (lf 134702591025331) (lf 123155503644748) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139083) (lf 9298167932724164952142) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880279) (lf 828737102253850632) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 107214867202106) (lf 1044956066809086012) (lf 14429642899)) (node (lf 1126004372998013082) (lf 981870486714155036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 1062926485121916940) (lf 1876131) (lf 1876131)) (node (lf 139105067180253) (lf 8560117989505461846028) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237135) (lf 107214866579514) (lf 1237135) (lf 1237135)) (node (lf 1630405) (lf 1135024762163740712) (lf 1630405) (lf 1630405)) (node (lf 8255283307) (lf 1004418177973239864) (lf 8255283307) (lf 8255283307)) (node (lf 3285391) (lf 1044932977064558612) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 1098969576328855590) (lf 13355786375)) (node (lf 131403384938639) (lf 981870490875019292) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 1116992771199696950) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 1099005860212703327) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 3285391) (lf 7453367412465659838520) (lf 9731956871)) (node (lf 135802102669463) (lf 1135026963066355802) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398229021) (lf 630578720997998600) (lf 51133398229021) (lf 51133398229021)) (node (lf 113643749955258445950812216) (lf 7453367386077380771848) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959644179) (lf 13087506460) (lf 8707809066472044118084) (lf 3959644179)) (node (lf 516151) (lf 9298167905236374257692) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 122609103093780) (lf 7852630117) (lf 7852630117)) (node (lf 1007727) (lf 8117450174931155845132) (lf 1007727) (lf 1007727))) (node (node (lf 15100813465) (lf 1008923977362178134) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233317385855918146) (lf 100067638165556) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930667) (lf 891820484734795844) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293453) (lf 115454224334868) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10268778631) (lf 3342667) (lf 1044928579018358826) (lf 10268778631)) (node (lf 63225878454323) (lf 12483493946) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426915254295) (lf 8265123235300205346880) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936103172250681444) (lf 747672307484491784) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731940489) (lf 3539321) (lf 8707854095871248138296) (lf 9731940489)) (node (lf 35737953542185) (lf 1116978477548240924) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304989) (lf 1004418174752014344) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410180968632) (lf 8707908112678497615880) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51129237020685) (lf 12215148598) (lf 8707908146763358076998) (lf 51129237020685)) (node (lf 565315) (lf 16912449576) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 122606687060006) (lf 6912794663) (lf 6912794663)) (node (lf 2023615) (lf 8560235083095773691916) (lf 2023615) (lf 2023615))) (node (node (lf 56628003266567) (lf 85771570872336) (lf 56628003266567) (lf 56628003266567)) (node (lf 59929625469003) (lf 105565599039546) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 909835982755938374) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408159) (lf 1044946171204288532) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 120952453791764) (lf 548869)) (node (lf 127005875364007) (lf 9664004112) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 138550948364346) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 122608834773062) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3457359) (lf 8707691962986127622194) (lf 1138699)) (node (lf 100617462112403) (lf 14630977626) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 9298276011418640646208) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 891787497707831304) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187977) (lf 3416479) (lf 909834881834975292) (lf 1187977)) (node (lf 11511308769138242388008) (lf 102265050841116) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 794719) (lf 1044909887320743944) (lf 794719) (lf 794719)) (node (lf 8255332443) (lf 828739301008375820) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280076) (lf 622659) (lf 1044946171204403274) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 98961147199528) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 122606687289382) (lf 16040911047) (lf 16040911047)) (node (lf 8658067577) (lf 1098955282677694476) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3359023) (lf 828753594928267302) (lf 1597587)) (node (lf 10920940896786378440712) (lf 123154966773776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16040714383) (lf 117661569302606) (lf 16040714383) (lf 16040714383)) (node (lf 70926084186217) (lf 1044957722653294666) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1155085) (lf 3473755) (lf 8117459203021131530290) (lf 1155085)) (node (lf 7852171315) (lf 1116992773347541046) (lf 7852171315) (lf 7852171315)) (node (lf 67626206978131) (lf 1135030259721961548) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023543) (lf 9002758780282980319240) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 963877532305375248) (lf 1044946171204288572) (lf 10182836931262867980292)) (node (lf 1531963) (lf 9150404801462079504412) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 909804096918732812) (lf 843877) (lf 843877)) (node (lf 68727329366109) (lf 8560036924712169029644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778255) (lf 963877534318641198) (lf 8707908158857985982556) (lf 778255)) (node (lf 12027664488512300269574) (lf 1135012667535654952) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860028456) (lf 1004418177570586674) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 17249018049) (lf 828755793682972692) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3178813) (lf 882796792335859750) (lf 1105927)) (node (lf 1433647) (lf 8265105194513416765456) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 136355548954736) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 127558314950744) (lf 17248952553) (lf 17248952553))) (node (node (lf 85771571798148) (lf 3260771) (lf 9003056040948131495986) (lf 85771571798148)) (node (lf 16376070325) (lf 981897978665713742) (lf 16376070325) (lf 16376070325)) (node (lf 138003407790235) (lf 9298167937122211463254) (lf 138003407790235) (lf 138003407790235)) (node (lf 9150697582724241866934) (lf 8707691939896383438856) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094462601) (lf 117658684162134) (lf 1099008059235991612) (lf 101715094462601)) (node (lf 33539064504349) (lf 7896134290838605381660) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 122606955347988) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131228) (lf 909804095509331980) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346525) (lf 117660831105100) (lf 4362346525) (lf 4362346525)) (node (lf 15637995657) (lf 1117015860944044072) (lf 15637995657) (lf 15637995657)) (node (lf 16040960235) (lf 107758515421244) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 891813885987192852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 7231925411090868355114) (lf 13356032135)) (node (lf 16174817425) (lf 1245224) (lf 16174817425) (lf 16174817425)) (node (lf 134155184259268) (lf 8265006138411358617658) (lf 134155184259268) (lf 134155184259268)) (node (lf 16443662515) (lf 6124949611188743929864) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 3539313) (lf 8707746009480191049784) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 10469310492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718491165) (lf 828737104602660872) (lf 68725718491165) (lf 68725718491165)) (node (lf 136905775554745) (lf 909801897425715208) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698127515) (lf 981891931620196380) (lf 8707854102468317904964) (lf 14698127515)) (node (lf 1564847) (lf 12080021544) (lf 1564847) (lf 1564847)) (node (lf 827461) (lf 120952655151124) (lf 827461) (lf 827461)) (node (lf 2105595) (lf 891789697939456012) (lf 2105595) (lf 2105595))) (node (node (lf 1400995) (lf 1117012567442522202) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 117659824472116) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 1004418178778546244) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490065) (lf 134148203708436) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 9518817189505810874372) (lf 3326245) (lf 1044956066809085972) (lf 9518817189505810874372)) (node (lf 1035927981061849222) (lf 963849490866176016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601103884) (lf 119859653066816) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194347) (lf 1044957722384859206) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885902347) (lf 3195219) (lf 990889780730888242) (lf 2885902347)) (node (lf 133603213631667) (lf 16912679036) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 1117005965339246668) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662517) (lf 1062924286098046984) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 3359103) (lf 1044942872669356092) (lf 5570207763)) (node (lf 106115288719513) (lf 117658213859356) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 1099000913752653832) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 909804095509004300) (lf 16980599019) (lf 16980599019))) (node (node (lf 990879889489084556) (lf 14362632278) (lf 8707908148962381332554) (lf 990879889489084556)) (node (lf 1459221259950268482) (lf 1135006070465789992) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 15503777959) (lf 882798991828877354) (lf 15503777959) (lf 15503777959)) (node (lf 8658034801) (lf 9003056020057410568204) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 8707691956389057855526) (lf 1409359877)) (node (lf 1342130966160039946) (lf 7896026197850478526480) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1974479) (lf 136353267253326) (lf 1974479) (lf 1974479)) (node (lf 1657395039200723052) (lf 115455096979538) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42332338626565) (lf 3293533) (lf 9002920932959310135346) (lf 42332338626565)) (node (lf 3825639445) (lf 1008911879848591424) (lf 3825639445) (lf 3825639445)) (node (lf 50033349713947) (lf 8043744299713359953998) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986896951) (lf 801715504489578504) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659591) (lf 107212853936156) (lf 1044950569250865212) (lf 5838659591)) (node (lf 102816351084699) (lf 7896071240443822080028) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 76972190007308) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419804) (lf 7231925394598193938444) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319055) (lf 107214463926324) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 123151745384488) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803301) (lf 1098983324385181746) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482761497348356702400) (lf 828760191729549332) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 891803991590617126) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 9298167898639304491024) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 963869282075770932) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986913395) (lf 1044956066809110620) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154255887) (lf 3211625) (lf 945857082320977976) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 981902376712224854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 9298167939321234718810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077785) (lf 909801896486076424) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 101165808427158) (lf 123158389784672) (lf 7748542345840383574084) (lf 101165808427158)) (node (lf 68723839311925) (lf 8265105201110486532124) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990819) (lf 122607894986772) (lf 1990819) (lf 1990819)) (node (lf 1139548161054703836) (lf 1044912086343712780) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6510092321) (lf 131954482479180) (lf 6510092321) (lf 6510092321)) (node (lf 1908873) (lf 1135043453861691432) (lf 1908873) (lf 1908873)) (node (lf 16040943819) (lf 122609640030268) (lf 16040943819) (lf 16040943819)) (node (lf 3211529) (lf 990893079265738772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541129293829) (lf 3260743) (lf 7453313361573549899818) (lf 22541129293829)) (node (lf 131954281660560) (lf 10201169960) (lf 131954281660560) (lf 131954281660560)) (node (lf 134155184259268) (lf 963875879145537600) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846315699) (lf 7231754255613330292744) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 3309941) (lf 8707773031077955321912) (lf 10035172900632860393480)) (node (lf 1515577) (lf 864776894657396764) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 882780300131205128) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238713) (lf 8117513223126915891208) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 909835982286176326) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 622632) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 129749620613140) (lf 16443613413) (lf 16443613413)) (node (lf 2105535) (lf 9002902897670079692812) (lf 2105535) (lf 2105535))) (node (node (lf 160532187643908) (lf 10201726992) (lf 160532187643908) (lf 160532187643908)) (node (lf 981897982089117834) (lf 136351522422836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314358860) (lf 1004423676336767044) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3195157) (lf 990899676335603732) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1099005860212703252) (lf 1335429)) (node (lf 7046766631) (lf 95667175669776) (lf 7046766631) (lf 7046766631)) (node (lf 12322920488879339946054) (lf 138551351017536) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943823) (lf 1099000917913403462) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 3424599) (lf 7305793456577180106802) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 927840489486008372) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 1080981565829988428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 747672308961034248) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 3473791) (lf 108857557303356) (lf 14161207443)) (node (lf 136902151184565) (lf 136349911810076) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 765688908842614796) (lf 1843297) (lf 1843297)) (node (lf 16846315707) (lf 1062926485121302540) (lf 16846315707) (lf 16846315707))) (node (node (lf 120957017759884) (lf 15033983072) (lf 8560280157574954451026) (lf 120957017759884)) (node (lf 11953940561512599404548) (lf 102259682132008) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454243881) (lf 1044928579018416170) (lf 62129454243881) (lf 62129454243881)) (node (lf 8657969217) (lf 91263491948564) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 106501) (lf 3506487) (lf 909818389160493094) (lf 106501)) (node (lf 129205167055019) (lf 9150449830861283524624) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174932113) (lf 136353804124246) (lf 16174932113) (lf 16174932113)) (node (lf 16175194349) (lf 1044950569250971730) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797112474035109892) (lf 3440993) (lf 9002956961756329164850) (lf 9887797112474035109892)) (node (lf 7852236853) (lf 113259898847308) (lf 7852236853) (lf 7852236853)) (node (lf 121510733439179) (lf 8855419053356566134862) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130791) (lf 8117369107938839773192) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 107214061895726) (lf 127550328864828) (lf 12282175639)) (node (lf 855786745484361882) (lf 9298023790048298139676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 1044912086343737356) (lf 1925349) (lf 1925349)) (node (lf 114852675792886373586534460) (lf 7453313345080875483148) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269903) (lf 107214598144054) (lf 1269903) (lf 1269903)) (node (lf 15503777927) (lf 1135020364117164072) (lf 15503777927) (lf 15503777927)) (node (lf 1117024664621465828) (lf 882806686598291512) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3219847) (lf 945853783786012692) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 990883183661350950) (lf 9597689991)) (node (lf 11745419407) (lf 864776900563173404) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 864791189114060854) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 1099000919389798492) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 3178861) (lf 1062950674377441336) (lf 5301723143)) (node (lf 135802102669491) (lf 1135024764043100246) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 14965792788) (lf 68725987057755) (lf 68725987057755)) (node (lf 66527500640313) (lf 1044909887320457224) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 138551552573564) (lf 8707773037675025088580) (lf 1269787)) (node (lf 11658900736126696718364) (lf 8855419025868775440412) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7852597349) (lf 108858027065364) (lf 7852597349) (lf 7852597349)) (node (lf 1056879) (lf 7453367388276404027404) (lf 1056879) (lf 1056879))) (node (node (lf 15100813469) (lf 1117005970372755534) (lf 15100813469) (lf 15100813469)) (node (lf 58829174317131) (lf 123156980039726) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772246187) (lf 127558314950716) (lf 15772246187) (lf 15772246187)) (node (lf 3326217) (lf 107756703416340) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972292932182022) (lf 3195211) (lf 1062942977796046890) (lf 1188972292932182022)) (node (lf 32439284441139) (lf 11678187566) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426915254355) (lf 1116998268757835840) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528306159669) (lf 8559919828922833928200) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1224996691971768328) (lf 3424633) (lf 1062950674377670712) (lf 1224996691971768328)) (node (lf 35737953558569) (lf 981870486713860124) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853149) (lf 909801897895477256) (lf 14832853149) (lf 14832853149)) (node (lf 1153058410315284664) (lf 1062924286098604040) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069845) (lf 13087653934) (lf 1062958370959065158) (lf 51129237069845)) (node (lf 17248559289) (lf 15033172008) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 1004396186532397094) (lf 1892455) (lf 1892455)) (node (lf 2056383) (lf 8560199054298754662412) (lf 2056383) (lf 2056383))) (node (node (lf 160535408967684) (lf 1008889889079164944) (lf 160535408967684) (lf 160535408967684)) (node (lf 51132458688581) (lf 123157516910646) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 1062972120760156228) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391773) (lf 990900775847247892) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 801731997163995174) (lf 1597575)) (node (lf 3825541129) (lf 9664299024) (lf 3825541129) (lf 3825541129)) (node (lf 13893198023) (lf 15033172044) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 122609103208522) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3277145) (lf 8117450195821876772914) (lf 11476885643)) (node (lf 4094074931) (lf 1116991673835913268) (lf 4094074931) (lf 4094074931)) (node (lf 189124053770326) (lf 1117012562409111628) (lf 189124053770326) (lf 189124053770326)) (node (lf 139104664461493) (lf 747672310840082440) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 945853788618670227) (lf 10939924496) (lf 1098987168514752572) (lf 945853788618670227)) (node (lf 1116998273120780468) (lf 8043591149838238384156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450662432) (lf 882782499154460684) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9298289549712696230074) (lf 747674507984289804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 516129) (lf 16644595832) (lf 1062970465587003480) (lf 516129)) (node (lf 56630687948871) (lf 963875879145439272) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487820840) (lf 122607492366386) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 17249050849) (lf 91265370996756) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 565253) (lf 3359035) (lf 1062940778772791334) (lf 565253)) (node (lf 1053944579064422562) (lf 1134986279256686608) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079569) (lf 138553095848026) (lf 16175079569) (lf 16175079569)) (node (lf 16175177961) (lf 1099000918718709842) (lf 16175177961) (lf 16175177961))) (node (node (lf 702640716170477700) (lf 3539297) (lf 8560280139982768406578) (lf 702640716170477700)) (node (lf 12349513906) (lf 131951596798028) (lf 12349513906) (lf 12349513906)) (node (lf 121510733373595) (lf 8265123247394833252438) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880247) (lf 7231952413996934955016) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 107215269855296) (lf 1062970465587003452) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1008892084881031196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1062972117002059788) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 8707691942095406694412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564823) (lf 963877535123947578) (lf 1564823) (lf 1564823)) (node (lf 15637995717) (lf 1008926169741606952) (lf 15637995717) (lf 15637995717)) (node (lf 7315742795) (lf 1004423675531460664) (lf 7315742795) (lf 7315742795)) (node (lf 3293443) (lf 1062947375842476052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 8560280133385698639910) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1008892088639291420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832787653) (lf 8265069186607118663734) (lf 14832787653) (lf 14832787653)) (node (lf 7718199347) (lf 1099005867393450088) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 3375473) (lf 7748515317645549535288) (lf 11745239183)) (node (lf 100617327796375) (lf 1080987066072694880) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1004379691844468744) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643491687329514818043960) (lf 8560172030501967134728) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107389979) (lf 878300893853155356) (lf 990899676335767620) (lf 6107389979)) (node (lf 516143) (lf 9150666010240467468316) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 115455096930324) (lf 7315693637) (lf 7315693637)) (node (lf 1007679) (lf 8560172032700990390284) (lf 1007679) (lf 1007679))) (node (node (lf 12953329809) (lf 1080981571400237142) (lf 12953329809) (lf 12953329809)) (node (lf 99739700883462732043010058) (lf 102266661453876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722712141) (lf 1004411581708681284) (lf 62129722712141) (lf 62129722712141)) (node (lf 3326221) (lf 5906071572) (lf 3326221) (lf 3326221)))) (node (node (node (lf 84122371432581) (lf 3391821) (lf 8560280135584721895466) (lf 84122371432581)) (node (lf 63225878437907) (lf 12886147136) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426780905495) (lf 9298140903429819285568) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936103172250681396) (lf 801715503818244104) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731940489) (lf 3187075) (lf 8707908139066776682552) (lf 9731940489)) (node (lf 66524816023605) (lf 1134992876326158364) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218653) (lf 74773166751752) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 9003056017858387312648) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 12483584058) (lf 9003056051943247773766) (lf 51131384569877)) (node (lf 581699) (lf 810743593928343592) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1004410480183771174) (lf 16040927463) (lf 16040927463)) (node (lf 1958111) (lf 8707809035685718540300) (lf 1958111) (lf 1958111))) (node (node (lf 10847144912193109426215) (lf 7084252365015470014480) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 51132458688525) (lf 12482871354) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168868) (lf 1004413780866187334) (lf 138554573168868) (lf 138554573168868)) (node (lf 3473695) (lf 1062960569982205972) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p37041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bea959c7890e654ac609c8492a2cf0ffc1fd9166a55f00e41cb52ad835606d40a652ab812208c21cbc55f072d4826203855f0b820df40448039241121964588864a55306ac0da8152a54f043c01d82bb23fa4a968fa81248fe722c43f952a383d204d408a820f0a820a52950c8670feb21343fa529f8a7e150438f47c98b1e1f22462c5690b0a49a240fc7770ee61dc410382ed037a097a40ac3610f5a07841bc47e58f421d320abc1cd0f2a141c304835f019e0c9c45988b91222238c3fd8827121e1f94470929d049e03cc07a862f0c6208a42bd804b011200b42e085550462208c40f88b111e61efc4628815001e14cc101812d0d5e06a43b281570dfe0cf294ec60906be033c126529b8f1a0dba94cc5070f2a147294bc55d006248a294ac5610b820224918822f2527477c40252918caa04340928281251f20b43f6528da4d21e6c3c2528b870e145428983baa5131ba43788784a50f097c04e80e907e14a16048822e905b23fc4165283983e17946225281843e085481441558aca15848b6415182a206b40aa527f823a1172167c35d059d49f63de885ea4970d64925439380660e4a93dc38700c203a41dd420d83ca019c12c820ca4f30b4c3e4527781320fba93ac16702c60fba939c911104d060e283851d030649c645a926f920e1fda936c6ab249149ae8f38880a4d31c3c3868550818f136460e40c38186004c063526783ca0832932c09907e11f260f287c8a4c7174c1f883ed00461c542a852618ad61bbc2db525f834603ca92ec15b0969496e3048630a4b318240fd824ea4af02641f952558e2a116426652538ad2172c2fc52518a0e073c925851d249f215c45dc8bd117549361ae82f72497073c1b9524986ba07ec304824f034a0b42923c13703b60c3c0a952458e16057c195524386c61c6c920c60f0f0948fe28784fd0a4948f628883630e3a1e1291dc5ad0de548d6349874a832f19c408e8294832b06540d58196a45714cc91a85eca443043409352138ab607d2908c57d00a60eaa906c1f30f9f01cc3e0c8070f7b24043e747b38aa61ecc87a856d0ad6438487c803f2456434440687c110ca202c3de88ed0f6643d42b690e106fa00fc2a983970f6643d42b590f90ada43842b490f70aa614ec29b83f92426100c87590f307e6485425b865321e1482e02080ff017d481608280c08f670e649068ec121c200c43d990eb0702154c910920d1d82088c018920521f2154c90547b981da09b237ec7130f091be637e87690df11ece3dc853b0a6e1ecc1bf90e9083e0fc2434c79d0e8d1ece3dc920d1d82154c29d853704460fc40f988050f6621a49085239a43220223dcd20d1d82154c04c8f39005a1ee4870837d072a483476080991e7200b42a988650f82203446cc22303e51ee69068ec101323ce401680a320e2481487c85530ae243dc11185c103e6201440487b30f72230446c923921e6117c87883830ca614cc2bc83bd21d148e639384090bd948de8f1885ca44320343e088650729483691b90f72442481487c855321a248a440687c110ca48dc87b857121c20df4910920c871f0df41c752378bb648142c983cb0ae948d646b88ff118148ce3938682a46300dc0fb522f8b7e17a2916cf3907f643aa90bc041242d48ae8689229856e07da913c37d072d48962e085e8a44707440a752218ae200fc870521f81fa47ba90ec3930bda486e430921991e62362905d20b03e9485e07e80c0a42b0adc907c7290d054816907857321c200fc2a981f71f9a0ad4868481ba40a206a909c3f9080e43ac04c8f38a423104420f90e90af201341d4520f901a1f04432857321c200fc1be920d8aa60e52905c2b721a14826118881b0f6621741cb52078d8a050c174487590ea481647f885ca407158c01e8396a40319bc38e8296a3ff043c09351fd8aca0aec0fb51fb8d8a050c24951f98706194c0878450a3ef049c8fac80b0fe323743f847fd8352229448387fca3e71b94375878491eb20cc48888f4a3e31c4426651ef812e02f28e9c38923a517be2c282d900c6083a2f5c5ef0a5217aa8f6c5bf07fa17b28e9c5d701460fc240bc71b06711d4604b825104811d3e28a861f0855001e3a787670ea1000e003800323a51f163e2881690e322c443851eb84a209b28f4c7650c62243c8f3c91111bd479647f8874a3c71ecc43451e190d223fc46651df91fe206a43bc86b10ed477600191db8b8208ba8ecc139038522463de8890a3af001c00088cf8af20ea23dbc7b7119d47562d1852f0cf920be3de882e90d71edc43551d38b7e0f828e8c87511fe235a8e7c7890c61204e40989011039204647f8810a39b23cc40f51cb81ee472645c91c791c61f922ffc13d028200a22fdc5ff0a6e17ea8e2c13f027600a28e1c135026600a23e4c067041d0dc61ac83708f8f18243ca8509019e073428e88b311721f243e388a30fca238425a80f3080218ba8e0d1c123860bd455151c39566470617f82f1154d46fe0d681b5032546f68de90e307f643b28dec3ff080a43728ddc16302ce0fca8dcd1b921de101c86e51b988020fec87351b7880e441a8dad1b51ea2101489f51b5880e100c7a651b3a36a46cc158829d212946d615591b4a36746cc8dac2b7053e42228d9d081054e43628d8c05f00c6070a1c8c37d072146be018803b006e39928d6c1cf06dd) (ReplayFast.packedGroup 6 0x47523e3c4d50f8d49060f2932aa4770794971523583ca4b5a0c1c1c9030548ce1c49286a4530bec93652158aba48ca8fec565242947061ac9250a35b143c982516786ce4bfa48dc40122cd246620392ae922f00cc8e049158e1e4902489c35f2585244697a92d8921f04dc95148c583ca2312483c35925350e5e1be839687270df41c949058b8a4a12480c50924b9233e1bf88ce91ff00ec8fe48f98aca48a2479c7992499238e1c49262917b1adc91d48b18f3648d23a8c1e70ea10dce1ac8372849b0d7c12643e587020f9228ec5070a390e961bf83a487570dfc1d542d186ba0b42127c35f049d0f861c083e0859b0d7416648a986b246b21b7c35906dd0db61ac836c86d70d641b5485b807a0e42227c383089d0e9e1bf83a687530dfc1d443ad86fe0eb2225c383089511361c1844c8963142425844b58a1212d220dc50d08351f2e42d87ca90b3216c42c484590b6211241cc85b10711fa642d87e8835322f40d447f9917a1fe2444c8bd1111213645e88a88fcf22f43f3400f909a003a407c84d101d1f7e42687de8faf21343eb47bf91621efa457c8b1115d1f7645887dc912722c444948e191c62382443c8e3110d20a64718828822723e4089489791f2225a476c9071209229648388a490ff241c43f4841920e2102460c91111811f0e48887c29147244445148819222220241fc911107d20ce488883291bb237447648ad91ba22b244fc8dd113d212646e8848907b237441e487991e621e23edc8f30fb52276480889c9077240441d480191fe20023d8c8ff0f61223647f888c8ecb245c3b248cb92361d92464c9130ec9231e48c8764918724543b248c1921e1d92299c8c70a65200e46185329003230429947ff919614ca3fdc8c90a6506a640081a88fd71ffc0d447cb900606a23e1c7fb0351044e3f5811280ab1f2c02a400f8f86003a3dfc7bf001d1eee3dd800e8f6b1ed400747b18f62003a3fbc1c90a0e147445a89070fee05640c289050e0a1ccc4598911107e0aa419553338aba48a2195c35b06550cb61ad832c8967142425944818a161202242c50b0909120e28584828833143420c44178a1a105a20ec50d08390f7e1c083de87c70e041f143dd87020f72228c38308a1146e283851a8a33141c28c531783ce4c5a988c51126214c1e0e79306a6030d8c98051f18a2247c2965c36125954b7628792dca5a3079496852b18a264ac2966c36325994cc618a91e6a4f3163c93c532f839a4a62925c79924954aae2e292aaa4eb0e2493a5277871249da93fc67124fd495e1c49256a4070df4901532d8ac248c291fc1d7247d48060f49200a48b0d6c922526587124992908c37f242149562889254902f0d8c40b425f86ce097a215c515085508f60f3823c8483079c120423f83ce08fa264c51109910fd61c483f487df0e241f743ed87120fb2173c36505cd0bae1b282ea85db0d94176433f86c60cfa19cc36306710cde1b18336841f0794107420b83ca082a108c1e50421090e0f38242852307a4148429583d20a5222ec38b08b908260f28208892f144c24b44958a261252249c51309250b961b282e485d30d94174429983d20a62149c1e905250a5e0f48296848b079c12243bb870e0eea1f8c38907e10fce1c483f2891f144c24744918a2612421bcc36106f11496287852489a3144426844cd8a221332265c5110995133e28884cea3770e248dd530d870e4c32984c31326114afe0f392bea3f7144c8fd419783d2065a903c365240d17be0f285eea6571f24107858507a108362c7820ca65300f41ca5327a5420e52992c10f25d14c8e2b585b726431504352481991f22062971c13925c6053244cc8bd113120d647c8834a63f017c0e1531d82ca063298dc681072a21944775319821a4ba298bc2530136090298ac7f311dd4c4e2f885f30aa14c460b791f0a61f016c03383d084bb1e1412e81c2a61b019c2c783baa61707a4389870d0531039607280e100510e561be8394a6130d9435d813705d14c1e28387990a354c1627d8524a60704e497253018e260ce297fc2370671147e283851ea5fb3e7c81c817b1e494bee308860f0aa14be61b2813705c94bde45b88f791f223da97ad2f514da0be453552f585f60c0c55152f39dae39dc0bd8e8ca5df4bbc979817f03023992979ce8b02f639d2978c5850b6d4bbe7418e6d02fa3b52976c2590c7209aa7bdc3f9080e3dea975c7690ee21d1a974c37d007a04949508394a5cf0e2c1c2846ca5bf4b7c58b52e58a261b041d98494a5c7144c3e492d10d821252970c3d1083e0eea96fcc150686301219dc36306754b760ee8524a5b717040448533045e232c412c84d10494b665538a7305ee2aca96bd2cf25a14b5600e8084a5a70a64014823502da0cf2968c05b041d4b3e2c685890f09052e0e8814aa59b1c4c19d52418f3a4902965c7a106f14b262bc804d0b464b1e03a92c591a61f5645887d4a4b307942c2820aa3cf0d840ed8378904f033c1ae86090f2a496431891e7104d4b0e067824e867b0d8c19e52c186c61c4c19e52bf8bae028c12152bd8ab2168a95dc08904554ae630e86190aa14ade23a849e9f1702241184f7987a210941dd4f759eea3de47ae83f91f153de67ba8f7907ee3d828e0c55907293de61fe8f759ef23dd42018f56953f470454f8a9105f22a4a95ac7710ece)) (q (ReplayFast.packedGroup 6 0x219aa5fc08b101a1f7405b54bd883e474aa5dc55b297300fc9eb81f6a96f15e41d254b5896e495aa59c0910b8a0f8aa58c63f0bf552be95281f6a95b1b3c34054ab86962ff2a54c11d0ce20a62a53c5cb0be95296a4c80b4a92b0d8c1b39494a73b0d8c1b3939ca9474c5409254a18cce0a4aa4fc089016d5276194949b8b823e2aa4cc7db1011525e3678beea92b025c11e5493824a47d490954918af201341d5548f8076523609291f503e94af62bc92bca91700fca2354898cbe0444227548791ba202aa42c36706c2520e134843d04d55206a3c831ea8ff1a04478947d901e07daa3dca6905ee2a4aa3cc76f0efa1bcaa3bc36506ce51d602d8208a8e718243175471869e241aa37c35b0e0a2302a36c79703964e2aa35c03f071e4e5c0f9466b8cde19aa39ac7050e6951a601d81eea8cf077409c85250ed21252a00c59328020f42a32c0d9278114ce4488532a81b04e40a65409a8121cba0ccc8bb109a14740cc84b4a747135c381878b03924e8c1a9940ca8c700c410f85650562518603a87c103e9517e0b8871d099951763cd86930ded036e06d80dd00514d3e27e87a5269d516e9b28372a8b30564a2bc7050655515636182eca8a71e2c26b851ca8a307349ec544f839a147aa26c6b302620b42a25c8411191512640787fea88f159c1ca5339a6721cdaa22c6070c5d510e9418c409e2711842684899913243fc36991aa91331b3c36b9102890305fc0c08f1283371aa4a1c88fb1176226428f819b09015106a208c3f09b22c62a20c4d709ca2c429a6c59b269950fe0a18496a87b135c532543b8e064ceaa1cc6a90db946360b0818ca2a73dd448d9153080e4632a1bc11b022e070aa1ac45b0a053e168c48f8507f6458aa19c5e5189550c654785e5151550be229848ea85b1e3438184db273550ae1b18165038550a60b2833ca80b04c4a0254278b9a09029b0c1cf26c150960b292cca4bf07143c480b127a91fe60e287e70ff2497aa11c0b1038a4e8ca10d1c901e5507e09886b3035220dc16747eb8fd603caa0ec0410179506e22984928407012c101541983924e8a5add41916b6139c652541989ca13845a15201852e480433884cca82f221c45c52b3a6724acaa0ac8e50c5d504e41f9244a823050c24a540f82721252a06d3390e65502e16788cb9072232a99dc78b2675502699c851ca80f05940c854058d660b3aa01c7cb1115500603580f4a7ff4d1c07a47f789ca1fda9fec13925354fee3db88029033114c8fd42279032089a9fcc15d06554fde05a93f58fbe219a9f9c7bf10454fc63db885ea7df4bd404253ed9daa085481d53eb909a056c38181a908f212ca9f4ced9042a40fa9f3c137029d4f9644b88b6a7534ea420d53e38a3a47249d353e1914a22d29efc1d103194f769b2924aa7b70dc40c387f910ad4f6606880f2a7af4e5c1ca53d58bca4eaa196c15906594f4e0b0816300510cb61a5832ca7a3059c0c942df83860b7c12f47eba38e1faa9e7c8a511054f360e892ad03194f2e0b08190a79321d41ca47c782be1c2c3e353c78ed21dc43a648db8fbe236a9e2c6bd0f094f0e1ea93c18c1a106a335c66b0f090936306824ca77f168c9dec7b7100d4eee8dd842aa773215c9dbc8bb0a3d4ed62ea8244a7671c6c19e53b188a613343b88492a6d71e7c9b553af8f6220140fb53ad8f3e46b29d5c0cf0c124b5a9bec35126f94ea69a380f2830b0d2c0c253a7819e03ca9d2c77904bd4e8e27293a18f1614729cfc8b911c2471c4599273019e182492d8913043a03d292ec35124b90cb6382832ca73b173411f51d98a2647629cdc3710e6a4e664768850a657073c99553898c121e5c9c45397901e219a9cad1c90a3d4e4e38583d509694e468e282eaa71f036420e525d838e139499546b18e3a1342305c45309a10616382815906b613943c581c90a0e22cc45a883f24de23b4196832b030a061c39a873324ba02242e08655021a02c42f488d723be20b4400822f05021ac430588c0a71b04dc174535b8c0e4d6a9c5c37126ca03ca9c4d36d270f4d4431753758bca1e24273815b0e060f5439a937509694e160d781bd02994e0e09b82eaa703016c933533ba67614729bfc58524cd4df63c68370a6f7059c26753798c0e106a9bbc70309694dd6426890aa6e707440c7537182e21c7426746338ef21252316c6330eae18b29b7c1c90a394db60e39368a6d707848d653698f2e0dc29b3c7350eba18ba9b2c7e710ad4d8e27f934ea6c31e641b8535f917620aa995c79926554d760a88137063d4d6e068841aa6b3034499a535791c218c29aac099018949c60c392710a394d4e38884cea6a32164473534f83ae14929a6c6070c614d2e28e9349917623929a3c8810fc14d16306824ea687161496853418fd218c299fc89110c54cf63db859d0c4609ca99dc735267323b445a5337a65e4cd68e480f4a6574bfc1b8530586de4bfe42b88bb0a391fee43287faa5eb015c02c81c2a5c71efc3fd52e18ad216da92fd25f030d472e8e5932ea5b306a446352d781e618bc3f4c7e911cd4b4e02080bd2587006c04252af8ad24bc2951c1d102994a6e1d78494a50f1c0c480528581a203d2422c845117d49b608e8671052d498e4768736a4bb1ccc2ae873482af0d8c0ab525183d24b4a12ec36704b949361c492e0a43b0df490e51d58aae) (q (ReplayFast.packedGroup 6 0x89c28785110a0605d469d95d508ca11846f98d6d1c7200f442d810f254134ee72385112b8a143c56e87210a0605d469d95a11c4e571c23284611be635b471c803d021e04843f88863288d572628785112bb20f54ae455d98a1e1454aec55c7844e1db4287877b0a2a571a69dd5c51cb634ec6f995dd88ca117caedcd6d1cbe4a9c71c4addab8a089c56e8e5b2bb634ec6f9845f1c8e38e423a83bd1c1d576e56e82270eea1db42878ac30e921a4ca708e469a7734ec1fc8e26abaf10743ab851c95bb144428a95a11c4e575c56e8acd07aa2b0aaebd5a11c4e57143a282270eda143c3bd85152bae391cae3c6f32b8e0f54aeccac909322b2aae3c50f0a222b64113876d0ef6391c37995c6abaf089caeac76d0a1e1dec72386f329c1574e32285f6aba3144c28895a6ab9f0ef423455cd89b22aeaae5c405244d572656c95c789322b6aae2cdd71ca2143c0d981bb0a2235b40c8817f15c7297c5718a5cab7b1a843a5543d824a4c5698a86829b8306cc0dd851115b613640c88a6295c7135452c4ad7a87a2b5c56c84e515b92b5e26c84df15c5089e3b6850f0a2606cc28882271b8256f45678ad12b8a394426b8ad72b8e1a4c3508ad515320bfc1bc8aacab8f1dd43b6874aab8b57146f985150a2656f45628511159e2ae41ea8d3b1c4d5716ade82271b821db4289877b08ca397c37a8e470da62b52ae1c0d9049956f60e081b3044e053aadad5a708dd4a869508120948b12743f1c89d10bd089eade843d2b6a070428785130366144428a8227196232fc64a83d51c4e34ecae04227ab6a1454ade81c10a2606cc1138c892b860532113d5b52b7e144428995b52b7a57146498a4501a207340d981bb00d60f2c1e28e471ada2eac6f98e0f10b6217443191e3113e484424f8791044e1f8c45b80ef0a3a029c26984d9031e2cea113c2ef044d5716adf95c3879637cc69d8e2707f2191472d4d3b8a22145493b95a11a76101c72d4a458a2a070428981b30a2228e45208a4507aa389c93b95a11a76396c20395c19be60f2c0a655bd8a1e1454ade8440ab7f07040d9814cab7b56d40e081b3010605329abd35706e556ee3ca932f2b734d2431855b78f2e0db2adac51315094d5e9ab8854ab67073c3cc870309ae0d3ca3895b1a7321ccaad7d4d700f156b60838084ab57344c69d803d0ab20e54433880f1a3a0ad4aa655a98a261444085810f021a34b468c867108b9569e1c5927eab4b0aec0fa55a39a4a4c3468a55a18a221454acfc5cb07d94d8e3cf9362ab3b020c139559b8e3a05c419e539b8f1a1c0c9cd55998b7e565e2af951ea87b2974a1e8a5ea51f1e8c37d46fd8f3a1bf2141c10d0caa0aa4092928f050556561c793f1a7e21682ac9c559248b1b5c10d85a29083155ca5641fd80a60802097c5852abd035632285fa80ab02248ef8f8b045e0e0c44687b108a2113c09780d503fa0e8c922884100a9564615382bb1cfd563e2a38242ab1b47dc996558b911a1fb2ac4c44f2b0f002c1d55585a9ba112aac1c6cf0935560638884c8aaff17342fe557d8b9a17e2a13c251284d55ee32285f8aaf30ad40bd9577a3ee07daabac5cb07e155ce33e95718bca1672ab7c6cf0b3955b6120956b8a7e499aab4c5d707e5559e9de81f2aacb022c20080b4aab3022c2df9558aac715e4ab0c04d0751483e15c920f02f623bc3f991feaabf0b4c107555d8e261d22101c57b0405556e2bc85a2aab310041f0555785a60a52aaac8950fea0492952d2a52659554e2039226aaa31a7c3a4543f8d8a50faaa7c01b07e1553601f81f6905f00dc0188e6e904300ec194810d046220848ef882f100a0a0c29581f6aa97159ca5c55498f321472aa3c5650caa07d4aa2c281105a20129edc1c727b5550e08280c2aa830fe42df85ecaa7f2f7c5f0834316050b2e1658304aa7b0034141553b868a2f8247ec85911f954e61b28361063954de2958394909721c442555358f260dcaa99c351180d54c62018396aa5f12dc1f7552d802a0084902552b8c7e17e29f9c09127e62412a94c8110401549e00a80210181549600d80c0aa4705d40615521802a008405f551fa44e486c2f4551d8a16113aa8dc1750179483e329920eaa33179496b55178da21a02a8ac0150042041405f5239a47217a2a89c36706c209baa88c5790b41543e3e09468aa1b043c09251ed8e4e47b2a76d4ed03e9542e2a38244aa13478ca83c85d072902b605687b0aa0b206c91355038a7e17f2a62c36306ca0d9c11f94c5047954063ea94f8a9ff14d429f85f8a9fb188c2d054fb8b964992a3dd47b170153e60268074a9ef00ec10f9460a9eb151c352459fa77a167a2f0c5e1100153c61b1836506ce53c410454f3807e4f5c0fa54f1803a0a642a0820aa9df022405a547d807e51f2a76c80d10ca489aa75c03f27ae07ca9fdd3fb0b4553a69de85a0a9cf170440054e5a9c22ae2a71c5c507c15386560849915794ede9db8836a99b155c15494cca9bf0eac297844ea9bb224443754db8ab64efc90954d995b6135457054d78f8207caa68c76f06ca1df41b094d0a9ab155c36792c8a9a7143406c81a8a9a30c8c18e94cf8d361bcaa49c10d054a524aa66c6552959532e449880ca99300ec1579492a98f16d437954c58a7e006c10854c38b96495a8f6c56103ee48e48f654c1803602faa3ed22728fa) (ReplayFast.packedGroup 6 0x35e256ac1c10366053c2bc857b1c2e35ec3bd85930eda1bec36b850f15c2144c56a851115b6149c297851525d25714a7095c909aa572ca81927708ca568c6598035294652b2701c5130a2a36149868e0299cb144c28a8cf5261a3392affc6750af215ec3b6877b0b261bcca4b8e16abfb144c28a8dbba61a35f26bdc5130a2a36ec9868d7aab47144c28a95a2abf7006c06255f790221f32ad5c21704463392ac3c64504d9518604b82409a27335c689544b9be6478cac353c18fae21ca6aec04b28c12a6654d84991531344ead58d2087c30e8468983e119ae35c26a3c2d30525335e28785150c8a539a32dc7210bf50f861d08d130cb6335c1f08d752782000caf2855b0702200c3db83a11a260414001855b2bca143c28a8d6508821b3c311859c87c30f8466bc5bf0b8257ec6ae43e18742344c289851107c23584332846108ba00540108105036606ec0c880bc87c30e84689800307c235542328d691c4e35741fe84a50a2614446498d6508ea0ef46ac43e187c2196e7138d5c87c300fc1c1855b2bca335c28283f9244e2174433886123be4794400880f2432196c32b865f2bee57e46a38091255624141f083e303ee17a490e834902be0cac3068627289557e604b9204abef010446c8ce2a9cf041422053c18a26144432986551ac2569c6a551cb839a472a96ac55529cd47be08291ee99a313546684765880e1d923fdc5dd0b391d9690e87212bed111e2bd85791c2d11163fd8918874357e46b895fd25aa000c22385150a260f4c66b95e51ac211146a2930d1ab2170404480370ab614143b2822319c60e8420383cb1aa920a616982088ecb0e0c2e0855b03e6201440391df23c620043db822f0cb6195c2d086250c4e1d944148887049e519402783a8888b0e0c2e08089006e156c28985050a22145410b81f3100a201c8ef88010f6e08bc32d86570b42092412586270eca221c9e08c29088a309a223d5e325a90e861c185130a22145460e8c191836111c1d0844525c557f696a95fbabb2351aafcd5a125a957de28785110a0605d49fad22727ea02da72fce5f10bd57d608384409a7705d469d55f38af6012c10e820091b3156c46c55f18ab607caaf7c559072957b62e68242abd7073c3cc8373249e4c1a96ad2d51aba57ac6b295ed1aaa00e4001855907f6489c42e91e3073a579466b850f0a26141428885152bde1b3c36586d51aea11846b0847519260eac6448c95095e12b4027805108262ae41e888c7010606a40e68a38abdf355401c80030ab2489c42f87b72bca143c28a859d0c46110408383d0abdb000c3b6877b08ca35d46b286f30d9e117c64c84751ac157ae6ac95eb077a3552224c7b108922002af5c0031ab235741fd80390ab24b5428a8513261a3514af2922710be1edcaf587212bda35c43a282171aea168c3678d64abdb218490c85592a8157ae96a85110a1e06cc0dd80a72bb7063428152d5814e06cc0dd92d51ad235740c795daabcb144c28a857b0af235149868d58abb70ffc6ba80030eda143c3bd8d650de61b3caed95dd9686136465255db8a22327aae5c5130a2a15ec2bc8d83261a37faa01d40308355626298852d2b11571e22383a10f614e5606881cd272a03d2ae2c5130a2a15ec2bc95c19afe4c346ef554d80b60b4c12882089c2f144c28a8d87261a381a660cd7d261a372a659c5130a2a36349868e169933144c2888515198232cc1ea8c98aa07144c28a857b0af24c566c4930d1c154b560018d691aba0ffc04592d508c635542ac80392b96219c3ef9314a5ab35a405381b30376063c6b084a50a224b545885315816e4b560c08d50a407156c9184e5f8f6e167272dc329255539460c080b69c8f159caa64e39802a4b52713c5110a2a49da707c8f7118537ce8f1888d089e113429783d50749375e26981b3037606426d6c03f072135b607f808495bb014c2be83a890b7194c98a91fe8f7722443dd4227a5ee1b82001c0031be6089c72895c71c4e216c2af83f90b7e00fc1cb88612432375c39685ec844f2b740e081b31ada36b471c8e47044e05326d6c0031be600f470788670fea144c288838b24fe11846d695ed1cbd089eae2822680bb01749454e0f90b6000c6f9855f2b8e389c1cfc3f9071d000eae0885b2bd6397c2ae83852b8e389c2df838115ba089c0e085130366144493f8dad1ada195408682a908be39440a683fd242a0f0447488ef1c1e479440087f3073e000c092485b95ba089c0e081b32406216caf28df290b7391c1c692031cb6571c7138add044e070428981b30a2235b40a6803d2a060e2c93f84611b5a394408683f710b6219c3fa82a50249540e2b78e3908d211d43a28e0f00ba540c94552039cbe480c72895dd1be6158c28985111ada0aecaed838b24fe4c646d655e78a6a540aae0d5e71c71480e56e81c10366570426995c71c4e0e341fb920298a3314c58e84d918a1480e6f98e5f0a2614446b6846f007a480c1c5927f10ce36b43fa95ed821a0aa409255eb95ba089c0e081b32bcb118caf28e38abd30fec91355e795ba089c0e081b32bcb391c0a684750782383aae3d5c71c72578e28985110a2a0fbc1f680212bc3151c22e55df861e0de2aecc5110a2a028c2eb83f4abab199c14b55c795ba089c0e081b31c8e0534ae2c475078a383a69dc7210a052b7656e87212b8a)))) (q (q (ReplayFast.packedGroup 6 0x3634085802125d20a6ca0e82a51b5605f468a4415838206cc0a78dbd010a00546c6404f882635f401e805d0ab20e5443387f508ea05dc23d8499009d05de09481210536042c0868d8d1b4e199c14a82af05a636f2027cd7d00ba156401e839510be1edc0a9859d0f2a35fc42e91e30a22164c0e481770346013c467841501a21d7c27284d9149a1a4c525475f8a3a27d445988a3096105de0e4806b0a0a05dc28e88b31172228c8e380f513ea056c259875f0f8527d60e081b30a2227d4525814f06360bbc8e08a3282ef07240ba85130a0a1444269817d02fe139426c8469071649fc6c6810b145e4ba45258177054a336a517c76d0a1e1dec28886fb0d262b5c526831b271631fa028c05d02a6144c28883ab093e12740058051009e1b5436586d7024207245178e0389c613646494a2f8382144c0d991c10a3a22dc45c8835238e0b4407a89f3145e28c46cfc30f029d363628985111b17199422e4d8380b656b26bfc05d073a164c1e84d7d80ba0e742c983d12636144c2888d7d1bce199422e810b0ab600eca6494ae9afb4c6ca64803b0ab6043ca574d778fe2202c0fb4d6d8cce1a9268cc03b23ee07d268acd191c06337a66cc2af03e91d96020876494730af451c4c99854a0ad46cf4a398eea06ec33382d3052a0a4c00e948c8ecb016c6b644139b0e144c28885930eca35fc2ac8413071649fc6bc803f072a219c43187f511ba0f84a668d8d08c236240868a391a2a05f40904a398a22104c289838b24fe35e402e87651afe15642c9803f072a218c46e83e1299a3634332845d021a0e741e88021002a219c3fa80ff2a360482209c7651afe156402e81531b0a11d4209888f112221ac43183ab0a6700041ca441380ba361423a85930a66360c64c8d150742043c227844d0cae1c1c257805d0a66360c0a987651afe15642c983a1006a57a442e91e3074a104c1d5804f00a2217c3db83fb073a0f4466c850f0a2a57d42878513192a054c2828623087a167451c86d5039a4b6264cc05d08ea1d946bf85590b2614cc6c181531932512c42e8395007a0f8264cc05d073a164c3b283d101fe11d46bf85590a66360c66c837f02a6143c28985050a2a0e3c42e885f23c647943db83ab074a56240048051009e104c40083e30cae1c1c25784411472325431181cd0b3a06a436a88c68ecb14cc6c1805d0eda1dec2c98c990eca362264cc5331b060f2c02e81c10a2606cc288814d1932118c6c28475094a2b3a64cc76d0a1e1dec28885930de653f4a6c8ac08ecb119437994fd08be55e464c453380ba0dfc0a985932bb235dc7138d15074235f4ad08d8b0aaa17043b2846508be36346c2810f08ea194c299844e8ecb57646bb95a11b1617047138d1501120e8401a87651afd35f62c98e271a2a0e846c495d91aee568c6bf8559007a0e5471388671a2a1f7c20280891ca235f2ad1cd890382143c0d981bb0a22389c68a818f02fa2b8e1e5814d15c555e623a8d84aa0723fc9498904a9fb36343678d869c071dd40dd805b05a6557c10485411c060a4aa64c2b507963722a46c2091c07094419e4cc1856a374202ec59300ba0f8256dc5130a2a570202ec05d19ca00c4111855b0a261454a498adb2ba2380c087948d056a3302a5dd1f5295932ce111855b055e532400594f682ef07140be81770fd501761e28dcb00ba156c2a0859319653706a7481f499670f8401d8cb3056a52ba6c0c03b2af132ce28985110216043c22e8e0290630ad46be405d90622b6c6598d7b00ba36046e054a38a1e145407f921fa9fa11026e0c5931b820f826efc041243d37064188adb2ba2380c6598d7b007608842ad81f5101a36ee3f9950c9063017498d82a50ab604341e592e91bbd054e2c985770af615e40a98ce500ba20c41f04d818556372a659c05d297520c62bd857902a6339441885771b020a941578adb294635ea0a9c22302a5111e22e846c82a715ec2bc84471b02054c56d8831053e57f2223c57b0af2054c56d88310a261454986829f1b95054e223806b10620a6c2bc857b0aee07043b6850f0a2606cc3bd85110a2a164c6dd8d7b02a61bec6e086d71966199cad1930d07a22b0423294d92a05568e0e0877b1b020bac945801d052936ee223806b0af215ec0e0876d03661dec2c9814d1b7632cc37986cf14e536ee98d88310cce0ad42bd857910620a6c2bb85130a2a36ec6c08e1785a60a5400e955e95b7144c28a8ada9b830ac4418c5790af620c470b4da5844607d256ac01d041d20c62bc857b106232cc56a8da52b892b562c983e10af215ec4188cb30d9e57fc3bd85930eda1bcc56a85772b46572422f850f15c23704a8155c9838206cc0a6830b07824b446c055a38af215ec4188cb30d9e149c297868111de1fcc701810f295952ee6c094a380b6557a98dc59307c1369636785270a5e4c6a418c5790af6149c28985111062380c23186652bca571422e810b25d120c6a5188311b491fbe3de87ee9b4b15ec2bc8ce50a4e164c018822303ea20343f987d500ea002ca5d483195aa15e42bd852f0aee164c1e08d8125a2016caaf82c91b4a044414088310fe652ee1f094ad80760492a51d4bb2b892b562c98ad507c14c6e01f931a95ab15ec2bc8d7b1c2e1b5c3bd85930eda1bec0e085130366144428a814f12aa2b54087810d1c0649fc56dcda5261a) (q (ReplayFast.packedGroup 6 0x596e1a68341160d596617482e7027e499aa25c33928960ceab2bc16d048159560da91f0aca7123c23183d0aca30ebc247564f83ca07a4173564d8ee61dacb228748ac9751bc382834b2c93240c39948c9914a2322b23c57f0b6d59162e385f88c3700c43e788d88c2f186c30b5643851a0ceab20cb1506a231227a8d1291ea24442b1fc353161158f687b90e1080e3ce2339c4590ce558eea0b8416ac730e2c1c3848eac6f07a41c586710aa124d649889350aa1265e4ca89970aa11d561dd806505d9057e385815f09651b8e2ff849488ab115495846df8dc61d5436f563588aa123ab19c45523f54bfe0e7879909c24bfc17e9470ac6303ac0e149ff839227fa982c1cf069a4c12b17c09b04814f3e8fb93cf24fd58b653f82ff14f158ae1a88b12a6f713e49bd56298f22147ab13c021003a03aab12c14305d9588e3b587790de5588618886f491970d7435988cb2899587e0d584cc915313941a888a8ac3b14043a5561b850a4b32b0cc285259a585e0da82ecac2b1ef43da530589c64c12b09c799260958463ca851eac1f0e643518574ab5f00c4ad7560d8232070a931d26310a1582e8dc8f3f1e6a0fe479b56098e462302b03cefd1dd2100473b560587f20e5ab01c10f2331580601888d9009a1f3aaffc14305d554a6a94880481df472407741fd8afa07f2afed18f1f1a0fec8b455f5838e0d4448355e9a3423e0c2039160a9df00dca77949903e55646ac88e91054a3aeaaf2c03b03e555463b9876b2aa1572e15d8e1e8fef1e2c3fb55c980c6083a654d26d05d9325e6548499192d571e0b8833eab8b019c93355c1a4fa01e2ac9c0632b25568e1b788fd0dc1530600894c0ab332a2424c8a8490270fe41c9420190260802ac9c2d9041d5636200841aaa8f073caa3558997e217945f155798a02030a454d307249e22a2aa3c799277222a2aa0c6d12349546e27e8440aa2f50dc22e4227844e147aa7ed2f70a3d49460329250a9ef53dc1a78341180d53de5fe8349182d53867a383f91e853d461fd8f50a9a7025c06054cd984a2ffc1a28c08a9931b3c96f5193a2da464c1fd8f90a9270104060548d83a60632a3ec42124c94fc69f8922683ff0b240ff547796fa2b9c1a88b6ca8b3006c120544b813e0902a1dc5390a6a0b4caaf801d05314a9601b958c904300dc95242a185422082a0fc50b283d066e24c819aa43b157c90e541d8aae545aa08c55929e54f0e1539546a41f157490753c187f256629d3c4d728754e4e01d9492a7170abca7b47f786921fda91ad47724694a461549290a4670d9c919439f8abe0e7a6bec57f1af92b8e08c8ae2929307244a44ac5839a2b120c3c4d9030d36962ad8da4a6fb00dc0f94cd98076336299cc0392bd14cc62ac93288dfb0d8c37e531f8af6564a98dc55f2a814b661af94d2a4ff03649e151f782be4e4a8edc1cb274d236601888d884070874101482f807e20ba8e0c34b28b1459e0e3937ca20f1c6c8b3491986fa246248bc37d122d22a63cc88a89ca31e849984e318ab20e4a713c04326a9387e2b3947c9c3702248ed4e038ac60e526d4c4b707e536363629410859715fc2c08784853b084c14e82ca883b1474a0b841c9aff1e542f293392831040e01080150206062c05f4d7d8b8e15a42a8406180c2070a68ac0d10831336e15a829f1f713306186820a969b2d3486382bb1f792d3615382a5202d2cee967820f026a4c7a571c1bb03722b5e33582969293136428d4947928e25242a8441589321052567cacf08060fe48924acfa21a0ff488346178c2e1542562c0cf28424cba561c79923812af6068860708392aee0f087ad0a492ae605084bf07e5296e04b824294971e6c3794a3989aa4cba519c1d506f128be34d86f890b7181cadd418782b6061a3ecc1cd28a5061e0e48186882b1e44a1c441380760aec42d43d7a3c620041eb9562809f01741bf81b30376144428a8593009e118c20984151a6238c41d0803508ca063c721817d0ebe28bc70f83ef2b42021c7258409016e2cf459c95c70fb128be25283ff167910560278463082a28bc2328e34945f017423a859302a601740278413082a070428981b3037611941f0818f146628bc1e5814d14b528ce0e0851303660f2c0a68ab8945f34d401a80b1145e0f2c6824a2f809a0eac9e08070882b0174209850f0a2606cc0dd851109a6105423a818f0ebe27d464a84dd197d27d628985111c051d7e28785130a222cec5a684d5169d10562698413009e118c0d981bb0b2634b41d0818f02fa070428781b30a222b8a209c04f0796013c231841300ba119420a875f0382143c0d98511029a27d455d94e1157a1a4c26b8ac293eb013c02e846308ca104c4fa84151c4e386c1fe8cd71c7927d62318465082a11d43afc3cb0382143c28981b30a22053455c8acf09aa2b4220ace270382144c0d985110a2a38d471184750796053455c8acf07aa2b12209c04f08c638c42328e430826335c72544139c4e387c25281c1036614441fe83cb029a2aea027c593009e0f82028c4752911013e027805082ef0af414a40519afa156402888cf1b5101466be85592ba238c40878cc125d1013e2098d7f00b601ac6be805d0ab200f41ca8863113e219c3fa885d23c6041c028847502ee013c25086d7082a28e43af8da7119f043415292e88ebf28e40ba806b08c2) (ReplayFast.packedGroup 6 0x5bbe3498a4aaddb16bc2d49268add704dc192482b911220aa027c04f00054e1e3cb938706d904a62b3810f291d048e094800502455ba62b4853f0b924a242db462987aa181c3c485e509b61c0c31488e5109a222425a96e78346106ab72c10f021a426a576c34515d9319e21091d2972b2bbc5d3834b17292ca65948c66adc72f2426f8af888271594209520f806a483ab63c6352d8d320e3c88c82ac6b1af4b1a51ad83ba46b29c7c60d271d5b860198e029b4b00c46d255ff8ac24df29bdc71126f5115635e8454ab8b1b14aff547d8b1e5712a01c5cf28f90156297805488930e0c22453eb8a124faa8fbc50d28050b7e1b382de9ef347dc7bc4c5d8d420b1a62bc61f0c2609aa5c8cb9118ba315c63b4c5d85ee0c0c62e4c5785f6315ab54d6a92c215666acc8a8cadbf29bc560830315515b763c8851aadb7457c7c083fb23095b66aee8c9e92a7122422e494d92a6253424c8946a6ab01049aa56d7897605cab6ac5cf07d95a9e60496a716155b4e81f8217228518860a381c28aff15fc31056d1875e363281cd137042e40e2b5cc05b2d715b3e0da84cc8aa7041c2a956b1ac9a05ec7cc54ed8ace00fca765693a066085c887504da2d6085c8264f999f32085c7f8564d9e42085c7af45538c76154a979c1c726a1318e97782232d6a4bccb66817b042a3e825e3cbc705ee0c0c6314ea19d42088c10a905e8b131624105534ba0720854769462f8f2a4d2c3175351a6a25a8a837c5bf0b8241ba3e7c55b009a1f3a733ce770436399aaa8cb6d16f60be45b44b9197622e7417c8b909d4b554410f82131d4955467638215205d2e6677a82171d3d154e2a9955117313aae94a8eaaac3b2db45618b76ac332e745618baea823504483082151df9504611182171d494da62c384250c41320610a905898b74d449b44bc799020bec62d4b9397422e4c17c8bc6a4a3073c0e48aeea21759ecb224b998d4259322a9d6450d3e0b1c3b996450d3e10c4b3d96b1021215c42b483d104c2037c29d8539087604140768045058a442c5cc961d0aa52e660a6830b24a1154eb22869f05de1dcc3b5874b09a61de42b48a4b0ae2154c2ed860118d60c8cb0c941125be2e64b4b878f0b3618ac47288e71176216428e96a318212e665cc8ac314d9504614d96b52d263b5ca088ecaad273ab481e941120654d469a89692a9c70244a715697ad2e304a988d3112ae93a8675082171df55a56b4a8c10ad9b085479356cb83be4b2ab64c21f042a40c2b63c5712c895b1673382171ced5ac62c496b104b2077c13556c38ace00fc9eb56bdad7a0c8ab60c30305f62fca9cbd3971b595afe16396bd85a60b12816c03100e21f040fb4ec588ca1d32751c55b23553a568168e950442084c7514e959d2a3b12816c21f0446085481656bb8ab615842b39168ad73162493356af8b1209649334e95842e3a5275ac10d021e3ad2756c2152d5d3a4e75682171d255ade3298682ad6b5ad476b82171d2d5ad610a822320795ab610a96ac8dbf166c36f56b39d820854815468d8ee61dac3a495510d1a4bea5cccba115f20d0c5cc56b184b209ac105830925954076111821520395abe02587cead5b012cb3fc5610f9f00c43e781f4ab830e4c01995c09d0b00ec7424c6b98d659fab55c7730ed61d32b54c7952b71505ea0b9464acff59fc55756a786862ffa36fc7930dbe0dcaad1c6a92b455a5eb4b8b14ad4b005c01180c4927f24fc4aa54ef8ab653bab51c79706e55a861fd969f8ace51aab0ec7730ed658729a4d3490c594ee69dc924aad3b073c3cc851f249e4d82b4ad69516255a6e34a86f4ad331a5437b56978686300ab4ac3431801595e980965725995a4e3cb862ead23138c64951f7870e0e141e84c6bacfe071c52f4b2998d60d141a88b2898d731ac1a18b5c908b0474236432da83221141964c6da836140a595cc6d068a0d445954c6d96c60d0c63648fd869e23f48fb54fd89c2147220ac791093253f420a5271836a06f405291c2a4c7173c21083eca2af13d43a35153839a498a7bac4e71479246e7ba9153123610242029156a4c702c4271927091fb139c93146df91fa1b7ab47c4ef15755a360d6852499071e4c64150819f860a94840568b839e147a982c799260903be077851c844f1e443548499044d599e2788746a9af0a14b33833aa247535c03a493f927e0be449d4c838f0e320a421c8e11085442e3c0877f022a5832668d00f054a42fa572cae519a10dbe3c9836e98cf2cc4633834b190533465ad8cd295cb2d6c6568b5b19a12b7e7a5912307f6442a569cae515be1264569568987f63fca9d3c5e5274d5a1e3338294ad0b0a9c7df55a38f26568a06ec0dd00d15a0e00e83baa41b00c490656818ac24e2a5abc4e309aa2d5a630c6a90d563182b3fc1cf0392295ab3ec50308be1342b3dc5352cf51b8eb1c86e2acc7199cb314f799ef2161c1e8567b8a6e1882b3cc4e709be326ab3bc5cf07e159d604a8093038559ce02180bcace3004400980eaacdf1744120566d84ee5012b35c09f038559a614292cd2ccf06d4174566588d211c433286a4abf70044afd5663ac6e11b2b30c2a52189597e0fd944cacbb1dac3bc94c6a3ef071c1a6836e97ab033c5ea48c98a82151c310470b8a1a47dc38588c8981f302c60483d5181d5876350961cacb7596c581834317bd))) (q (ReplayFast.packedGroup 6 0x137c9ed546d81a251b2bc5c4d507aa5e0a9ffc0d127fe2af2bc1c51d27c212d2b21c7172c855c0e38987e4a8b3082c104853f28b120e641c88e6a6934d24997566b8f4e5e2ab06c16709f20642aecc23d013659aaa74c3032495528e18495c4a93f1dcc3bf876b05964982a4cc3110d761beaa35c60912871e54adc97149283250c4a0802895832b0417f8a948503044414054338b960fca9fbc5670ab6439272bc55f0ab2158c8d54e55806e07dca4c80b28beb15a471185f49c6b50cc6234e238a7e14dc2db4e0b8a9214ec2fa4def83ce5c0a6e9d1fb0f9136fe2cd86289b573634a3e95c49b2b0d9409d960d1b131aec1744d69a7a6063269ac561247257fa682c57b0b412b8e09b83650f0a4e0c176830b06662b8a46dc6952f051ed62e085ec8727236ca4f40b59ad21ed40018393016a37bc28785150796110468280ed1b7e186a1c9c3930ac2156c72a863f00050e4e31180b51bde34d4bd481530b422354407839303e535a605a95d89a6b02d46f783c90f6b5e841c9c03b1ad102d605a85670f6a341469a86231b56374c1c9946b10c2085490c8d890c7e395491285e91b2a16e43a84dd38a22145493b8e230c7a0fe472a4dab9a6a188c3da8d050ace00fc00197a102a63606a7488d89a6b02d43efc50f0a2a539a3dac567007e02d41e780032f42054c0f988070f6e528a05acd35006e02d468287b5079e5e823dac7b51bde1f7c2ad97a88fbf34d43da8def1c1636ac6c08dd28f6b34d401b856703e6203443293391c4624649fb40b59a6a00dc3da8e570aca5e7c05a8e230fbe07cc40688651c6a0e546f74e35806e07cc40285110a2a0fb4af185b91c6a0e0c40083c902a6000a3efc0372f421f7caecc3c91bdd1f7eaec8d950112159401b87df1c86101c9fbd5a11ca9390e9fb83928fbf145401b97a10a1e5e9a05ac7b51cae159469a80370a1e14540458e432f420f246f783fb0726219c3ef80b52f4f03b498ac6490881390e04583811b7e00dc0f996a1100a37bc3d88dab1c170f241d047b58f6a36fe28985150096013498a47b59a6a00dc6df8e431c460e0404583fb1bde35a46d583c9077a1ed4bd08e0b0f7a53e2721c0370a221454ad083ed2bc60fbc72a853f1c6a021c00d840725160e0cbd38def1c1621cc1e48e4300065e9623a94909b7f34d4bd58e232bb236540448dbf1bde118c71a83832f495eae69a8381011636fc6f797a5af4a00dc3df880d11b25ea61e48002af4f003cbd2cdab1ad136fe01b856728d65e8410a821f1b1236fc2c2864924c15e8e04b9216aa5715a42e6952a9b57043c0868daaaf43000c10b804f1cae5e7c6b482bb28fe1b3c721579f8caa194c6d5cdab2ba238d2a53c571294d0806044979f0a52149c100822eaf3f07cca9488050a5a477c117579d8ab6088c46c93bd2ab554a6a9481f2a49f5c5492796a2af37059c0eb84f303215e6635c848eaf2f1a5c3448550af2b0d9c30e8784af2739a41538e7a82d705bc0b5575b80825d6abc8c09d07e15e3e09c92a286df1ccc9cc836eaf1b15bc2fa578b862228cabc4c1710e3a0cea8f3c31b23cd5e1e35c929aaef30e242b7977882d705ac014578586320542bc1c79b06321bdab86d70d0aa11ac60b886b0af031c5438c8550aeff114c64d54dda9ba0e9abb0c5632ec15df62f28df4aef70944a3e57798b961542bbbc45319155dd601c83df10ea489a31bc6370f0917162868509012217141f257738a1a14242858507197e0ebc65a541d85665072455d74d11565d62bb8c7a32e395dbe04c9216aedb5d9494a55838a16141cac1576b81320302bb4c2bb1b490f7e286850907bd5d9e70d9765848e09b2bb1d33f07295d861ca933f2eb95d7e329844aaebb194c284850b08955d6628485072eb15d6e04c8028aeb31c9c274575791225d12baac50b0a0e1274ba29753911a226aba8d4dd2e895d3e44f886eae9b143428485bf07b952de286850b296d5d2e44f849c99b3088466c43df81160f7aba4c03d07224cfcba2574782fa13aaba2c5090a16043c226574387be22ae8f288aa82bb01341d3408fa3be023c118815d0f610a0632f8280ae8316fc1f1573f805a01cab9ec87327cb203c46c4483ac224f94241573b8f4a4b72415c0d91055584e0e79612aad30d9435d87848b5f028cab445a98b5e16a42a851b1802e008c0604211a3620842949d29303ed5ce63608494ae6f0e2c22b80e4ae6b19ac149547f8aca51fab99c66d0cd21e12b98c6bd0f0a19b424b572f8b0a083ab96c6630cc21e12b95d2570e36175c19e534581b24d12b94c60d03f6244a9dcc799039e4ee2b93c6b70d6a1542b92c4f325b95c8e2e68a5aae431e9c18b8a32a8b7072ca2d571f86264e0ab8ec6b90de55c6e2698ac2ae3316d4947545ba8b603d213cc279059d5c4e2d69712ae2f1e8418b969aae2b1e54a2757138b6649a2b88c79b0e8d1b663c7944f116e22e447b88e10db25c3e3b08630ae1b008c1f9570b8d0e292a03cc6b9092901de03c800100ed5c262c58784ae0f4ab40c757058f4a1492b81c1e504bd5c0695f825e9b1711c46c5846886e3072c1b8482b8c1a5194415824eadff516c07956fd90ca36b2b7dc607270d54ee5ef953b17e11b7e18186deadf3174c1f656f78b9217dab7ac31514655bce28080069953050c6c691fb28fa32a2b78c6a1000d) (q (ReplayFast.packedGroup 6 0x3622089c06701da1924047d0b304d9019e2e08089006a101c1e1909706fe0f3c758804d005a42746d08409213e100484c88d10f9a1f448ef91e3011e1ec43ed8e1b2936042c0598247064e05d408990212152161492c8067074e3634b2c84750d7e54bc84d411395ba4844124824b28ca11ec23a91f7110a05e40894067802a101c01a94851b46102484f8401213216142f78fbb00ce499a468c407006a0f0c84b83cf1d620134016807080cf017c0e184bf02e500562038035213a101c01a801511a24084033805b07a2537400a8035080e2344810805b00ce0f440848409213e148c84b8eb1216e1104208801d008e06b4200909923be478c85983a704e24964239847506ea0ba484d86692a5f12dc22e54dd880e00d420090990812427c00a801b1d6e23448108067212e016c75890b70212148c22084211b0200b440288f921153606a428da3214a5ed48f992f091a3101c01a81090812427c29184012132234484b83c50786107c75890a1088215543118d8091a307e400a801b080e00d40848409213e148c0d781ad080242641ce857d00d20f3c84e90a10aaa23448f188cd248a420c1ba82b323af10bc13942b388820fbc31184b70566426a468d21115ba11d4208952f2135005601a840729ba3ac41e29097002a408402983cf214215e42aa909d02122344208842f075221cc8f187c5119a4914841837504e2091c10b81fc91a300d420380152042537475883cf21420f1484b909d0212102484f8523290a368c20090990882188c31d864b0566426c25b973307de004c0108fb3010a118422e8149214a11cc84186cf0436234424f42b38aaa11d490891e3119a085ca884015806a101c08494851b46102484f840121320054ad79267085e192c29f92cf097a0fb200ac035080e537475883c5212e0f3c85085790aaa0dfc84e81090812427c29184012132091c12890b320ce208c40e91df25b61fcc43887b7100a193400a84110882188c131859d0d921b5c8418149064a0a6c99640158af20ea48eb83a5001611cc23a909b096e11747d9801508c202148528149024a0acc84154dd880e00d40848409213e148c200909929ba1104208841f212e0134ab88013002a5edc81095af2166208c43883a708e6427423a909b096e57846d455afab5e0822bdbc035080e100484c81090812427c2918441083e425c0268411005a2b7443987d72e96420cab9c37504e555c601a8407080242640848409213e148ca6e8441083e425c0268411005a55c456e88730f8a1f5cab981092e96420c1ba8270ae97086403a5573848e08540fe5571806a101c20090990212102484f852329ba110420f9097009a104481095710412083c8598577104621c41d45571806a101c20090990212102484f852329ba110420f9097204201340d695712ae656be0d6926704e216341ba82e8aae7079401a84070802426420f9097009a0dfc2108411005a0e24a428da304a242cc8338823011221c43df9563074e042c850802907d2427423a909b08ba14e4b99866925e21bc41745571806a101c20090990212102484f85230882107c84b841108e6481c1d3837510e609c441290b2a9bb01ac2038035290a368c204909f0802426431186490c7610bc32590a10aaa42dc84b8d8120424c3492086c523f61e1425b96f89b0315ec10e8d80a16f00d4324806b073a0f4285ac47308b942a62008407006a4264208882b23a642a2859c035080e091c12890a99c36419a7ddc401080e00d484c801b0146499c83382471c353ade2e984bd07e53ace05185d70481200eba5886e8ff7027421183ee8bc30854aff40ad897a5be201ac3c90bc200d42048fbd1f763ee42aa87fb1f6e02b42328fc08ff700d4204845f1f7502b623a857906fe1b3c32980ad00160eac43791e310d6237446688030ff619f22f0c035077a3ed201ac0350bc20f241de90a88bc300d41e583bd2b5e3aca056c6530af2157423a86cf089e223c44687b711d255ca01ac0351d6e117c1bf82bb11fe20144058807111a23743db90b3216a043c32980ad0bc20e8c22750b38aba0dfc2bc85e12ae242c22f0c55d0ca61784b5b40359d6e117c23290bd216e00d4853c3cb1d753ade20494dd2186118c75b90b9214e42caa6ec40929ba3adaab8c6cf2ae15376026855d29b900d60878383006a5eda853c10f070600d41de90a72f6f013423a97b70a5e0eac43987f50fae003c09080a900e1429e853846521555ede0878035009a11d422797b711293ade1e58eb6a16b0f2485a54dd857623fc816880d01621fcc09152a5809a11d4a6e844c815b043c1c18035057623fc95280ad10095ede3fa87d7024202c40385501aa022032ad7c555006a2364111880d2b5e1fcc3ea80b100ea002c0905571aae21a12bdac56b0ada4292bd9c2a7056e0aec7d857b1af620a9415a9094af633f9c14f8fc0ae3f1aecb8f51d1a3a25d029b2d36501e11cde1a9867b0e6d4db61a1936ca3cf1e9c8f353e18392136494c93e1096558061119600af5f11940c857ad8536387aa4ed49d053e477c402932ca78b144c9e257ab8cd60a62a8cc7892a315e9e2388da908d923462ab889f113a234447585a30a5e5072bd0c25724cd55ae24683ba833b074c0c840f784a255ac3a840f181e2067407b41b1836206fc0a6579f836a0cea9edc78d02b6) (ReplayFast.packedGroup 6 0x4cd428e56318c0e18baa8dd63112ba260cba5962504c6546abddc2db041d5ee60ed830f25955ed61318440ac63260cb1897b4af6f0e1c1c5850b0a1a2514b2c89d4af6b2484bda80b113115ed6b12898d01a2268c0e282631336181ca8c8988ac63260cb18974aad9b088cb66563184c613ecb1855b983560de248ed1e712391466adc8518aecf059414c575f83aa4b2aba5c385071611a2b8ec31710290616a0c87f703095abe1c3838b2cb304e424856338d7258e239ac34b0e6958c6b128440a35b1e7c8d656298162472ab12c61f070e0e24074842aabaf06d40d681908e9f03a43a755af83a2064209fc3110d760d9417482e7038204fcb578784ab0b16d4bb8557583aa0642ab8c31327cd55762f2862eaa830744a15553d86062ad2a97c56f0bf153d67f282bb228d53ce15b97b0a9d70fec89354dd8e861cf43c254bd883e55d2a4cc2850649507618792f89eaf00dc01f8f56a7c3171c2e48784a64f59d4b1852458ace53aa7dcc2a71f7147862e597a70ade5de434585fca16f1ce439e8470a16b1cfc3a18470a1671aeca2e46998d3215d2854c53729e9427e1578884a13b1de43b586fa8d231a1c3488550a13755048d050678f4e52627ddc45708d9374e09e84929b531ae436283209b431e84aae4d81848208f42ea833a98df162c35c83ba98cf0e1c1d996330aa1254e639849918dd23460a183ba91270ca4a9e8230910b159ca7948718e8a5e32425c1390d72124a3dfc15b27c117860e484d90a3911ee3d985b721e90fae06895d687075e5cb8e42b3839a58a20bcc1372b91023e993812280cf1b14b12403580965d2a00ac407006a100484c806721420e0c75883c5213a425c2bc847b213611d40bc801507560e94005841107da128c04788950899023e01a840707063ac41e2909700ce42842bc909d08f6426c23a8015074a0acc41290a8802b00d420382b32042178400a94851b46100484c808f013a070c00983831d624bd44398825020e42cc042813704110ace2f08015080e00d4a428da308024264047809d0386004c1c18eb1078a425c84e847b213611d43df408f82f200d420383831d620f1484b909d08f6426c23a8067214215e4200909907e210441d28873101e023c81082172bfd023e01a840707063ac41e2909700ce42842bc909d08f6426c23a8401213205e41f88411074a21cc4128431085e023a0bcc035080e0e0c758909d00ce42841e2909708f6426c23a85790802426429f85d720ce05e425182b320424e041238e1b104621c444983ab00161132159c401080e00d484c817907d60f9c1c18eb1213a019c85083c5212e102484f810709de0aca0bcc401080e00d484c853f290a00541c18eb11b46178497a83c5212e427423d909b08ea1fec0e1817907de004c42590210f7f48448f087be90974b4409b95ac8f7f101c01a9485002a0e0c7588da30bc24bd403390a1078a425c2bc909d0aaa49148418107028e02120bcc035080e100484c85d720ce0e0c75883c5212e427423d909b08ea019c850857902f1178601a840707063ac484e806721420f1484b847b213611d42bc8409213e100484c84bf014216bc1f7906702f31044217843102f20e9223dc407006a019c85083831d620f1484b8579213a0054a428da30812427c2009099096e1feca1b8461214a1b3c23d80a115720fbc2a3841108ba11cc1d2886f113e127a23dc035080e100484c8409213e368ca428015096e1feca1b8461214a16bc833806721420e0c75883c5212e15e41bf81c325ea11ec1f983ed002610c40428139028e11747d990830c9a4b54474941c88f7101c01a9485002a0e0c7588da308024264204909f096e1fec0e1943724c616bc1e2853f0a8e174c22e8d8d09164b443c2825f020e192c136438380ce00542038035290a368c204909f080242640358383213612dc3fd943707a2107c1f783ed0142151c4a981c2870700d4033806b07a200d42038383088600b403390a108024264a5e841f20ce09240449021009611ec3d896e51f6511ee40288d88493374c9864113ab0a5242033c407006a102484f840121320f3c1e18eb1213a425c02680670bae028c8e985af1b521044251909b08ea0e9c43788912ebe00d420383cf1d6242741e1909708024264204909f00ce175c0518da92136474c208804d08ea0e9c439880f085e3adc6338d810bc24082033c035080e0f0c84b837f079e3ac4026802d002a52146d18409213e100484c90670b82192403380ed0162044c810857d049212dc93187fb04be50dc1388461214a157423d90832e961f348f188012422193485a447b86d252146d183772e66422c22e87291f6611cc15c83ab10960d5a124c035080e0f0c84b9067022640842be806701da19241e78eb1009a427484d8475075605e643988252ecd044e20380350c9202241e1909706fe0f3c758804d005a427400a94851b46102484f84012132044c411887111261f543df810b02f2096412484a3096e12f484d8d8108ea5d7a124c5850c920f0c84b83cf1d62013484e82492482572400d83ef07e610442a38e23074e01e423a845d213509266d194850c9205e412c82570786425c1e78eb1009a09242f79083043e01d2124c1c301422ae475b8e23251236220bcc58524b2499c00d806300be3adc0e184bf1572498c71195690de2))))) (q (q (q (ReplayFast.packedGroup 6 0xd144c1490987c614044ae4479870e0e241c584788b870e1c1c4838b09fa13ec277896112ce25bc21c842d12d6382c4b185e507aa11e68c1847522e511461c2838b23ce260c1a7895f0d3611b21f1c45107c624244d4891d007222941c888670fea243436484d309f613bc4e989c90f0e056c2e14451921a242423c845102f624b405884ef070a0e24aa5843b085a249449483d51fd524b627d89af13a60d449738fb513060af440a4479869a0d4ca8d843b085a13ec4e984d309f613bc4d5892d13b227a40e2815b08f124361f1890909322432452c8a513520fec48e45c38e06153429d92e70b8619d435287330536242c092884d021e12ca484c8c313210f8e461838907c624244f084fb09de271c4f189db133e269c4ea83d526ea3d1c4ef80b1087e249a4d3d625086a10cc4d3892724be277a4cfc35306a226c4b8e898292570ad47da490992120f8c27d892b130620544dd8353133e1534013831706220a547da817b08a126ee4f691e712ad24ae1a8834d13a6114421d80b1125924261f188c3004e007c0128019114a26a448e83fb09f613bc4e889d313924b9c33a869b135e25048f381dd130655c44db888385e224222e1c38707163f6423a8fdc87c7230c26983890716220c1f189dd13b61ac427a89bf13c61c148e0878b069620fc48192e70cea1cca1f1c883070e0e2c49583e3135211442e18475056a3c322e1c2b51e2111461c2838b08a211d4aa58f5888a30e141c3954b1ea90f8e22883e28a53453c23a914888a305ec2a68027070a0e1c1c4838b0a5211d47da8fe90ace52e414d834d05560a5414b898308a23f1a294c17b0a9a009c1c2838907163ed47f6954b05360d341558295052e260c7e584518d620c444f343e38392134c1c3838b114a022c48e803907f60e4442e886323ca223446e83e32e8214a429885c308a24cec33e913313a21a4c4e9445188ea11440878fd8923b0e141c3838b123924ae1c2838707120e2c4f286b109ea27044e689eb069622944d483fb123b442423a91049107243446184a302b6220c48e84d312564cac1c2838b23ee44524d4c38707163d1423a8f4892571e640e484d313ae10c4b12892b1352274405893e2923b07240ba84d32a36260c93f928712aa26a44eb843103b60d7c48e80cf13764b2c28149bb85de0c3ca0f89baa50f009c00f80250032479c49b89450862247421789412242254293fd51b134e27542188927085e271c4ef912181622b1248ec91d125544561a8834d13da255c4da89978d360c641634883894605d446184d30a06220c486c54d0a7615242a18996914b0e1c1c4838b222a11d4890488382b60e141c581c9110622948fb89d0914b07240ad88a5130624348f3847913c122961ea81c902b61e6428e88b3114649fc44088a4a4ff0e141c589e123ef1a4c236490daa36260c8f389a8914b12d4258875d08ea105a441c54d004e007c29d80250a92150c00c894712820f5423c89372a361e6428e978311661d7444088a3082e11d4258447987aa0d7c93f860d01b2220c8fb88a508f212c2461d6332d5e25541c3838b287e58ccb5796390ed212440d6890d036a230c943818d125d4a1eb578387071612440de83892c721de42158945036a1dc4268894b0d4e04ac49d82cf1066213c41b81c902b64b6494389369187230cb57894e918758e43538387071650fcb1996af0ed212440d6890d025624ec167883506ba06f41c48779085606d43b884d109f65b6c27e896712c625bc28487030f0e230c21c860712d55b6eb5796db2f3f009c00f802500322502b6dd6390ed20e1c1c58491035a1a9ca1f96332d5e2434095893b059e20dc42681bd07121de421581b50ee21344269894b12ae24fc4a25287aa6a546a49fc3d5250d24ee1c3838b2d5e50fc49d490d85de24fa484c4d32b665b6c484890d106a2164a0295f513ba13f44b256db8e061e343994fb78a9a14ec2a48543128d3ed61c3838b1f6e11d47da55d383761e12a24c64504e54ebe35d82e6a673059419b4f738ace4ce24c4c03701164eba49fc379127d14662b085bf289207da062c519004a485c1c2838913123d6c062853b0a92574c1c283890a023dca062c385071603142364f85856e0ad480640c5931200941c28019071611a4062853b0a920e141c48f5b0e8a17f27adcf852f3e45442008f5a9ee75b6c7b9915107fe3d6abe5d085054e43e20abd39f02ad5e7e1fc979e840300dc10057c98062158491c81f29ee70fdc2028f72af3f101c7b956998b7e0fe42f442e5850a0b9c17287712f3d5a2e28086a49027157c40949a38ace07ca4cdc6090c0e26364d29625138925de3b887670ded24863cd96988a330e1c1c283d10b2619244cd854d0a7600942a483850a8600641c485f913121464b12951b131a1e5c303863111ca22ec3f388892d16265c21d80c112423e140e580d101e610049bc4519931214ec2a485f9133615341c28543071225dc30489a3087604144cb891b0f2a134c28c49a392ee262429d85490bf2266c2a68025070a150c00c83890182248448d8f8528d65efc4cb84fb13455f1e012801924095f163b88748af8713549e757c1819e5ece0e680f2a843073423ed4210a3911de463847708fa1ff4259551baa3609844c157b1af665ec2bdfc5e513115d9ebb3818caf7b471c45c851ca66b) (ReplayFast.packedGroup 6 0xc449d7496183d20794a0e49578352153c0f4853d0a9607942a289a1126a076c8f383e306f226743528979061e19ec4be81fb204a0a7c82049038c9209b21adc59b207906a60d4899512ea0d6c06f8def04c2240c4ab898112fe0d141a089a10aa625e2481c97112ea0d6c06f8def0c020984082810704ca26644c08795039e4d849958c5b10aa2384318859312d6240a1f1c1e907c50d6e0d4897506b65ed44b0499192f225fc1a3895892db25e44d0834912fd25360f481e500ce153c29e854b0a8a4be49d7894c92c325d44b681a906b607940f384410c2a097c4b091b112df06dc0d7818c92db25b44b78980931b1a4c37c49838f2a181c9a0945092df25d41ad81a92f6925b61b4827326c2215c3f3932b039e25d40f281e70c2a1914324825f019246c448f80f512e201ac0f296cd282225ae204898492d30344a2d496789a606524b2d02f042e43fa4b1d02b042e43d24b0c9571302257e4ac834312fd25760e596a292af07a40f38337067206dc3b98dee835325d44c284390351240e0f288e7ad9a5b1239ac60725e511fe78e82151cd506a621d854b06b6008c1f8853d236217e40d4899908fe4d8c48f895906b602c40e2898b1326181c06883d5275111fe3cf84f10e22246c26484630e8d06a64cc847f06b6153c29e854b0a8a247c4c589a101a214343038789288a239446f88e71112216455e9379073a0f544c987e312fe51bc353870513021eb449a92dd2e4a503c26989590352263a382c34506e111fe2f289a086b703a430f8dee835305641ad81c50a1a1c143c487351216240c44481a9118211fc55e4955842e3d3a4a8c53d0a9655ea4a7d141054e423a4a5c4e3265525263d6923e928f06b41bc49458f560de24a0d041042a3b6a3f1c1710fc524f630c825e92771e4ca2d49398b361e5a49bc72f0df21aec18e492f861228ca496c7710ed256e419d492b9426283c24c8a109253006434987712e26292a493c33b066e1754a304797839e181c3cb492584a209aa491c57b0ab6085c2d1491d8d6e1642486c03d021e4a841ca49098f1a56c41b648c3869e2d12452c5031b15220e2728ac2909b006438b871b0b5120ee0e481c7038a28d23f1c1e903ce1c7419f40ef8392138c05880ee8f2f1e5c9ab47c3839a4eaa3ddc31b04e51cbe3d194c68b871aec2e1470b8f4e077c1bc45c38f365a6a2a6c7a71465152641d88068a771dcc3a5452983b64b2a23cd1bd1e7511de3b8874a8723464c7bd915908023d8a1c5cacf225244441fb913e8713585403a4387839a4d6415943858f222522156d15301620ab40c1437b8f5628ca1b7c889109a0f54b73937686b31d9c1bc40c582ca55d200cc01901890666179965e80330064ba540d786a24f6a00cd7c70031034e0e8818d004f06d40a74025a56e11d4088865f2ea6113a00fc7e30721006600c80d301ae14ec2a485f901a6006432280d680330664069850b06de09d4013801f004a0e1400c838b139a12644e88941261226dc35991f7139a134c1c2838713a61e2c1ac89cf0b6a0f44217843d00d6271449180d1039a4cd21acc9cd13a61e2c13a9309136e0d74269899b06b2272438188c125ce240c33a97bf0e5d0d66269838507120e2c35884f7137a2584b25867508d90666069843909f6382c06b819909f6034c21c8e0b01ae274c21d8923139e266c3c484ef13921c0c1ac850b09a613f44b081c502b64fac23b435981a2033c4c640d7870a0e1c1c5835901ae0dec20085291eb10d661c3838b06b211e41fd8f7f08ea3db2294c4751ea90dee1c2838707120e2c29440d7880e0fe406b4359870a0e1c1c5915d08ea45320ccc35906be546c4d240d7870e0e241c58f6508ea3dc2069c9912d5e5e7c4c8836f04ea034c1c396390ef20e241c58491037a10ac0da877109a224ec1ae86a72d5e58cc2698955129625144a8878f0c0e1c2c19d893c81a710e41b7899103320e1cb1c877907120e2c24881bd085606d43b884d112760d7409596af2c66134c1bd83850712253c4aa894b128a5edc3c881c902b60f542f08f571166228c3e184b101a6035c08887bb2911066621c83872c721de41c4838b092206f421581b50ee2134449d835d0d4e5abcb1984d3129e24bc4aa894b128a5edc3c8850107aa255c381819910ae231c30689372a36073c17c83728a8706b40da818c88a30fec89543e3862a0afa1b7c4d30a9a14ec2a4854311860f8c22889650a02278c27e84f713ba276c3c587030b8627844a381d1031a4b9c0da92ad02ca19d4352814f010626fc1778315124e260c0e6834506dd170e2808385071611b44f18fb70cea24944d884f713b607448f39571130626e41a7888288a30f8c452845112c214044e9445187c6170c452979f121224344b48451093225b2486c3e30b862294bcf89090e42247497389d10d3624a44d7490989a624244b4849912da479c99589829213134c0e884f7139a2724973818d0f161c0c33a81650e6626f4a098902914b0f8c2e188a512ba242448e854d0a7624ac4aa89ed03a24b9c0c686a5036a05940a7890d138524ae48483e3114a25744928929127226d40e891e7031a260c0b28345135924a6492854d004e24ac14a966b13060d3c4ab81d12ae1249634d92e6923b153429d86c90932253c4f581d1031a4b9c0da81650d4a053c4e0890d862a)) (q (ReplayFast.packedGroup 6 0x1dfe1eb850f0a2a539c69f43d78a2214543118f4707da0f5c32480030c8a38ac7a48555077a0f2c6ff8cf90446013400181530b42234c3ea89bf07c10176025804d00b90f5e322864900060fdc1fe8df70796342c11183fd1e8e0fdc6fb83bd1c260f2c6858e4b002e192400181530c46134c3c1877f0eea1db43bd83d70b2227543a38e6319861b3c0188e3d29b657447a243d78006054c1eb864d073215421ebc3810ab616841eb88cc9c0f381c1de8dea9e8f19147a34f5780225492449c04d1125330e28785130a22129423a8cc309c232fa6d1c6530caa379cae88da29e8f1dfc3ba8d2d0bb234fc7a38f491c560fdc6fb4f4988060ff46f14f47808610f4a694d3f9e8e34fc1ff8e2a9e8f10241fe8d289a5b14fc28885152bc649dc1f7801b25163d1c26981b30376063c6968e4b1ae238f469f8e1308ea05f43af4d2d89a606ec0d9818f0382143c28984091a4a34c469683cb08ea05344fa8ad09e8f3d1c6fb84091a413d1e20184051a7d27d64fa875e928f1384561424d81a2093249fc4d525311ff60ad850901a21ff449f492d861224b4a6b82e90ece251a31bc6430c6d3d1615d96848c43004c00d809f010a05243104f1180824fba786c0832f093a4e27096129c1751f46c6489388ea043c24e889b23c62234a6f46838caa157439485c10d0623a48ef882d112537beacd82988d7b1af409e84909aff15ac3778d6c9afb218c42f88dd0f6e47526b4c1710e3a566c19d8eb30d63065c3584cd9add60bb2567c4e12655009e0e8802726e52a663ca863094270f2c6c54a0f819e271a4f6c5e526a127ae271912093d3114c24849e793260532030c06500c127962d985ad0aa1278e3ca936e8ff302c43fc47318f1219ec17f8731273256da4f0c4e12531277e89383fd227927763d095bc93b726c40c749d9a6ba4a8a4ebd4c307e6174c3a649378b6a24da4eac1f9259e161402749d383aa5832224c4492a0d039e073802893a30c2c9f349cf89ee059cad749cd88a6506c27a96549393056c0e49782938f073499b49c5aebe09ba35ec48f1b1a1af414a44378132010c06085710b9610dc2fc49c38002002c09245458ac2219c430880f2432391c3da829b0e4242a2034c5450b0a160c034802886df136c303836e938313bc29281ad2835169e270955c8b4b169c29385a4937f00bc03a46918b0e5c2200cc0190d210e0e00c8382937b0064bcb49bb80325d6a4dcc0192e1926de00c978082d700640b549b5803235a24d8c01927a526be00c96ec935b0064b9349ab80324e422d4c0190b511a3600c868c9353006493846178032185a4d3c0191af9036e00c80da934b006495c49a380324c4a4cfc01925f5231600c88c4933b00649464999803249a24cac0192389264e00c91c28bff00642ff4029803200a22a8c0190aa1264654c8bee8cdb19b425c845c931f00eca57498b8802101c8214985842e3f424c0d01d1d2525fe78e82171e7925f60dc95d2887f14e421f49798f124f52382c78d0e0924e61818938927f136c49f413f8f4e04fa4b8c781293d25861fd9774923f1c448ab4279839e493a096c12d04f123f601f89a291f3162cab548cb806e23e23f1c55b19b11f3e04c96728c371ad4b8540e58032091c0d480e480ab14b402a44ff8f1a23f221fc5412cc50f8e111861a84d7142c465424b89c235fa0cdc7910335008e11187ce802f09ac217824b002e152c01183f126f609ac48f81a9130a262c4c997c3132a13fc21f91b1032909ae135899f123e1f8c0d481e903ca25c40fd901f04ee0f8c4bc47e38496005c4af81050fc5257e28081949227072c3f091c724e62154489875706e51f8e3f18971002e092c4d4879d123e267c0d481fb03d2079449896f512f209dc15a8f928f871e543e1491f83d2079c125930112fd005e00b824b235a24c21adc29f1f25099e3498324802f005c0f481e704964c044c8895f134e260200bc019132a25640e4854f0a7a152c0f28545002e247c4b0826706b640ec4be96a5130a17e4b868f1f207e100481b497d89ea092a1adc99912e2092c0f2854509a613644c987110fca22c4970835b133925864ac8961130125b626c890092c3252c4c2491f835225b40f481e500ce263c48f896104d5247e133898112e2084c10b89a5133a1264ad14017802e06a448f896d92da25f248fc1a9048e25841344017802e008c05e891f12b2079478f80b1130926a6bb281a8934f394449849a190ae0daa4abc7a9247d1f8e0d4824704d1092e4d387e312ae06a41238981134225c44bf89950f1a0d149b0884f24e609ac134824b268a26a2125d2730352092cae189a9886e262a125c1e903ca06a40fd897d132a141c125946f0d4e0bb409b8930934f255c0d4824704d610fc13449a5835207940fd897d2e3e24c2135c1a9048e09aa3f1c9a103d2079c19b81650fc625624cdc4390a051f8e4ab87e306a226023f1c1a913361f8c4b6c1fb12e11f8e0f281e9203e079c80d833702ca0ce437f87e3064e255c4c089711326256417b84df038e4f6c484939b006e0a9c2b292932935255e0f481e712e225b419c876712ad25b60d4899f12e207ec0f481e512fe0f8c4b6897904ee407a1f1c3e31261266e4cd897c933f25f44b0c961126125ae0f481e512d5266e0f481e503ce0ce419b87712c2d25d60ea93d092d7) (q (ReplayFast.packedGroup 6 0x37ec01a86cf079e000a05ac5650d0101ce02780350eda1dec03983cf0de501ce01a83cf009e37ec6d181b30a2a000c2ab86cf0d0223ac3db860d02a62b2c0278dfb00061b3c01a8073020e27e2039c03500d601cc05a4153809e37ec2ab86cf1b4606cc34088eb0f6e183431180350a1e14540418440816b03444e3405d8afa2002027c035079e0f1c03980b51aaa11846f3810f0366000c027855b042e523a01ac073016a00d458d8cf108ca00d4680819b1a1d00d60a98035043e06cc442805d1bf635d465997a880bb054c10f81b3110a1594a3187c100160174026948f00062b6c1df8d58806b01cc05a846102a6087c01881b308ca22140d98de7006a35543e987f12a1900d601a94f915b5054e41881bb1a02143c28a85110eea054c98a800282a7159c0d9850f0a2a054c1118da5100e1edc90f47758366143c28a8deb1c0e0f240018441044636942ad86230a27201c3db95108a2334040d980ed0a2237ac70383c90046000a288c43d01da340401881b30a2614541c685671d5a361c98683d10b0a498472681051a6214444068865288d14464658dd0837706ec0d987750336552c678419b8aca06cc03980b508be338c67e803b0ca6043c288844f08ea33d467283bf0006054c367819b29b514460d98073016a143c2888895111a1fd447491ff1a765ada3bac073016a343c2328b1b19e106ee41881bb2b7e144c2879598838314e42db41bb83661dd43b681bb0ef6070418688f10cea216c379852b0c9a195432985ad0f8227dc6d38d8503d2557c66089e5003a1fbc14c49f78a261444ae8845d15aa35e2478c1c111e21bbc1e48a9c91e31db43bd94ce90b71b240d9803128fd070636481b30382164c37785b500620f2454e85651636368c34088ef11e21fcc3ea880f03ea085456d804d13ee216c6aa4b1b8366552a54ec1b32a9637ea42dc1b300e6143c28a89c3152e2a6c54e885b00e107063b6877b03821bca51dc03129b527de18d807101da09ca4f9c49917dd20c66a78ce9006206cc4188db913e61f4c3f889f72a1a36f24fbc07308be02d24f9c031142635eca7c82232f5120c60d98073016a159c9928dbd08c257446e287831b351f0601882151ab907060d98003009e07046d247838ac61e0a3afd2f105d90f86018944724fa284a1ecc4072d3d07063e08a12836706cc0e089f70366013c0018217078e49146e443c780e6119405a41b396361d7c4fb8073016a0f8423281b3078e0f6401d82b51b9e372c6e484a70ace54223afc75f03660f8464c8a3b10610f864fb8073016a11940d983c70ebe0f644f98d651ab235846a58d55007e159c1ca885d23c6129c51d8d44836706cc67682b519c5070615a83e0836706cc00189f7009e087402e8073016a11941f089bf0fae219c48b82b51b9106ce4fb875f0dde0704287851303662c6c0a695989637374415a8d6493ef27dc6ed82b51ae92966111924493ef0adc4fb4a3b80b604ba509c0310096085403a49f7857635421ecc073016a110c23083d893eb008412149f3853e09d464c8d5093bb27dc4f9849913f11fbe11b833c8fbf4c3c107478385524c623bfc7ef29591d7e3af8d4f055635423afc2af056a36d2306c1532add141631f92e089bf135c57b408f807a023a253c47524210f66288851307b2569c3bf8d608743008422e4265820a09b20cdc1f92b5501ce2878073183e375c28880730336573452c419f947e135c51d419b8fbe066c3ab84a7033e01cc269850f0a220e8426f875f167a2bc4282860d2bba2c6c24c878304ca098c5964265a496215c45d944f04ca28023c1c0730f060c0c596419b83361f7e26981bb0fbe4dca4eacc7109ae31e23efc4d30382144c0d98511029a03fca938a128f07137c03984d30eea27745a289d48337129c03984d309be14145a1879109be134c3ba876d033514163ba88b0894f01cc28880c6833f01cc26981b303761f7c0c78ca10f062d043ba84df0eda134c1d086070f2a066e3a5851100e62cf44fa84df0a0a19d4350869313aa2d0c24c86a9168a066c20a9439094e067c7074b4586022bc23c1c7df168a1e0a650c4d3037606cc3ef818f0f0601cc2878b3f168b05fc0be8d1c89bf01cc2878511168a329c64d84df167d2d1652e8b4509ae2cf23c1c0730a1e144465085fb1ae21e0ca214ca187c2134c0d980730382143c28983cf079235940a684710d26539252fc31b2b39297626c84e519412756039850f0a2231423c1cc1d09ae30923bfc2bb1c7d0f661ec8d75054e352a1ecc2bb054a36c21ebc5470a7217e21d0c0730a1e144428a8c8b191a136459c407387422754039878287430fdc1fe83ff00e637dc66b8d2080e70f244ea83a107fe1dfc689877f13aa0e841ff8073077a335c69240738efe27541d083ff00e60f2c66b8cde80e71dfc4ea83a107fe000c1eb8a5d009e0f84017821d009a0e042878515088203b403987cd23c6558c1ec87b119ae56a252ec3e10efe27541d083ff07ae297466b8d3094bb00bc001804d00d60e0426981c10eda143c28981b30ef61444379814d15a6536423586cf0b3657444df8db10f9a04348f187b107b2558a3bfc77f13ab144428a95a11a5a0fb21d0c3a10f073d246f18e2b080a335c69443a18efe134c0e0850f036606ec28883cb19ae34a41d0817d029a063c52f84d514b9) (ReplayFast.packedGroup 6 0x884109903ca6533a0c10a8f9686db1e4c1b6532786463634acc5319ad82305417b8bfaa5034a0475f5315a1ea088c7605313951a0c0c53f4e9f843e084c74f4be78416143ea42850e93e72fac4f98be6a61314fc2a386c7037549c6381890897af307c5eb8b7717ee30ac9388c3a8a330e0428c52fb89ee0fba426c7a30c721ba44264e0b9c16019a307c6110c1d0a3e146828f0639409e813821721a94be60b584caa5cf3b54111913c932b06d405289949c0f138497346438666046414c46378be617c4321863f135a381c39c86369a0305ac68052f5aece0b12761cec325e7088c87d459f8b3e484a6dcc5151b713f761428fdca5cf139c57c518381323ada3f7c7ef2e72154209ec13d23053dc63608f70a5b340a410b90e4a59f0d8c0cd52b9802e00643a452a18d265c42575cafd15d60be457752938afa11b2946c2eb29320bb278fc99513260c8a4aac9551e3d4a2e16e8144a5130ed401452879326053a93fc5d5047d49f62ea81b2a4f7087c77b527187aa00d28dbd1b729c1410e1b1832f208549a65e4969d174d497e5d7969d1739493e93a948c8f07493c8db8f2d1e861e0c75651b7880246da927d1111fca1e0c8495243a1ae3ccc20390caa46b054c236521f9dee46840119176866b0cd44be448b891611b2908c1430d8a0a1417651ff8cda11b28fbc5810d8d47ce3ce8748a38b1dec33582c4a38717c42f989991ffd470635c8144a3631afc9c65193837a06bc0a751898bb21542121c09f0485460e22b8490a2e71164281471b8e361c5c4f251598ad217e28abc2cb24c11b863c786e0a29b15ac3bd86a4a293026421551418ef61e14236513b87ee4622899c7790ed61bda895c36303663dfe0dd8f7ea2531df40df8494a10f1dc48435121935a1bca88ac5cb1351426e4fb85f6a10f176435f446fa95211ba821c19b2077045469f50378e3a571a817c56f215217da307c60f137a5972707c01b1c1d40ae00183ba9f0f3e0c3688f8696771e9c59d501d99820822108c50f0421406ea6281af2c5e14fc1084fff8d7e06ca7a3c36703661b147a34e3f9c7e3f4a7f4c79b0ed90cb6578832d172d3f76185938c9f6f143c1074fb585b606ca35ec1970d793dfe38b85509ef74f1436085509ee30ecc2c84f6dabee01d27b2c42f26193d2630a824703520d9c2f98da69e8f0d9c348927a9c7b14fc71e4f459f021b5c7c44f179132426a788cf390d9e3cf2787d6891ffd3ab67858f1707f23c3a35fc6c30d7e1542731c2470352187430c89bd2c4539362e981b29c97119437c4e3f854a421a71ec5470d8d38ae37386ed0365384e2e685509c1f00840a24dff9bfe383c8a286d3226d383e36886d722751f5e3eb90d69c0f26b437a4dffa1b2435436790d08bfb27dc4ce85fc9bf71b1c4ce4df78b1a5eea6f5cda70bed379ea42866b05c227dc2a847d78fae450a21bc43729f5378e3cd87489bb7083c4d889950335375e0db81af032137463b887670de92e965d28499173d373e0c581890335372eb5e83249b93188ca884dc5855e523a6dec04329a536e60a2819a9b6b15ec81a4db1a1b20aec7e14d958af236522d2d6e10d9e169442f4da7935a0efa6d1c42b0881366e2b885f89afb1b3c6be96e08183010c0604d958ab24fc26c3c149028e1f026c2c149028e066a6bdc7c1018135e64d8819a8203040407c819a9aeb156c2b08f8c9ae3264c9114d65a97651a26b0c01d08b9357608a81449ab3159401d95a49aab15842b290189aa35d3c24d4d4f913e126a6a5c77d0ede1bda05ac9bd0169351615d913a9a7f19ac14a4d3b898e174c1fa4d31936e133a696c335048934a63888172909b0d8c42681b29a4b022c0274d21a4da4dc4ad34d1d86361e9c37b4d1386fe014c4c44d0f82da342e0b480288b4b1edc2d24d0181420fca67ed417283133e61b28137033533d60ec80df033524b6142892c99e308d4acd4ced8ed21492674c1dd19cb04e40a74ce3934a337e072825e99af09447594cc3883e4c32660c06300be066a659c11d0ce2555a3ebcfe5223a3b6465987d710ce33049989110998332cc3e691e3044a00bc89c97a529aa44c423191469967013411289be99430cbc0cd4c99a8aa04ec22e48cf8ace233a638c563265123d63c782fb0b36501447a86da968b1c4c3a54b3d813e066a59dc6bb2c412c6e0ea931c95c70aecaa54adb87e20fbc2e984cc918b15a446296f695af1ae437d4ad5878a12520f8c56103e1018606881cd238e2384a008a988007000c0304acb80063c42348c0030d21188600186208c6f000c31b4a9d80065cd24fcc003264d27de00193e0938f000caa0499d8006537248ac0032bb123c600197aa90b7000cbca483180062b8a3f8c0031b291fbe00197308fa7000c56b47c1800659d23c2c0032e651dee001972c8423000c108477580065ba23b6c0032ad11bf60018b3a8597000c165468180061bf2335c0030cd51836001942a8afb000ca1b42df80060b7a28ac00325e90976001825c8a23000c48a450f80064b3a250c00324690f1e0019288877f000c4ce41c3800647ca0ddc003248506ce00187848337000c0e1415380065ccca8b40b5935a1bda001cb1b000501ce02d937e806b07ec415400380060f2c01a404fa65a00dca5240039bd601cc0278dfb1b4606cc00184a1113a23ac05a4003809e)))) (q (q (ReplayFast.packedGroup 6 0x538434d831d277e1b9c36486231c72005c9bb86971fde44ac01595d5152a53dc5408ead054a424c00a8f2c94770f3c08394c704e6192c31d876d0e5e1ad432283cb002e24dca85977104d238e416288f1046e28ea54ad6bb152a246c756903b13e2552c55984612dca203440387f30f6e049c2ce80b10af23d5282ac2a52115412e85c82a5200d411e823821722c13fbe042805b1c7203943778017134a38ac12f85d526893e7e020876519bd37062ad82170af63702792d0391e4a085c8d1919523423e0c90790089e4b417482a905b1f3e483c7924c798d72154c3cd89290365315629f92d112792c762b485ad1bd526e621e85fa9187230c6268b1d06a231521d8ce4d13720ec4ad04b2d842e412a461c8c318f20d4c59648c3869a230a7aecfef1eba05fc78555ab96562cd27f7c18102f63fba559d02303ed2ab65568499156512c60ad84b0a8ff1934a3f556b88e255ac23655a98b962ae2268c16b09a1545e2628466a6430ad472350878ef2421a5cac535264129a65f7951714d1045608a8b94ab4b10f4a6e85faab473dc44cc550d8efa1dbc37d51bd8d761bca7f5ca6b05e229b237ac77d0ede1bd279bc5d1137911e68de84792a1a0fdc79b4f0f87e2582a756cead1e1e10042038fea8bef15bc4fb87390bed4efe103891c83e7156c9df81f2a07740ecad183f907f63e32ad1d03b22d210047af555d93ee5572ad0ce4d07d9564e23684712f4e12dcaf0556fad0e199c967c119022a4b3c149556b89761172ab4ce4d07e52a9e1798aa6aacf0bf453f4aa385fa0bcc55145cf8b9e174c1e38e22a20343947e88ae322012b7656e8daca6df1e849b7555d8d265e32726c5cf1c99550693087a10e720b2a491c9230ab6559aa9dc85b2b260972a99cfe9063954963b68fb698eb186c4d28c74a2e745cc23645d18baa1744715551b8eda0c72a8bc2fb1521406e376901a8fdf17ec3cd94c50de518ce31987eeaa1b46f479a54cf89fa0652811c03f299d3c6e78d80152045262e825898b1e41542e34c9120aa0f1e9437954fb8f361d2aa73c3c51b453ffe1b28ffea9c359dc1f883ef0e3238aaa6fcf8102f6401aa6ec55313395366ad3846ca9af171c8ac54d5865e542c14c53aba756299a371d2c30dc54eae9d58a7ea99f00dc01d8f0aa6bb4d7453f54c78ee21d9c3794adda46e2b7271ece3d036507062a081c0a7cf47fc1e34aa5954a29ba9a2c017010a4d142a84cab8e9e110263ac79b27cd22a65a08c75194622a465554c58ade1cfc4fb85f8968732b463b8351168542466108b6f0b36308a7ded091056a0a7c7de5091a1220a947f154bb8f1a25a2856cdf30fd940ee8aa903b2a95397e2ac8e5ea07742b41528ffc9cbf397c1ca501b8dce27dc4de4f49984a307c5f18b0b0fee2ffa51dc46d058a04746f7845c91eb1acc47a49c9844628ea341c4d913910a8e1518682936b005c4da45f18be23d220dfc1bf2075096e12d901aa95f15843da4a5d89c6297221fc547087d2aa638b8aa882ef199c0bb4b458f422d126bfc2bd1afd190e337864291f3019447c45f38be617c400b85509c8700cc721498987022622156c4e3055952960838b98a69b1e3c9a643eb839a0faa39bc7870e6d32a63628ca88eeb0744b8345c78b8e1dd2346c0170d19527e60f93b91811526615a82b71fa94b0e00992c2a71b4e3460a4c3998723032989d31314cd51beb1a9598a8d3566cad34eeb802e3baa4a9c95318ed188604d8620a8c711b423884f708b90cb61968baea8c331e42728b2c9907320c3c58c86a89f513ca3082ff27222ec2a30cb9d060231daa27cb8727223132a23c53f287f006c9334da78a0612ec23649abac9e26aa698c4d108be34c26a5c4b72b4d00666d380191a9543b65d79547173934061fc90ec973734040cd4b958232066a554c28d06710cb61968bb2954b2aa417b8aa496475104b094aed966a0bec591434395da2e541a8834317352bb657f8aed15dd0a3e147833899b7336ca1bcfdf054a423288bd1371da6008c88b542b8d3a267a237c46f058913062608502929f53cc4a75119a2323b52a0fc5ff092546260e984f703253bae4cf91889a4b10046924e719dd639c41fc8e789dd7101c1fd8eeaa83b2bd41a88bbc8afb11a42be8d8aa3ff47fc2385417897211b288cd13d2f3a446259bc4e109c62cdaa04c78b2811504e1a78b7ca78b58b454649a38be61e744d18999278950061e58ec09ef73dec0d9537597e24dd45f053f1a9ee54ea9ccc71327310d161a28a7ea6774cecb1f8c16a75329fc544834527514fbe4d696ee99eb05e40ec8cc119ea499a9f5c79d0e994d5e9ab8c10a7cf26b4890873903654f8e180939118294f8605083eea7b7330493345b18b62154205dc0b9017600a29eac4e309c22c629e9cc1709c230229a0d34114fd4f460fd8bdca75f139462553ab85ee29ea9d4d3592c254e6e00b9376a7331a848f9483199f21afc418539185fa0c0c5f7538d962e0d446255379868654ca9bbc61b0d265bbc3b886b7134647ca9bac35116054dbe38881b2a6c34ee4621535da7722a229acca8f09c22a021a2ca8f068a29f29abd62b188930e658783511871320616b82c497332e641118c80a68b016c48e5341951e0d44529533b869e0d3458c53379c3e3b2a99ad3350442087c76b5335a1aa088c75e5027a04e) (q (ReplayFast.packedGroup 6 0x97a10ccc571cce089410c8f2698db11b463684709e8309447649483125a08fca23823c9e3b3d941e84f1188c60b1a764c25128b131b62438c6c9d8f06cc34886c68dd7006c00e96d7000505ce00d81731981127e3d397210eda5cbc92c82612981007e00f849e8dcb04146de46958ad61b943758695213538fe2b585b69a9f3634ad84c579e7a39ac10e8f1c954715343954a93822a0a62548c32f02e529ae490879b0d2a5f124b5c273290603ec12f482b87a2481c3e447bf90c61b3c6a742c388da0b0c23884f52b4d1cae08282728d0b419c3e4467f8d0a14ac33f401980321cacab387bf14ce192498a47bf8032559c395959914ce1efc2178a8115122a0c74a81f92b56114c54384d507aa2b0c4158a7f04c629da41ccf111e811efe324872b8032559c5338a8d1516166c39587b312d643d2395ca8b14ce0064546859b1512559cacc872b1d2a56ac2298a871502135487d846108be4402395c0192b322a2c53c8a672ace388c3df872b14d64bc4ad5856b0ada114c41c8a8f150211c428083c3086236341f692412bf6582a535ca9315011efe00c95991516299c546859b14f22a24ab389ef14d64bc4ad585690ad6110c2298a8710722a3c54084d5158656ec53f875d2ebe1efc5294839951a19ec41c910294d7299c00c95992ace09cc1e49281154629acbaf8ea51502030c5484aa394f22a34533956726462a3c33d95c295273a941e4810525022a46203847e94e7087c77a4a6ba5c24b944f0c1ad259609ca4b5d2f12d6524c6baf82728e57006437b4723875e110237bce2322b11a9e53982f514d51a1e3b987488c574b841bc81ad25c9185e04b854b84aa59ba00cc01914cd0efe2f28b6e838709845b286090b4e2dba00cc0190386427495a937726290e7e5518a9305ee2a420e1c39f268a0e7c2d685b30032521476096b303ca1f24b9792592b6200c412c825121d2011c00e824720e20dfc1df86e50dd6070cb43877b136e26f4842845d1c9a43c4875811127e50efea42854b0f4e0efa2a5d4851512152c3cd83bf9a7e5f2c53c439f8b5a16d42d98019290a1aecb27839f20ba1e9c37b8a890e16185c34386a7077d185ea4285b30b6a417433a859314f22a3c4f78a8b039a51ac53b862b038604fc33389a4873f1aecb2785ad0b6a5214b5986170dd61c8c385826d048e096412881c320e217dc4de90f71c9a43ac482882310ca0e7c1e490e08e471aecb2785ad0b66521497681c3077e1c6c9f890d08c2f1aec4bb91330dee3fa43d390b917d6152e87c90b921a22f845f8872b2bd5006600c86f9213a4ad4a8693771d2a152c5408a790d26185c3d395892a4a17ec00e9687286238fa30bc6171511152e00c909d256a4ddc83386bb1fd25c64a868a7915021fbc2a5861794fe4bfc547454b98824a0c87f82231d8d006630b86930b5a1c8c00c86171512152cad886e50f4e52142da85b321363a945458a8f10731794540454b8cea52142d685b50b66164c53c86890d2624d42a58a8b14f62a3c542883913de0734413862b14ee26940e1483984c229dc304819910722a62391c6170cea0064a4285b50b6625ac53c86890d262a24547870b13de073431581c30d4f2694136462b8b6a2a2c2d685b30dfe1c6c4db8a7d150e0d2426b92b328a5185e00c87a70b5a16d42d9897722661bdc9bb876d0d4e1ad435c8a79126a18ac30b975f15022a245458a7b150a294c0e484e3253222dc41a966d0332501453e8a7704ea441a30bc5b515122a2c53d8a8f150a185c4f78215039a51344f088368c2f29ec098859304c229dc92c86168c573b2415d8e808c2f1e2430481fb0c5609ac3919030803316b42da85b30b26417400c86e518ae24c430b4c57a90a1a1c00b924892632a2400c867520ba52142d685b50b66164c4988a8b14fe2a3cad98797150e2a0c4db8c5703854926adc83be803341742da85930032185e5f58bed17c21e5c139843117c90066899861720ba52142d685b50b66164c4988a89151629fc53d81cf2d461e5c429884f150620d493995bf00320efc35386b924922a1453b966d289a03a453e81f9046e097aae1d6c91d9125363038c2a8c2f4174a4285ad0b6a16cc2c9894d14f2570c33a86890d262a245458a7f151e56cc3cb8a87150626dc30b81c2ab872534a4285b30b5a1aec89983bf2b7f41742da8a89151629fc54781cf2d46215c4f0c8bb13c22a02adeccc126fd56e64d294828c5718240fd862b10720b42ad8c7c92b9201e2ad5d1fb0f92123c248858d2b9156263d18e95256a419c1318be6828336ac104947d04160504b9c556794ce2a341808a78aa171e9c8b05377a0ba1e9c3b6934594f24c9e53382f314f5483e08c833ca2c31e8c13950b9a1a20adc87c50b1822a0a5a2a6c70b0a9a030a82eca792ace299a82dc64904e540eeac48bec954f0c045534fefad625a4a685cd0b06713d5621d843904e5342e19d82351a15321e1f68c6988da12dc2384a95ab5631a41a58c869477043408790b084d309a41b3948284d30bbc08392c307960f141398269085e10e4322921714760c9454a82bd0d423d541f8910727512a5608382730c8a0f2c51d8325078a0c8c96192170c9610e42178a951eab4c9c640cf5b15012a5696183f11902393251dc3cf020e0f14139863b04d20f2c21786452586485c51d864b0ef6) (ReplayFast.packedGroup 6 0xcce0cd833321614c660bd8f888ebf1dccad146bf8d7e1d7a98ac84b23f60c7a963c769258d18ce3e49485092a1da431952ff842a088c976d19d25e2415a316c59b0c594b860b384ca99c7426c2204643a9e2190a145c28b19c54b3e3898a9ca58f1dc43bc8f7aa5674c3c1045281852a04cc0a6527d837e0532321c20b203a190c287527b816203c2924c6072a3148e678483fb1fb548b646491c4a40f21241ab5185862e0c64134514988da065cbd851338ee21de43be8f7aa2034b3c14a50fd86160c2413450f9a1361f243a74b9b86ce11043a785cb08462e6a87ad6231a7e5ec2339c3fb080e463a17ac67305e90ce61428fdd0ee20ce20a5c137029527e62e992648313062c0c489f89a53082c2878713290a082c104901d0a1e006c00e8d2895db175419889f511e12bae5768aeaa1df30245618c1e9cd7012c2bd8e6a964f2bbc0588a0a95db2bb418182f7164d438e51390b981622c4a859c6d30dae3e3a59ed4830c76097a17acb6d16f60bfc5b3409b81362cf216fc2f505be2fbc17d8bdc94d714fcaa74869887a29aa37ac6a110d118de31b86930de93fae211819a9e7b2d9ca098b6c9b6b15e46da4f11982e4ee4622471f86621c7a5ead28517aa03d2391c6b70e453c3e726925695e317045784ebf81264522752d49524fa296a570ca1d2772289a4cac1bd13290396072819a95372a6c5708aae972f2e5c7528405080e43f2752cf3f08063cea680d2c12b364f82650c591225532066ae8ca095c30bfc5704aa7af6651445ea4a6994d232042018d0094d3439c87e83f721dd1a9e3538aa714d1137e27284de9d2b43941118ebe9cd74b1c2d04dd38d161a742a84c6d88da12246364cab853252a46e94c81a1c60ff486e4c798f8202fa5cbd0e721c6102479a4af18ac248e40fb47f7970e2e5c5788bb30fee2eba595c42301d51a9e3538a68873f0e7c7f5947a963b005c1b1912b0ee23bac3358338952b2cac54a4173803a05ca54cd3192aa129ae9a780c2877f2de41df8b7c8a931d142fd4307860e15240fa4019803225de40a8f54928b10e406193630bf51c7e2ea871e926b143c9ed4921822a0a52480c4fb000d20ae0ed89448e5746cc5b34205840a520a391c7710d6a3baa17acb7b16d20bd45b346958c3e110200cc151003111fe23f8e6a8ce74e449f18be08c5708e412f447f84463cf216fc30105e62fea161cb7727722db200cc01914cd086630f874f01d25c02030c3af16e5006600c80611ccd00660308019145e0b0c10c959914ce09cc540948300c2521498980191d2a3d04ad5825908a604240828f11086256ac06f83d10f92121c90382df27c2582cad284788587018400c8a2f003256640308a671d2a050413095ab04323c44161447b877a3632161c72307a1086610c80611cce299a10cc061003228bc32280612b32299c00c8e952b563c44acc806114ce3a54ad580192c1e0864989948507a220ac1d987c9090e0a14b1b8511275108660308a81087a27bc53395990f56098c5198141018608640588a5280c31cac23f8061003211ec00b862b0586521434a9133163a172c4bb829b079204142fd8fe92756438491686728e5711fc23d90b900c111fe315801908f652140308695226609b400b8b1d0b9611fa315c47b0dee018223dc63f00c10b0e03080190c7e005c23d94850dee1a541e485fb18f20b0a23dc0610c7e006400b827308f6521434a9133163a172c136847f878632aa23dc5f52b321e84315406194ce0f2403085b508fe006414d872b020a1c2c4808a8115164eac23d86bb12411cae1e480190e563d0403085b5002e52148808272920358f4339ce1f21c111ee339927a80c3299c23f872b0c9243c42c9858508f60f0c98992f10ad6388c0308105086209849bf801b07e23202030d27b262609b4030874f07a62a2454589ef15020734b0885e5116622e454788a311c25d7c3d08a99123e001c529875d150e134c480406195122a2c4f78a83039a5844303806111711fc687a8a668e5711fc3958a6688ff0f2423f449fa656302223fcf0f0d92192400b948500320a6c2d685b308fe0f0c24f8f411a9e1a6c87c910112ee44cc13993ab01f6042421890b315021fc45359249126a0a241604a6b8722176449a882f28fd127e00c8a67093e3a92339c5e5151d127e5458a810bca29ac547447f9e1e192424f847f14cd127e1e185b30b5a192400b948500323d046a7869b12ee44cc24f910104e603ec084843115024a4cb05918524821aec8599249126a0fb41448672a493151c634845d08ce4f84aed5185803633041f784bf2a2d440634d913312ee0f0c2d68d4f0b661e9cb909525016a1db400e85470bb24964130844107ce11742338a6b0a0511fe00c829b1d4a4a0487c847f080e387a87cc10504e65c840614f0fab32299c78783c31b1a43d2787d5990c92299c7118019053644041e18d8d21f23d042c2972f25e256acae4801b0ad612543b487711e1e09cc1bc82c103560cf4a544f0f88623c3c5405101ab32299c00c829b020a0f0c6c690f91eae5cba87cd54b250143d654682fb14f53a7e16585508e573a7cb59449f893e1caa878c56d25e143a62e68d9aa1a355f4b22825ea1735b2c2fd509b8c3e315a842c649145d20ae4158f1ca0630fe48c24f65887a030a733d31514e708845394c5781d2))) (q (ReplayFast.packedGroup 6 0x2f8c5e88be9279e2f7a223c5f5088e16d413985f5088e0d842da94d6888f111c80d85f52892186c39c86e70dda15bc00b836113ee38ac63a899f04d9406e2fa8447002e5214af3901a888f17d4223831b2891550621c85fa93c32f84af58bea888f17d406a879b298e1d2c2fa80d514961ae430d84f513c238e422349e181aa140432285f52a821e6c8de831d26d6110452586b70fbe186cadf89e0aa8319142fa831704e52cd618a8272965f2cd45988499165d40de81b8028a3b72f845f58be3128e2fc281bc0210c42337a1c3cc1f1832287c1c38c229bb72fbc5f88a1917ca2fac3c393948beb17d4a24484588da13d421f884508b9338e3c28ec68beb191406a90370bea1d1455d8ddb061e15bc322826d23b61a2c67151db8c8a53fa6edc0d5206e1d1455d864504da0d846ed83210ade1104abe94c505b6426a6edc0d50d4240da671c7df1bb6338a81bc645066517d61b095410be931366368471189a11b2703cb6f16ca2dac5b893cf16e9334e81b82d724792d8e283850b0a1a32c25adcb5b16c632b263fc07d13cd31f62728bb2947f13942718a3e940b414403c4a01940628042708a048b1f16ac2c783d098e731f426d8c7298a7275426a8c7e96bb381cae38afe94bb2974a208b3f16ba136c5aa4ba59226476a526d6131749067e0cf8a4918a628f20cfca4d033d314e26d8a4e96c72d6c5b184e319a52d4e2718b3709323a4c5a94c4d8a0612e4763445197de1144626961318a5571e2718bc8949b138426a8a4cab473a0c1118fe29f3b0d8cacd8337036e054a744cf9d042a3a2205ac9ad0df616b405a54e7a9ce05f4ad155c3a9ce3f82ad1c2a51e59539e152908ea9ab1f540058074a1e743cc79c840521c148e691c8fd6a8f726c408f51c386ca470a653d4c128f5297652e8ca69a03474c68053bf813e535230ec61d277d46260b39188a6df1b04ad147a58f4a2b5a95cc36126dd18ae070862a84b706dc12d4d3b814234ea709c4d31235376e0f38e1282af1e540ab4d3183ca376a38bc9b71a610a3e38b828ea3871e748e14de783d2379a3fec1c50ff9275e04c89d68e630d3c3984bc78f364ae25c9cbc717253c5e1778f16a0a306d40de9050851b2e6c0c0817f1e0d0a2e146828aa8270d4c5be520f868e2daa8f0cbf1160613945f550d3852a483c1494c57832205840b3845c97373f0c869817d1e652bb60d8895e84f32c245898b1504f227f226ec4dd16251bde0588b6e866717ec199848da6d609ca212c48d03350cce1998b9b18ae09cc18485fb0f4255f42b8939d058a1bdca7f83d7002e09b41ba825504a62bb466c8425046a4784a7352f5888242de3a7826ca16b463497a4c5788820ccc1628b9b04e60c241b094ff07ae09b41ba90f901d204546f78c56a0572bb40d94b9b858e0cca4f0c0c316ce28645f194131605257e95683d1281a40aa199c33312be030ca7f83d70bf6005c4f08b9b0ae20e6c2fc957d1332172c13983610f420c3c0ed874b13ee319422f86c7078259625cdc5fb06661bdc4f091ad07ae42d485b95c7063e0d840ed842504da051c040807d002e0f145cd49e193c2570aae3c333026e570c1878272ab87053c0ed8272884b0f442208425075e3b1aadfd7b108da11c48a4884509ea5b4422e55bd97322d9a199c5fb04e64dac1998a78a9335b4422043338bf609cc3d083d72f620ac419082d705aa11041b0826d06ea187c074833282330a5414981192581257e4af85fb04e60754a4c80c102c614040c854998a0211c2a19c5010bf536c61d7874e92bf257c2fd4c57ab3e50cc30f8db118ad3b0e03e89b488ff11fc7614db18036083a158c2b1293236c2adcc081226701f40144e958ed244ca23fce95080a11faadac3c3085556c69608298ab4b138cb1449ff839a27fa5acc4e309aa2d62158c2af05560ac47f34f698ed25a3273acf691f125e7473a4f85822a0a426a2cf851a89329eb3c8ca6ab470ecc2474c5199960d445a84b1f963e31426a2cd451fbd313e6298499189d2c7e26a84e3163d2bf66eb80be95eb2be457e849915e9039e00b83bd01ce11026d1c3bd1b4552061b29480ab13555c2a0955eaaa3073420a411b823600a2889cfd70576444aa75c363052151ee00b9521137542361a6947a9f7305cc9334831864a20c418f4ca7994e137466746b18d620a4a12ec5ef04ba56f27bdcc97194518be3ae862e85533ee415c82a921191d7e3af8f7a8dbb1e4436e546186c24dbc27a847695bf07740a6445195be11443678f4f29d6443a228c451222544863d291209fdb3ecca448fec99331504ad38c98966f2cdca30554f908a0bb2a8cd36907a1545e16a82d706670ccc4be819aaa1b2f3c1a98afca0c73bfc10a9062a9e30adc753c223042e3a9aa4ad54b221d39f610b8e7ca90f2b0c5c2547f832e11a2a3dc353174d49661049259261d039e21580e381c6039a9b4c9f726d206caa35d4870cfd284e3ea8a12a8b312645d5453b8ed614eaa29ca6f29ca2e62a23d46924d9336608a88f0999356d416244778ed211da632c9a90299318666c831e8d67318463286b319914c46988959e9fd72ae47f54f53a15e0fec798445188a23d4aa09c0b111cd4fce15a82b71fe93ac6758821520414f8e74c82171dbd414605285fe9dcb3b9410a9050a72315eca94537793321d2a9a2c66f2851) (q (ReplayFast.packedGroup 6 0x5b621b3c51703b2020c0a68135255a50341cd82ef08ca118c2b98675087a1b241b384b90932146c18a95af002e279c22c8c7b17763dec6658c5109c24b9c97893ec88b3005c24c845925f20fa46138c0d12722dca22cc4990a2e297435984990f221b2428b86c3253211640e78b2e8d87166c22846b3a4a22e7c5de8bab177250749d3451b8ae6118c232808307360d9c25c84990d92145c95681d9281a06c433a843d0d4a2e542a7925513ce02e452e932319ea3a845dd8bbd17122bd45d58353049512e63648517270a07649568cf9029a04cc0bb81b1087a03b425c83150d4a2e54991854f24aa33d44f38b9901722974825807689731e443648517270a07649568cf9281a0bbc33a843d09721acc36e88fb117656bc454851b09c2138c5b0451ba60e146c0e48b328973145c9c281d9255a33e40a6813302ee0bbc33a84b9053656bc3618a5d166e5e240e786df06863b82361c6c9087a03b47798077042a166c97644b98d924e140ec92ad19f20c7a1b3c46508c61a843458366870b2b0c5974077a00e3bcc51d877f00ed02e605c937286cf020c95691f10f221b249c281d919f205340998177281a06c417785730cea10f4629819d06ce1acc25c86dd11f622ec1c28b572096146c0e48b20870b2d041c28c9c8973126461a436781064ab40ce91f10d92145c21e80ed06ce336c58f90071de6467c51d96ad0ac2415ca4792f10b3646721b3c08303b2503424c83670932020c956819d0f220764a0682ef0972114422c44b989322c3a22cc9e30bc25a42228c8b7117223dc470970f0db50d9e2cd8b7285bb1894b0441e3978a2ebc2f28bc8823f06f408f80e282a71fec9f091d8827718ec50d4117a8262b9a072c13b05ba03943ce86490c761b0ca409141022e4c0cac286492902111c00b831f0d8a14442ba8550822f18ec072879d0276192416e86c329024504223891f08da10bc9cd845d00420fbc08b801d29021e7422380172b4e520c18f857503c605240a9825304ae114417640e588da11c416e842f087204ec22380170c92039428183672902074461c807d0102051ca4185751362066c12b87fb04a65cdcad384510e5e3182228c723210e0c7a072c63b0c961924236847105ba10e409d82ef09ee030c361948101ca0f4422891bd032e5ec48ed40e581ca520a228c47108da12e40d984f708b231a426982ef189a313c16b93f12f621142361c2dd02760d9e49b832481cb0d9c07242dd885e04ec223801706c21eac23686c305ba368448f86490c760dd4131914123e61c3c6338ca9256615d43af4c6782a6589c22e46c388e21eac1b0842f0276030c7ab95270c76098c8a0818928c604e40a1958506410b7623684710f560d8421784390276192431d837504c60b742818b1b12de054cac28ca9064230e425dc0811cdd0b76223813b04c60dd431d864908da11c43d58361085e10e4634845309ee116c25d84b903660b746b486c3063622f437583d10a2a4b0c0758db88dd71bac1dd42dd989e0b72361c47108da12e422991411d8e0f44035914913e6376a16ec6c305ba24542ba8ec2989f48f416b978883c70f440f1858b077530e60e8978f270a2bb4949854128c527d66278bee8f07126461c451f8f16147a3aacb7516ee135c5be42a386ca56841f783ed05b618aa09dc6490c9604ec15181d106160c5400b863b290652143aa8fbb2f1e48ec03e8081206d1d56a42914103a2518ca93918c8547192c15140e58292051c04080e48e934d5c61c849925bd0a8e09d846d08e20c2c21c84470546114c281939920350a8e223813b08e2134c2368315063210e414d82ef0c76520ca4291410e9205240a3808101ca247c9cc884502a611743fd82530216030c8778f5b1d5a0e4472b878329920a8a072cda7286a03923a4c46d06160c649c283d11e3a097c7758ce327321c3c4fa91fe82771924325813a83c70f44ad38f1d19321d5209dc1e321fa0f441b2813b08e214042368c81085e10e422382ef002e18ec3c2874907661b142ba912b27511d261e8847109ee11b478e946319325a0a0f1c64b0276320421783232b0a1cbc45e82690d6a0f44b4194628277111c0f18c6d21fa0f4431d879d002e1d243b8870f0276583c63352e9ad2a2b0c53f413b9e3a04ea636c1e319024e6c19141e3990210bc21c92e906ca43f41e881e308e211b46d38c6d286a000c8ff83bb0c961a42974cc810872078c21784711b4e0c8c397947904d20f440018c6ea2e756647ad4c818612111c6408da108da406ea5482c49903192418487ab06c218ec1ba901b2586485c64091412169320680d92c31c720c2413183750c761eac1b08c80898b13141f74c81885e10e4238846d058a369c4cd88f10a2a114cacd80eb1901406e184826306ea18ec3d58361085e0f4480d847108da450427b90b5058a3d5c0c484892b4d406e1e883090c761eac18b836108723bae8a08c4c9dc3551c9e94edd9d42239c20494109d8745cc28194171dd5395e72b92e89cdf4f340e88ec29a7f40542038f148547443c8b590a120f20a8c8b44c759dc23b742008e6e88af008422b941e8d7b363435e413b86ca06cc8ff813b2a9d314ea7f86c7298928969ac8a8893ab27542708c5287430e841f940bd802e00a4a3d80bc943753ac69f4a179436285c5108a25144e5f0c50f45f597ca) (ReplayFast.packedGroup 6 0x28c8b48405234d028e204840722c901de0ec814d026e04d4099940d00ee0114177843d002e279c11f829b06320c54a41832d0bf610c47aa9241114a33c404183850b26070414c82c512e225ac0518343299a4b7cb4a87831eb50d0e2fd85f72696510c8db8c9712a60d0c3cb8c8e870b490421e8f79070a25aa196c6a1058a2114238423f83b2053409992ad281a01dc21e832d063609841bb83b1087e10c427f8e23047e0cec966932323fd13fe0a68137026a04cc95681b1281a3de41e8895f22823b1c8ff927f259a2e5221fc14d026e10fc94043b183b205341968377063601dc0228017026e04d409981b1281a10f463284310762070471191f707da31a4991897125710ec67bc924d07a2450429a858b1d8e0ec48ff871117290cb60ec8077008a005c4f3814d026e04cc95693850362503421e831f290619f41148925046a095405184ff0bf64fc435996b50bee3d548db832c8d671bbc9f344ff89fe1a4c3cd84f5246919f60a68137063e005c09a938503620114632867d1cc6490412f467d8dde17bc37486f118d2426cad045f7a2223b641f0903e89ff4d4c2be41b981f6066a03dc1b9036e01ea03fc7710ece17da03dc11502ed01de083801909fe03f427f807f00f601dc0ec89b48a9f52140cd44ff820a13fa28dc3ed135113fe9e6807689bb159490644598aae11621a1c49912723222145cc3b09ba307a125c09f1521078e2fd94ff26ed06fe554855081070d0c0418af5037e2d6c2a78baf09ce2f220dfca4d17422f145da81e32df5020e28d913880ef04140ec8107029a4e1409a8133255a33e403b828b0876020cac482091d925ec4130833716062f845f18beb2a7e252a041c107270a07649568cf9029a092c1e4843d002e0e641cd84ff13ce10ec1de8431051650340d880771732020c18d826106ee27cc0df97b08107520c18f8e630106097a27fc5f92afa4452145c24b03b2041c0a69385002e04cc9568cf9281a01dc21e829b06320c54162948307320e6c21883c90876279c33e838513520a2c0bc853f0a8237bc1f6428b802e10f4b5a8b9912d60a2c2a98748870b021ca41843d01da3b248e982352d6a239ca0892df2d2e166c27f424b820e4e140ec814d255a33e403b843d0d6610c421d824b04c20ddc361424b85de2d9c1c28b6e8107520c73180171d92474c11c8235123a1c5c12593f11f0a297428180828d8706fcbd88b668d670764083940d05de0c6418a8f55097119f62fd83d72afa56c225ccb7b16e612e4161454f96a6516228dc1e321da49a4aa385e5174513fe996804f1a4a2034b038a1320a506fe94088c9037d12e624c8b7688b31b3c33e43e993e627821c2cb6d15ce4c145bb4367833604549df424ba98e2f1a05cc9212c5e434a03bc077020e0542041d2e7211e3f849c9913c80ef11940ec8083255a053409981350d86119421d824b00ee076404192ad07360bbc231843d01724954a2f84cb06ce0c5400b8b2913ce0fa4a218c2b18225bec6204367887a0bbc2b986750d4a0c6ca218beb1822311458984ff183d02e6232843b049601dc21e8a5d01720c542fd944326ae44fa05cc24b08ca10ec52e807701064e140ec92ad19f205340998177036210f41b3831b26462e548178cf51d4202e21b3c24b08ca10ec52e807701064e140ec92ad19f20534099817703620e6c21e831f0dde1bb4373955d097202e65c581e30171092e03b81d90d261a849d68083270a07649568cf9029a04cc0bb940d0cea10f49668beb1882310c5bb8bf71866300413b88f48173404415290c080ef020c9568465033a02e403b83670a2e020c956839b08ca118c125945f09960e14786831b0dde4fc41de8f4927aa44621c2c43d294e145c041938503b24ab467c814d026605dca0681b116b6116414d8315002e2a544f3913f211e44b47f08099022220847a6424b817201dc1b3851701060e6c17784650cea10f452e83851e1a0c6c37786ed0972146c1258b87175a2e74ad98bb28a372f045c68ba32b662f32125d251253222fc42c824b15d22bfca388aee8497092c5c295f5171d092e982824a89734e140ec92ad19f205340998177026a06c400b8ea113ce05e437e8209253e08d419b424b974e423412543858a2e297404181d9255a50340d882ef0cea116418a838518ee327c6568b4324e10e1628b8a5d070a10f428b8a5d0972321466a8351164512e60e4838d087a4a6445a887f0bf638d4808913f02f6103a22cc517010619d421e8b9517de4c8c67a8ea115ea54345e78bcb04962ec205cc083255a11940ce83670d421a4c5f7846501064ab423191f103b24e1467c940d087a0c7c05c8c47162e278c45b883516f62fec61b819904c22f6205cc51708b101de1b3851701064e140ec92ad19f205340998177073611942318573097202e414d869b2b5e2d6c21e80ed1de64bfc03b40b981064e140ec92ad19f2053409981770a360c6c3528bef0a9e495482589e701722b9228dc083270a07649568cf9029a04cc0bb81350a361acc361d373002e02ea359d2ad14ba4954a2f84cd0d4a4fc438c86ef002e3b4c2a891370aee50dc4e4451b81064e140ec92ad19f20534099817701da3bcc18f86ef20964674111807689730d9c28b8083270a07649568cf9029a04cc0bb846508c61a4c35091f117de0674825845996b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0236cca5300ee27f40e686771632147c45c91c704f22c541878b728cef09e458a8a530f3a19dc36c8b0903b6577a36cc67715ce4ee418187b9162d19de5738a53160a19dc7288b0905ee4ee233bcb0515ce294c58182f327722c245ab8b170abb0664585427990321c8413c8b1714a601dc4fe81cd2c2222fc42c88b911c2256c57394e90c5a166c58496a90db2066472886030c0a157491586771605206658c8279162e294c03b89fd039a584445c88e115ce18b42f28b0a84f3294c03b89fd039a584445f88590c46145c40c8b0516ae2c2413c82f1132e2c0a40cc79514a61aec3dc91e714a601dc4fe8b090e0a0dc23dcc6bb14a60c4ca2e47059612294c03b89fd16321acc3828fdd160d1806a4281b288ab10e458a44518c0e27b2149c95908aa2c54149860f162d0a4e529845100ee115458a843916260a4c586445594a61144586876b0c02188c22a878f0f722c4c96e8b0b235a13bc58c8b110bca0dbca0a47b98c4611545298451161a01dc149c29313f913369a888570fce2224ac680f288ab2c5c266859314a62c543b58451161a115496e91ad09de2c2c58c86291621133658b84cd14a51156529807713fa03445898b150f2a180422a84cd0b2618c44c188e51112106c2f9c3ff1615133603b8e6304d911565298ae716261e5403b89fd039a180494c95bb273e164c7318b0088a3184c30f87b913fa01dc529441d89320aca149c1cd01a210741498a52883b294c15988bf10b22c2c0cc8b09060353a457342938f2218043bc8499161e4ac4a078453073a2c4420e81fb89aa2c2a0cccae70f2201dc0ed89fd039a0c0458a87ab03322c64270851d06f222cc131830f24e62e3a0ccc301162a1eac0ed8e5108a2134c26a8b112f72098c5808b0300ee27f40e68ae70f222c1469481fb05262c3c24c93b703310a4e5828b0300ee030c22a84532606517c2f98b07052609dc78d430180ee27f40e68ae70b362d6458c8e5108a22c0c26984d506022c441138711161e114c40c89cd28be133426495ab160a1de40db92bf104e097c58044518f2201dc4fe81cd0a3a22e447088b324e62b9c228862d162a14a4131830f171f2c045c68b0488a3176c7288b0306021e4403b89fd039a147445992730f4214a41878b0508a22c541318b01171b5ca45c3c42f1619114645c88e100ee27f40e687910b364d342288227161a19d458797c527f92dce1318b01019e03d45b0c06b00312d664fe84e10f16073428e88b911c21794573862d162e2d5e8f38a5296a71c840ed81dd26762c247498b12969b1e443c58c4a9687172ca9745c78b8e37aa5a0c0770876566259bd17316512cce1888268965f2f449e88b66965301dc54042318b8208c2591ca8314f600d453b4a9d9ec61ca47a149c180724fd24b7d5ab274a123a3d7d69f21c1182e20194ec8bab13bc22989c10a4a1dc4b0f457583660b5c54e454b8062448a0d8c1b129a1015e02b80ea85130a2435080d487730ee424a42898c8a512418b8332850f0b6c105424b998237da041c083020a06542808083020a092ca678309290652340b3896f087a1ebc00b82c52d7e0a2416b828704be583c4d2428784aa1c7a125c083020a01dc191826106ee074c21e8431245a42d206fc39b0089020e2a583092906020c2a580df000e154c16296bf050e0b5412f8109033613d4125454b8106154c03b832303be1e846d080fb06cf33641624083887601dc21e82c50106077c1848261086203ec1bb8115245a190c14c836714ba140c7508a6686cf566c38e81711d660d9c305854a81070b1421d801705de01dc21e83230f5e5afc144828505aa0b5ca41810501f604240cd80830aea26942ea4083886201dc21e847b28a6020c47396b52822102497445d592d606cc2ea82429643088c4644af58f222bd258fc5d50481120658f848129bd2c7e7ef8f4b02fa44d257ac795188d2b9696697890a052ac61fe915095531e6c34392cf1bc501960328144952b0b4c88048f5a34223d47c14a9196265a7458446fd85aa1bf40cd4a4da6c230522a5ce0f0a9638f41204a4b8d72292a51dd6411825284e271828a8bff01dc21e8ab088bb11c4236929309ee373c2ff845c8687596c1a1953e92fb11b41e8832d12f91c7e335871f03652786a558c16939305ec7b049a99812584c60f497d9ac20eea334ce69002a3ae22c5c4870b1619a436346878ed61a1a4b8c3d729fe37ea49cc75b0db524deac882231699186e30d92809243019ca2a83ba923b246c7a448f59a4a461a464ce7118e91b8697b86e0885710ac1f9c0a107e625f204fc09f12fa175469648a981165d02452d1971efa10248cc41558ace0552422d55523f1205e15a8e888f2f2d9c9078ae68f07088c747477f81420fc21f9c4c707e51d7e17e82f317e51d262a9896a8e5f01144d4471784b23ed237ec09f065e563c85844979d2a125a2fbc1150bed01de0838105279a01da36fcfbd29291b7618793830ed20de2361c32f1f0906fe40b81be8d674cec9ba467d880644ea03bc10500ed19ce52e91188bef24844648a1a80ef041c03b801889ff084c8244077820e01da21fc53b28c10ec625f93e0870b19cc200915486872ff41a38b08865b121c9b4423f9252378a0eccbb124be51645d741c1826a0adc1c84135a36e3d42051c0a31ebe3e342018f888147) (ReplayFast.packedGroup 6 0x1edc445822f219214b42d185a10d92188c4af85fb21561f2416d899d212a430c0c080b301da0cca05ec07304a241a412b82471b5e268c13280bd13063cc205ec05b03ca01043b280fd028e052441380bd0236066a132d1b304c9268e86487d9236643243ec8265858242242c990bd0df209924c1c0370ab6386c00a882310ca489c1e590a48a27156c111851311b1257e2ad895b844601342a5407380e60794a41895f1d764e04a3a85350a7e0c3c8d84073858a256c798803700e6431c2ad895f1d7651d4a418b3b2ace42244c187d920d24254bd890c9240600541a588089307257c75d805b1f82256c79888db00e6431c2ad956d212a5ec4961817b01da39524afc073218e51f485588d92c02201c07687b700e6431c111855b28fa42ac6e4826c92b75ec44ad87651d7601cc8638223058a2d9a4adc073218e01dc7e097b112b605d44af8ebb28ea520c136830f1055257e3ed8da492b701dc06142658dae2fba039c0731e6219241324959af62552a497c3112905240e09f948280e74dfc03180731d7616141058daf009e0054864863f0a0a535c6c4404f809e24bc864888b104621946d688f2809f240c49790c901da236cbd8804e9117091c128888a91b7022c04488db215d24be6d7863f125e087ca6b9088925f5a7c479c3c92149236e66b90689117386c834484da63e42f2425c43d29ad211ea8892c529f1209e6c392c290330fe490b8099215d1f6e8fa81228fb3041c1e58446869702248e687db2432526c05b834b0f691ee63dc835306a22e123dccae9069e2bba3c7c7551c0d1e0620f83d08eef40c48cf476fa3be211a3a5c7692f891cd63a0873b0ef63a7a382d3f322251bae02582150a9501a60db816100d119de389874c8b1737443a3453d8ef21e0429d94c52d5514e601b94bf26f910fe27c843e89a316a4a63448186ea4402196c571065a111c24042a7a0820a9c80f44818c8a0cb42b785690df20cca196c107003210ec2408571065a041c2b480190c8a17ec082804501f60984218967b07a20c2418b81df06c215bc29e86770e7a53744b888f90b160ed40cd85392b52134229cc6450bf615a42b7832d020e006429a8261086259ec07d86770e7a1e841b085710a7225f233bc7a10612077c1b08b4506cd12062b884310ade1204322847100ee31ac17785db09a617fe2ff8c11033230ac39a8c408bff01dc5618aab2c6217fa196c1070ad215bc33b86450bf61d0c2ae86f506c21cf403b85710a7214d408482610dd60c84196870524ce4f6c00e956a865b363419691fa8e0b15a42b786770c8a17ec3a1855d0dea01dc375832104c20d8439e85710876546436282d72f622644ade46eb890215742b4856f0cee19142fd87430dea03ec084826106c215c429c85370a6a588c3f7836f0d72595c21883d10dd611b237ac077064a46f418e46d9869a0662240c4810cef15c42b784708be701dc18e455d820e006228fc76f0eee1d2a240c64528650b8e1718cd888ab24bc85a437389ce138c622436faa2e4402180c5390a6a385a17ec19509020662149c43d01c909e631e915883f71db48e041b180ee09ca0ccca5300ee06641398ae704f2066458481b114a601dc4fe81fb16261e644b48b8684f306645848a5305fa2c0c4cb8303162d07ee0cc8b090362294c03b89fd235a10cc58c94bb16190666529819923ce2c5a0ccca5303322c648d681fa8333294c0cc843903f71574589419995ce2c545858a5303321794589862d2d1e23942168b1106de2c320d8ca5300d605440d88b13235a2c640fd831b2d1e2c5c5738b11161610e42168b151b7e2c320fdc1fb162e294c0d88b13235a2c64584878d00ee27f40e5806b02a20bbc573837310aa10e44708b0b162a179431641fb94a601dc4fe8b09039606c458991ad163201acb9d978509de1acc5858b11285a179422a41b194a601ac0a882ef03622c3c03b895903f62c5c189831b2f0a2c145848b032496214c41a966d160e09cc4268b0b128e4e6c58c41fb893209e20d8ca530602503c3b8813913d244a46c681fb162a10e458981b125ca01ac0a6815103b60c7c58482ef0526256456184d32882268c37a430194a607ec58a8439162606c458b813900d601dc4fe839d075e2c340a6815103b60bbc5848ae729d22b0c42b87e7111251442f98d1483f706c458b8a5300d60c043628b05281a1e3c529813900ee27f40ed81dd16122c4c17c8ac312ba215c42a87e70a3e2c341d789e903f62c4228fc8e114a601dc4fe9451288a1024585430194a604e4035807713fa4a6ca078b0d073a2af44458859029a05440ed82ef12ba2c220d8ca53027201ac03b89fd00f20c0435c9787073a2c64a0d8b0d162206c458a8abd110222cc3ec8adf162506c65298301163204e4bc3884b0d724b9403595852e3216d434d846305de2c2c58181b116a6257a180ca5310961ae414989590f3624a446d876d03662c0c0cb8b0506c20d8c5848b072cb609dc6ce427994a601dc4fe81cd04f22c5433b8b190a3e22cc93983010db2294c03b89fd16022c145c68ae68db309e458a86d904c62c2236cc301160a294c03b89fd039a19dc58c851f117e21644798ae68603294c03b89fd039a19dc58c851f117e216428b86d906022c5c35d870515210c0636c8b0914a601dc4fe81cd0cee2c6428f88bf10b2)) (q (ReplayFast.packedGroup 6 0x54484e86f9256a02044c9827304da1e9c37d84a10d6e18ac4de419b80ee005c0e8819b0dde053c0a88081132616b4ab895c90b6609b43448812833701dc0cd87bb02a1066e12685ad0b660744ab89343033601dc00b81d101024a1cace8d1d0d6a204c136419b80ee005c040807d136207440a39513033509369c28a5f232502ce03b80b2845305949ef822900ee07440a389c706c610da114c31903a255c4114861b284908a6951813303a255c4126817704524ce21b5c1cb06d6215c3f380f301a20cfc2128c8d09b632d2212cacf09ae322a19fcc911972135465e4229849a1b9c376828504520c6c18c82ef02ca074400b934f0d2e1a244cf923d290609442d781912d6a134c21791db067e303c40b433f869e2b0c622424d863601dc1399623298e4a8c099831903a255c40b287a314360cea114d38506360c640e8836300ee08a4b11824d22c20dba126c42504534a8c099831b06320bbc0e8957102ca0d8c03b867502ee509479e828516da281c5be81cb0f1a241c427885124e623b422b833f1c5608a430a861316ca09345b8445796fa1bfc38e873309a65cec3aa442582ca531c19d4285863606c20f1c22125b106ce21281b2837301dc19240a5814a115c0dc40a581ba005c21e855d014a0ddc5a2830903c615c423740a58aba03740b485ff0a7601dc21e83231b960a144b585cd2afa4afc1218571014a4d4c66441b981ba147c21e83d7037206ac0db90b122024dc423595a708f611c222bc0dd0b9610c43bf959f2622340422d9200837303740b485ff020a11c41cd843d020e0cb42fc85cb2afa005c0f187a10a3e01dc08480fb0336265406dc3230031029606e851f02d211dc00b8105087a10c44e6832d2b3e55f40dc839b20a2115c06d8495014a4a220dcc10708ce0f442448109037117fea6388b086cf535c00c40dd81ba05a62ae9485109503762ae80dd0e7a1d0c287850109ea13ec26985db00ee10f417781692c463fa43ef87c90416222c130874f18d617fa0b4d4850e7a1d0c2878077087a05a44fb94dd0bf20c9418081df04c2512c7dc416980ee0b6c143826106450376083843d0dea037487485cd22b20f4206ec6f5002e041c1b392c1036a05a40b680dd00520e6c1e8836706c610f41eb8017134e10f44be915886cf10f41eb801706ce45644d3948512fb388c4b594d70e150d9e07d810908621d0c27a873d09a610f4a4283670df2588c7f4825f12d6336418b8971af6217d21b3c107003201dc21e836712d6154c1924367a90a03ec08484310e8610f4130910b133a0d9c4b8830900ee0dbc3a4d7b114f10d9e03b8da929460d9a37ac55d077a1bd42a9874313061cf434884f5087a0f5ca6b874904c225f23a4c43d065a55f43a44983887a0d849ce896a8deb01dca9c843d29ae1cf43a184f5087a0f5c34886f504c20ef44bec107087a10c44be491793923fca479ccdb16cd0dbe335836e91b70a7c70f488b8b96366a171c19b067a0b8c0d9484d85622fba40dcd0f2581206610785411525204e2a889a50c551f6603b923f0f5a1ea413942878ee21da428782868e571da416b8a1a8b8f0f549ad926b2699152e415826c8a0b4ad484e9524886f06f46bd804127090f367ab818901850b06963848e8503002c68c42358042004c11a8cde840305ec0cc413f85de0062080c17f0245039e87e92d080e70a94140404f809e40940398215042e3aec1e790c680e7039c852803f00e643242b093d7020101ce03980e787963aec1de83c92156257c86340bd8c8a550c2fd8043086e549cb63936301cd01ce322804f00e63cc408295430bf602f49b18441088e426c4e24073a14a01cc076820080e704fc86383cf1d76040440687d500e60f0c8554201809e409485282c120d204fc86383cf1d76012c10082472b0d04fe08088070f6e2034432804f204a245c09f42c1814e04044068865100a204402790252a56431c16090890fb23aec71895f31ea6091c75942c185de0f341608b66879b0bbc8d941018202431c1e488fd214909964139216827f3aec3ec884d2111040647e88d9214e429205ed723018650942fd40b38082534a039c04d2e7d013e05990c7009e0f3c75d404f8166431c027807321e22564852407381661924863404f8166431c3248daf03ca01cc12c80b3218e161405e813f219209448348247009e173c8578905104621941e6404f80e6095c05990c7017a17bc6d781e504b2161409f90c9009e3cc408086f10dd20944834824704ca15b485283f3215e241440d8812820336bc08095730335099605e80b3218e36bc0398259078e1bc437481e50b0a04fc864825120d2170412389b704ca208c482822f215e021cab44265809e3cc405990c710ca099485783cd902623ca132cdaf1e1d04fe31f85690b8e141205ec019027e3cc405990c7017a46cc86483cd214a206470f413f8166431c039825120d2091c5b08ebb0792429405e90c91c360054b7e8822817b02cc8639343020e161431f850504e6231409f404f8166431c00a804e816702cc05e8ebb04460b0439540b3817a3aec059895f215502ce05e8ebb044601cc1289069048e236440291df120a42bc0598f310ab6046c86485c1045e00242a5411b813252f2059c0bd1d76088c018855b00e609448348259048e36bc46d937d100a203440391df0fba) (q (ReplayFast.packedGroup 6 0xe14018804d08be400c32984750ede20149998fe283eb40240388465234607d422f919483eb0e143dd83db0ca6043c15d803b070223fc28c8805111a1ec422783a3077a45d2038c38507fa46741c283fd201e00ec2008f8907f245940fa91a908c60f2c1de91971df645ec0878475024a01346f9829b19a20abc3e687ed0cce43ec4df807102423a8407681752a42555a0fac67508d60e141fe900f07f245941e5838507fa00ec3f3856105761e7c85f8efb03ea002c025804d291e417c8bd92790c3507d61c283fd0ac210047c482bb1df6041401d87e70f3e42fc08e867107f2459402181f50c36087c750821505a60a64a6989df064e41fc209902d174a540a0fac5610576041401d81f5102720343f9952302451f9e1c283fd0e5244f23cfc10d0caa50f23b7d1e3111a0e9c1ea844a88274aac3b78354824b043c0178475215a04921c2cffd08263ddc204918b0bb60e143cf8465254e4642209c41322aa3ff489387df856a552a209cffd2a86104c8c5817500761f9c8c88463230e0f2c1de91811dd245c408787de8fcf0aec3ed88fe882705d4232845f23224604893872908251f7e449847502421354ac5844c8f7747e444a880f11fd1e7e22f91808f1b203401d82bb1b751df603b843d28611cce00b881a81bb1d1406e472b8abe5a62125c77d04951b760ed86dc88b71e7c22d46c18ef21caa05ec1050179017e02f97a087731b041dc407b835601ea262c0a109891c6e21e828c8def073c28b8c6b00ee27fa37ac29b21e9055e0e681568c670a6c8a4462b83ca18ca30dc21f25e517fe00b8d0a8b9b299c03b8a068adb13bcb82451f8e8a3f8222dc7112ccd115e0d19152884b077427785248483026c120436783321bdc503428d865a55f2122c28d17363cec0bd8fce841b07444ed414b8f4602d2097c6970b661be205fc31704e102160429019048a3fd405f8f1907b2052c80b83cf025e3a420a5c085203209147fa80bf1e320f642038e1f0446088410b8e911faa3e8c0a5947505a65ec20a5c2451fea083404290190abe02fc78c8407244e21748ef845a817f02fc1e78e91025e109205fc2451fea405c05f8fd50442491205fc0852032052c6b983671d2203f44138425042e3e8c8f58fad0b82085c7d18765028e016c0429019008203f41228ff5201a08342af83c51ff602fc9138e1f2a3e218c14d97b10b36227c95b8cb3200902fe0429019048a3fd46b983f9080602fc80090131b9e095c5954425848a10921b3c24514b23fd2106c245007e3fd2097c215043e3e8c0978fd4810b0214083814b1ae60d9c04281051e32041c748820d202d0216042813f048a111c7ea424587920912145d65908be519a122c24507963a42122d017048a3c641459019041b156c22b820d12b63fea145c28b202d0ca611286d725910a2e145855512b5091680b804302960414bb58dbd20023eb446c880523be5d94482414b8c8a406428f8fad0b820ca47fa855f048a021474886232f9223f420388070c923c643db90172a22052c22b451f810a3a443118649202e115c289977b1ff5052e7fd814b28f90ca63249017010a3a44311851305150916122808504463a420a5c43d0c463d5c0618263010a3a440a590170446144c7fd87c92d7e2d9cbd882d30561052e097972f1faa0b1c0a5905c848b192480b412f848a192409742458b0a082c12290190c7e24bc95742458b0a082c169804f26fe006c7f386490a3e1c6c2e683290a6e09147d6412f8a3e0c9c6b9825104b23eb4097804f06523f9a28fcd730ada40642b4851f04b218ac30d451fa55e161428f456d8b0a176c37a947d04163fec169871b0ada3fd41e78e910bfe5ec4723471b8b0a082c49785b68b9b161410582d30e361dcc2e689030b6d17362b68ff50bb635541e78e910062173238dc5db1aaa0f3c74880310b0a082c1698d730c5615b47fa85cd8b9a219c4078fe729e6391a37ac5db079e3a446b9824704a2096430d8fad0b8200c46aa822d23be20140fb829b0c560c04bd8462b8b0a07942db871b078d186e12c8d73025e0b14bd88bde825f0b4c097943b003a23c4378864725e117fe6aa895b202e00c44068865079217361ca8ff48a3f24bc105420daef63eb4a3e8247010a3a44106901701122364322880523be08bc2dc846f865a17e2106cd73079e18fc46292af041a0f1c00c4085810a0f2c7fa40e584c60c3ca3a4085810a234c432948a810b0f3c80b838d020e021480c84471faa088480686d7257a147a042c3cf202e039411080851fa90396083969f07b20fe42374085871a041c1e790171ae602140a480810b9a5a7c70f82171f46039414d826d04e6095c12c837706de5ec2042c107079e405c71c8fe7010a00440208f1907b2101c46d82171c3e013c7d1829b2b11021608383cf202e1734042969f00b6085c7d145cd880e0fe478c976b2001147e1e28ffa88df3c64800846780825daa22dc251048e386c7d644579f46156c37544378c8a17ec0829543017a111c4984425a48a3fd2145c3bd1ff5018ea4294c100be018c6e740c783320a2c50980c686c706540cc427f967a09ca069c70904fe4fe2059c1510166034a121ca5b04860632126c1d1002e4f7c8c695b92559066e142819a82c3074400b8191032a4ab404a8161008244ca0cdc19b03a255c403b8017029e) (ReplayFast.packedGroup 6 0xf1a4cec26328f92666a0d84532d9d26561e58018930b0abc7f8411982324c024bec31312fa260e1e7815092fb479c18986bb00ee4a3c139495d840e520a4acd48503a21f0440944cd8396181c06884cd12b925460cc937913c124e63b88f7e926f156c9c8492f9ba6001a483d23f0881240ea4281d11af123b609b92228f531ea421248c5833228ac0588c22906726c4bd7481383a226d2310c71b0185147e3a294b083370a7c918410383363f8c08188c48337066c74180310b26568caf8880d0faa066c74180310b26568c0818fd7077a53e47ec427d80865daa0cdc10307963f5a081d485120e3f8c4768e83125e016c419827d0a7e040cb4f82211f86066c12886212ad9066e4838fe312063f6413e853f02065a7c1108fc30a3e3f942af803f244e21748ef8e1f0536150429a857911da3a0c497837d10663ea42e0921d2b2e1c8431192d50cf2021435288130eca066c1898fdb28ea091c48248139f5223b4741892f00b6147c7f28f091c36091c409419b8eca066c6534103a90a23b4741892f00b6147c7f2801708060fe42038fe11fb63c240208765013226ec932899302063faa13ed485120e3f8c4818fd90af223b4741892f007e016c419851f1fca005c9c0805f048e09447d489311fb609f420184071fc23c2402080991376329c0818d3084fb147c7f285c1007e241c7f188ed1d0624bc02d855f06fa489cb4f8e1f10ba08848ef92d51f8608b4aaf827d1f6124c62af83f92a0a2412497cf97120e3f8c10b9244920f23b41e78e82920723b41e28e8291db23b403595a3248923b6a42806b106619245b0826d04e60dd41bb92452652161402f825924c22564aa5866b05362a52469c6811d4920ce41980ed0a3e3f9408381051d063c242038fd7077a3f6446996011fc5234e28f8fe5106604147848407118b0f247eb48338a3e3f940828f09020e3a0c0ef88331fae157c21e80ed07b2390c9948089124a3ea2419c0ed020e3a0c1e483bd1fc658047ec451f8a3e3a0c1e58437106648e4458c32d0c3520ce4628fe310663f0c1108b6e9067147c74183cb11610996a4282648a3f147c21b8f088a3f029c4628fe30446234c2b886450c3617ec8748fdb1f5220cc402880b100e477c8f288dd0f6e2414123851f09a60ffc0ca94ef296603b4251826f26d6031a28fc7210a3e02147ef86cf23a9234e4628fe31fae088c4698fe1080a5a7a469c645118a3f8c7eb82230a9202142fd87211afa3f7a462c3cf07920064458c8b1290a111c21e81071fae2314a6b8fe2918b1564741859301da568cae048b1888e22c40829238916310f4452c5cb08dd224ea4181df04d90906a42824090a352140218c7890973634a3e92108d2b185434a484583a2075418e48338ab64df2413c73b0e82143a40dc9851f29205e35e9446902724bc10447e7883e49922a3c4992db91176200922e86cb0a4c22043618316026425b94b50ff6151c22e408380ee020c1b08365064505fe3f3817f02fa3d3a3f3d31922791f6e08788448f7707540c647b184e601dc134461b8b9655ea2fbc5af2f124afa02ec37f00b9099607e82648aff0b6480e42618d2608fa0efc36104c2041c30d857f12a210f4218910b0bf61e842ae81df01f60dbc2fb807719b629e22fbc43d29ae53fc2fd8077065a17e44cc89f71b5217da3cfc43d00ee2a2a338c4e3184117de03b8a67168229e471589368aff2ca408280fb0c36041c2bf801906ee10c421d826103be10f41b0878d0f3e0c442fb807714f25ec43498465032a19c23cfc019079201dc190847b14f22d0466d82d317311e3607685cc8aff03b42bf85cc8edf0ecc1e8457f965203ec30d855d06ee10c413081df00ee10f41b0876f0f1a186c1e180fb06ee10c413081df00ee10f41b083111b1a388c53c857f06de2d0466d478d864217dc37787488edf041430d8431020e09840ef83d128fa5044b5a88e7080e10247f78f9903320ad498e818d02ce17d2366c43b0c5301dc544461b80ee186c54686292d960c2421882610d991c2e27181988d9b01dc21e80ed0b9a2a2c5418a7714f64d3438588de8c5310c430d8b29020a01dc21e80ed0d9a2a342e68a8b15062a3c2cd862923122a1a385d273106648a2366c43b08622ca4338c19906e601dc21e8a8915162a0c3be81c92c61193e083813e8c370c5c38545e7ade230fa28cc609049d11ae3a98938882710f406e85fa87b715444cc89f70e990e161698176824b3c5401d83bd1ed615842ed81251f1e0aec47f8805101620248f188dd24321e347be845f1f123e0c39392150cfe14c429786510c9e1b342f383bd1ed634dc69c91e90c0e55841e58e76824b11942318f89114a0f2c7c1810f08ea39dc44984d509c61134ac5812080e30e141fc8401024a3d7c0388f1507b611947c743db91fe1e3422f8f7c824b0e141fc812507b63fc415a910e87b70e141fc812507b645ac03885611fe200ec0fb880d0fe652b4087846122b50f6e1c283f9024a3fc415d83db1dbe550c0ba910f0fb64a5a1edc0ff01863fc415d803b02ea443c3ed9332843f03fc06141f580763564a4794d510190496038838503ea087c232845f010a466c23283cb1dfe0ef48bf8125056a45121d1c45f225d087e038845f043e4a9c08282bb102600ec999912e843f0ef410f83cb1d19087e03881f51ff2)))) (q (q (ReplayFast.packedGroup 6 0x176c1e78e591c6e21d47128ab186c2329a525c63d0502347c5718d10919b142c2838a452dc121d65a988752c092276284850b0a0e5dfc64a47bf8116143428483ff2e861efa31ec63d00020a0444e8e491bea0ef41e483cb1c22396468494b70aae1b3c8f188cd0446556a44ec63d05021434285889d12c2292c1e483cb1c1a341c02683a710de22441e4975d1c6e117c47584091c9d292e4b0850d0a1637746f883cf19de01341d38873101e00b49998dc692c30ef41e18df0913b25841de82810c7a2274367850d0a12142c283849b1136479444695592eba37846f2841f11d610246f684b718512586140863d113a1b3c285850712c2377424d889b111a5d74700845f11d610247044961913a21de367850b0a0e21da44ecde9077a0f2c7028b8519fd18f600082810072227431e85db1c9238143ac8ab08c7b227431e803900020a04701885d23c623ac2038e591c220f3c0ae8d0891d7142c28388a5085a2d5c2298c94914b1434284850b2eee322244ec63d0502158c4b080390002143428483c31c0622944318e591c4a22b42039759083e227472748a58502158c4b08039000214342848e030bb6218c7248e1d115a101cbac841f1c82227625b8c8a8c7b0a0401c9761000238ec558885d23c6116470083c31c6e176c7174459a96e057421fce37079e33ea000c281087e116431e8563113a000401c896116b25d844528e18800314342858d2b2ec25d740008033111e337443583c5074e348a44ec281087e116444e86451162111c68d850b0a0e0cb41468d2f0bf2345c36985cb0936349c44d91e50b8922c628685090a0e22c244ec89d11972d6445248b1887610c465a88af88a62d8a44ec28108b218f42b18961007237347018867101e232a22cc571087e0a041de83c908b2186c457445987920ef42b8850d0a12142c28388b11c0a348c706808b0d9e126c44d889d23ca23ac2e283e51b2214c4abf872108b122c61e5850d0a1622c4a5b83a7009a341a458c86f10da227c43c85c51162560c3bb8d9691631ddc6c948af8a16141c7128dfd1c3a1b3c43bcd51296d18f6286850b065a21dc1e783c319de377402683a710da21e431e957d24a621f66c785c51bc121de6f482810a1a37c43678877087610b422386f9185d21de2838877088e1be462148778a1a141c21e84310bf62d8c5258cba8e8714cc1d346418c821d0c2fd46358c6a59122edc50b0a0e176a3dfc5090a0e0ffcba341f58aae088c15d81f48ec73a54a174759a46e52da2edc7bf1c0513a645784ec887f041421f43f78a12141c1fb84e8887f191421f80a70bb6550c0d3c5fb03431d8c28481a1034e1d64283936326f6333496b8a48887f1914a6185fb018610fc13947778c8a0a32310c7d901850a063bb8e61050222c471642818eee39841408e5d079e0f0c2b4863d1a1a38540ae886d10f255f42e28d9885032dcc6a082811a1a0f14bd18e151b3252dc43b85c485030a046cc85c527ca21f2140c223170e37e42b38b731a821ddc730871b0c42111c0ba8dc3010a0abc140938a970f2dcc6a08777017a39825b9cb731bf20f2c1de83c91a1a385472e8b85ae7a52da5b9c56712c12d662868507087210bc6154b578a12141c61d4ab18abe554a3bbc7771bf25b0c558415d8a1a142c0ae4b5387f25d32558c7771bf22ac46ec47778eee0f2472e47778eee143446c880523c6558c1de8e14968b0abc70f47779a1a1ddc6a083cb1bf2101c6ec939715634c8404247778eee0f2c6fc477787ba5dbc71643dd8a1a14242df83f907ba479442e8dac81b71de43b8876907a231bc7a380da8cfb19f455891628e031ddc8af427b84f61c04a054b3d8a96520a59dc0811ae12a9617796df154a1aecb8c4b2b988a584c60b4b198022006c63f4b17807655da58ac1cb2dfd2c4e0e88077254601f40408a13102509369ef8163049925964b281e2962310b41e183c515d92c3e9478270961b04e49114b0b8c021c444f64b09a78e16441ed4b079b4a00c4a80497fa3a217aa27fcb0712fd078e96c81e309fd2c1e10982211e4d25965838965080e25fa583c21304423c9c2039060960b428410b902096073c0c10b8f148aff52142bf43dba90a0f6a1b0d48506c12c06a428d849527521454942e3a90a0b8a40cd485103106cea4281b2879b52141e6409ba90a026a39ad4850e690b06a4282c08a0b52142824aa9a90a2aa22bad4850ae91bf6a4286fc86df52141b746c3a90a1b0a38fd4850e3d2b9ea428f368e2f521438b4acfa90a3e120a9d48502a502e6a4280b8959752146334abda90a40aa12ed48504b91bd6a4286f49557521466c4a91a90a3faa52fd48522ad0626a42818894a752146e74a13a90a35ea49ad485126927fea428ec693fb52148584173a90a05ca08ad4850229173ea4285ce80ff521403f45d1a90a17423f7d4850fdd27dea428e4c93db5214ad049e1a90a53824efd4852a4915f6a42857c93b752146dc49cda90a47124e4d4852281271ea42914c8423521410849c5a90a3eda4dfd4851c5526eea42901c936b521466045fda90a17f2001d4850005269ea428aca8d23521434849a3a90a27da48ad485122923c6a4288f08fa752143e947c1a90a1f023c2d4850f091deea42877a933f52148ec42cba90a0b2a335d4850cd51456a4285148a23521428843c7a90a) (q (ReplayFast.packedGroup 6 0x1b5c6708d4d02ee0af4aab82c90406350a0c7c50d0a12142c140844d089600140c742818a1a142c447889110d6218c1d283a70a4e14ca088c4970221063e005852b2a120e9a088c18f080a00041dc84610222357c71784b703ea10fa0c7c00107be0ee40c7852308c21484088838d0502143420f80ad0d222c4421c8549092e38ec2038ab6892f00040c783b9087215240888281092e358c72484072e91125e000818f077210e42a4811105025d546b7840709de125a202ce050222355c1ef818f05020004216843916863844baa8407114a38021dcc3df031e0004286850b085a10e45a183b9114a13b464443df8502132420284eb07be479442e8dad022113ae264840502220a0428485071c42356c0be84eb115a218c6d644c9831e13bc1408111092e0fec2038e29031e00043a29540892f063c2868509085a322a0c7c5090a0e147c24b8b550a1a32d41408431031e326a24bc4970a0e307a24bc51f0502141c24b843d21c5125e14085c50162044420384970a3e000428585070bb6005c2648a470a920ebc2798d6f1c220f9c0fa8e590ad61d8a2edc50d0a0e10c461545c58a3e14342838b490b8a10c450145c58502141c28f90b9167d125e24b82810a3e10f428385d4899314342838b49191a02c452144978a1a141c2ed8c8d0a0e176c651851f167e000424b889d0992560403f92830b89125e28385db0a3e2cfc00083e7083e2d0c2e294430a16141c64a89cb0002227434e91f1036a125a2edc001080a2d0c1dc45d5a1c6307a2e2c2811ade05f4729451f832a13dc5ab44f9885e17ea202c11105020fec2028e2089e70444140800107f6101c2028e290a923882276c50d0a1213a420f8c8b030317543b4818089d3123c7b48490886b2d0c00043b982220a0420384051ca5063e0588a4883031d9c4cc411180020444274842f077215246fa8281022210d40c0818f09d210bc1dc84ed0a12141c27b8501199e179466644ed8a12141c27b8c9a8773044421a84e9075e005c0c782810302354c0008ded237e4a6c1dc84910cc21efc6f097791bea102444e44e9831e13a45ac844089d3141c0c7850d00ee2b220c7c281022210d40c0850d0a1210b421c93632a8237d40c78cb71916179465c41819aa614342848181085a10ec2748b39191605f42778dec89d3066428680b11441060628685090a0e060465a8de908a65d546f241818a0e13a40c08b3e89d310c428390e2886b0a042858507086a13a45a78b63086232540588a4689d31434285843b085a2d1c64480b1148110d6088850d0a12142c21a84e9085a13cc65744e98a12142c2838cbf16c613e42178c95198e17ecbbe8cc4886b04444b38dec831f13cc0b381d7031d06060bd8dc68223000414083cb077a0f240c0846508c604446708cf319f65d441ee41118222044c7028329aeaa3802089c15d096e21bcbab8e2e822300b400085730a12142c2838d631aae35ac6b38d5f02ba044c088886f0a5619346a4889f115a0ca424d84ed1a9a1b2439082bd0d490fde15a92028303000423282810002118c1fb8d670302040a088c50d0a120444952867e87ef05f472097551c650f76a5b815d1a0d0a061408d1086c3197c088951c85030a0468f83dd1a660fdc42e888d2e8a34ac1b08d3d080623aa1fbc2811a3e00f41ee8d332a6234f41b0c3611196349a1eec2811a3e00f400084611a565d1444888632bde34e428f8d3d0abe0e521b0c2811a3e00f400088751a7a0d84699851f08c234e469585592ec65d121b0c0010502347c01e88751a7a15bc322957d1a2e171443d88ad0cb60fda140cd2f077a0f2c66e84b71a4507d63ac9330800318f40008361050234bc1de8d2310ee0f2469c400186c2000414081f508be1b4c21a8e491c820f7470e84e92ede33fa274c361077a38146b182810a1a558c2ed8872886b0d840fa845f0da60a0443b843509d219fe1de8d5689d30a04ac185db114110d6140836103ea117c36988770d9e10d46ab8001050214242838cf31c12384407f872707ba37f415d8ca70cfe05d427488ee8da70d841e48001050239647228e4f07ba38941de8e0d096e5dbc68344b78a16141c401815c83eb0d841e482810a1212dc0fa8d6b1c6e00bc15d87da83eb0a040fa8d631c5e5d7444a85db901e5da20fac2812b06226c446975d03ea357a25bc361096e0f2c67d44b786c20a04bae888d11d20f2c140865306c20f246838cff19c20aec4204435877a0d861b0847087bb0ff445543618a12142c283836107ba01dc21a8ad908a62b4221ac0770a1a142421a84ef158d0f761ee80c3149511b604c809710f90d86140800106c237d46f286532eba223447491fd1b8d0f76140800106c237d46e3872909fa14242838c3b09f231121b0ca4b05020d841ee8cff0066358c236976118e238bc42e84b723c649dc0ae841f1c090f761b08a4b07ba233467b8ce1050200f42ed8d070a16141c638976110c633ec44f84b7296a126c93b86d319ce10bc2e748cd919a0a021eec281119a00041ee8d088e8714342858507093a226c44f91e310c61d0a236c0011c92358c70e803d10e90d8600083611c92292c07f801700820a046b1803d2ec221d47178ab11c390d865a980011ade0d841ee8d5a86c3292c07f80170082329c1b0846c96a70a0452580ff002e0104000803d2ec2) (ReplayFast.packedGroup 6 0x1a5c322843d02ba1b9c39184670031057634b87a3087a030cb8c860104ca0f442328161033d03ae21786450f4610f437c86f306ca010c6de83992ed61c8a06dc0170c1d019e3248a2f0c9210f4a938f57062e0c6413480290f460f440218dbd0c76520c66f89df0d36531a032c793162900ae21e802b0185017e35083648057192c015843d1eae0ef421783c3078a1f9c04c9275093614fc47c83bb2546121c56d83cd14a6098c06d402b8c9618ec1de8189087210bc1e183c5005200ac131806507665e3c191832502861b140338a67087a111c131978f0646050c19282ef01d6017cb5a8dd70a020d12075ca532de24ea2033c601002e4a3449c86a32d7d019621e844704c65aeca938f5702ea0bbc00b8f1d077614d429f869100ca062c3368067037a097c418824305360cc425c954b1f325b9458b4067a546299cacc8b9880cb575c951806680570ef40c483c30c9618ec21c842f078a00a40dd947d087a549c7ab8447290600ac07580652bad03ae95183cd02b900aea418375087a3d5c075947d088e029cbc7818f079a153c3068167005608a414bc309195108a61908a8117ae138426a85e6831f5e3c1d9843d088e23e40c795d683770624a3e864b0c7610f4a938f57077a111c21c842f07860f1401480a70126025c04a827f06ea06443e088f900ca0eccbc7818f82860c84269843d002e583c27b850122562f5c50b81cd169a5ef45534065877614d42a08065062a5a2ca31406580ca566421a8309031d06261e2801882bb56640ae8b9916dd019e540959902b900ae7508e06805318ec32486450f46005c1de842f087200a4015930f133a4c346378ad72b0a0e0c24d86010a220bbc33a869b03761c6412493f108c20e2c8ed8c1d1812307cad98c24805700a47b287a30c760ef44e48439085e0f14324843d002e00641b286e70d2626fc34d8697225626dc00c82ef0c8a10f41ce80a71eae549c1dd82972f1e019c9d4826317ae285c55387e1238e220445c878f28225ad4015872d17b60cfc6128c072f8630fa015c1cd07d614743c58c3080533d943d1863b077a272421c842f078a192400b85350a7e163c45e83b3076e02d43f3869b005211a469095d718ae2484422402985de1e8c3488535087a005c29f93ef0d6e15dc32286c909ee4a7c11495270052419c1318065031100a619396bb087a005c3119483048e08d4014802b09921c7c533941113021704540822d00e24cf440e44c9a3b63ef45338e5f2d6a0a7c75844b78c76180224dc9f70fcd125e8fd8caa88db00c47424459940228fc7ba8a4e889b268c8ac87ee84330864136444ba43652ba133c1df00ee0af4133443f8dde0c9221ac2d50031000e08383d1021203ec218800311a2153a17fca6314ae0bfc52a44058a1e499a0f4c69d086a1e74280867703d25bc4a5041e98a0210d43ce86771bae575c33381e9278e0f6c2028693087e27f40e8832505d510fe15e82eb92ba0baa21ac50104e6101633381d50f420de4b8182bd27960a5a1efd1c92e290f7603b826c81831d140ca8105018107d64b581f52905030632287452bae1cfc13981d506f21f0406084468773091c0d489a4875b0c74103896a874f19dc752427b955a2aba000c00104f50b7600082dc86d700048f4436180021faa194c0010f950bd600088c685e300044604281a0ba0bd4140897d0ebe2db41788b6885ef26d4107428196ce2f8482e82f505ee25f45ee4203826e240a0fac7170645069e3148a2683431b9c2e88ae70ea216420cfc6930cc61dcc3d186e705de1b2421e8017014e10bc21c80c31eae549c13289f907a2010c6de846310664b841ba819f2aae32843e9419fa6724fc488c819f06d627546398ab4831f2e64479415d8cfa1c02089c771087a030c29a95e70bfa1a04b918dd704bd04461b797b0821715ac3bd85508003042c1e181110226000452c8e448227000467f83c5021700040858e04822300040858e05077a37a2000c15d0222042c00081131bba118c194411b83b65032089c3bd078a33bc4b0850b0a0e12749f288a08223042c088867f1aa504460888105022600042308111023625146b7842d0226359c20188a48237063c0858d57071a044428685072ee606846b7844702360544061937b09f22b220d0c10b1aae5dcc08988af0216355c2858507083e0ebc6ad83f91929063e08583c51aad044e01f81131abd05762858507148a522a089c50b0a0e1274284850b1136227c44688632a6e112a085c10b02ba35ac08994b723c62174a45415d8226042c0ae81f51c89057608985670e85044e0898de9034e044c0858df1296e080c088410b82ba0f3c0858e49096e3422085c10b02ba0444053863f086a52c445881a10185042e0ae810b1c7618fc21a818e82bb0f3c0ae420390da21e4236921682bb044c0ae8de9034f12dc677415d8216157c0ae8403071e21748f188eb08b105760858001007e0e5442e91e302ba33ec2308d02831f044408280a71c76550c32281a682270f2c000810b08c638bc25b8cfa8217110c085818f1ac60f2c0898cfe831f042c0c78de88217063c085888f10d6080c25b8cef296e0f3c6f842038216223c43583c907960f72085c18f0a1a1424285974506c21134225800b021614bc32683ad10e621bc3e2889f0002142c283849b1aa635241e48d6b0796))) (q (ReplayFast.packedGroup 6 0x2034432803f023e43dc020976b0365047e5b08ec1079610dc08f90f3079e06fa08fc645023d08465b08ec1079658f20dfc9630f5d06ceb0290ea832300ac1e8418d8c8a0a2209ec5ef067d044e93a81d72f3649dc0c64005887204f41d980052e0a1a5c34486b9002e11842a88493078647ec0de87a515ce1f2449e8892800b04f40c0842d000a5be49f096d50ff606cc2a7852109120f5a002c191022604f41de800508760bac1c584fd0185064609e8005077a0bac09a8113827a0f141f54005827a0ef4175842d078a0ecc21c81810a2e11cc4bb81130f5a2aec91f8461281a0facaa181911d5a3d6c15a8005057a29e20c8c0ad27c25b543fd81b2822725dc09e83c50876005c1d983b5079a064406186b30d461a3c15e855101be044a0c8c19112ee1f641914191827a0f141e691fb08c2503455d81bf032205941a241bfa3f611842928767157625dc09e83c508760ed41e680c30d66254406f82bd0bfe212a089c951022606fc8838d0f1b0104f6226843b002e116c35182c1091e1de43b884e90a4210d40de81b51b1a58d409e843904220af414c82e3102a104a108c44d08b61a8c274846509fa10d46c68181090e550c00b82c10536123c3bc877109d21484175847305421764bd6849d2dca00ec10884eb091a3d648ae914f2296132482244eba146425c84c8f2f204213262b08d12891b5554a444211836a094410842a18332005c16085b9053610b4175847323a60fbc0438e1f053612742468f2b1e5e0a847a1448dadca0a6c0bd88212221121e2268435027210e40c0842d090e12341f7449d9e163fcc7f694cb265912369b7979909d2119421d8e3f25860f42002c49d1142227c3fa8863000a38fcb5d4005a95a00141ca96e4890f113421d801708b61a8c160848f0ef21dc4274846509fa5e649b78d8d08720f3417585d91c7e0f446ef92d10536121c09a954b2d620662243c367110a0efc7b0445b889a13a423284fd2f3210d409c843b1b1a0f340c0842d21520fb422d86a705d6030c190960a88b710d409c8a80889b118455d8f54886b124424a846119d9104e11b826e87d72a041edc1dd28190f5eae784e8879b4dac7aa418189de06021ddc13927610ede94f82ca87271e6c48f438f8076543c03a438381fa269a14ac071234d0a461489345052903e607c809315f9044614d81110561045616382c5022a0b5414c42b7856a0adc04243618bf211042e5874e85130ef444582eb25ea0a244ca8d9b0b9217ecb63807703be0cb6a998324851b317ca268cb0851317ec4ca82890d42029605282c4823f104c1758549048a0cb41468641089a1aec08f86f9067f0f3c00c411f8bf2172c31a85fb0e7a0f5c2208017088e0a246d1845f21a606dc1cd811e85d710ecaa0864509190b9e8e185f1064509162a483328377025c13f418b919e02120b9c173041d05b606780f5268e519207fc393244902f62b0853880ff03fc05e807f1f8a1194042816d1f9903fe03f83c91f8901fe07f807f1fa503fe00c80ff079e3f4207fc2451e0e03fc0c583f90375062e1228f0701fe005c02080bd29a63f0c7d385c10316018c6c1803f1c3e487414d829f06a63ebc0cc890f12b22cea0c5c593031509165b08e81079e2d847408fc3080e00e42af80bd1b5a5a7c70f88db10c2206c14d82b11f5e0d2c08386671f4e09449c094750a6a163441386a520ce2c3a05ec0bd048a0d8a05ec0bd1f8a01fc7e982e7020a00fc1758041079e062cbb58fc904da47ac12389311f4d0bae5b08e8085cf02f47e28fcf00fe3f4c20186491fa2188c173407f80fe0062173c55f071e218490c85930bd21cac912852d1f923e9caca8cd7103502f61218fc907923f447e783cb077a3a040a88fc71f9a0bac19f80850df21b3c173949108e602f47e983fd0e4e539422d8cac867f3f341de8fc707963a041e48fd108c63f2c17397a485d70bac05e8fd285d70f247e883bd1f8e15e47e683cb1d020e042aa85bf05ce5e94a488fcb08e6569c2318faf010a1b3c32a822327f50b9e1e48fd107965cf4740424381320686021920480ff01fc1e7881b079606847e2407f80fe08a402d81070c8a090ca7f85fb0b92083c7f4833280ff08a4322807e84530964b5c407f879e016c173822900fe15bc7e881e505d627147ff85cb1f9242442a483ff1f9d0bae39f85fa85cf01fc02d89df020e542a121c64508dd08ee39f8600845310dc78342058e36509c1288b3d258506ee2338fc883430cb421b861b1e0e5a847e4418b87963f1440d924482db19d415882c70cea3f4437c949682272544359816d2c86154411d93b2817754f453a40118226192417780110d26044c21e80172ebe18dc05d411385de5d7c2ae8272817714043cd87470b16005c4d782728023140405d8011002e062c177975f033e520c139879d0c2a18043868113000e07a434f82e7040e0f6a089c19f0f3a1854300975f23860bac1038113237d067e9e380c108ed063e39d87410c01004628080112de202ee177975f27890046177818b01821404baf84770176004400d8205135502ee0e993cb002e02ec0ca418b85de5d7c62e8a9e82bb12649dc41598eba316a075c15906c1036e0ed81371b3d019e367803b05763564a6d880b0a5e237442040298c92036c43480670052005c075815d012e068490b801882bb) (q (ReplayFast.packedGroup 6 0x22e4bdc91c716f22fe407897b328a21aac03781a3034a06a2112d1e7151508761a98456838706fc61041a991ee20d403581cd01da134c2808bed038629845a58019248e0bbc18d8b2516be09140d48791044e1b6c5a886750e964ff20e1c8f7106a01ac545924700322fe4177831b03520b3c6238af504ee1b6c14181828353089410e82d0833f12745f1419d9c6a308a0acc9ad0df503ae1af80cf026203aa05dc4d302b202ec0ce84db26c62dd426a8b76833b067408284d3032a05620cec1590176134c0ce81952a4e520c1398615033e1a043ce841703861f4c7cf95d71bae09fc0d4831d003106a62888615048e06a4174820705ce24ba0e1d48304e618543ce819f0c021c34340843518ba0a646eb82d304fd0676269816102b102ee269819d157602ea0cec19d0177070c05d44518346515a0cec19d04e6255c0ac40bb833a05642698a1508a21f649a78b7b15762e9c05d84b312ae2f32259c4cd096511460ac84510ea9136e0b3957488a3273c53a419d82b2134c21d875502ce06720e1c4e116ed05660e18b5d0876070c5ae84d308a22bfc26d8af715760562228c1c316ba134c2738a1501622aeca3b854a82b327ec5288aef03965cec0ee87a916f62bec2f2815913a22bac228842d15e505665778ae90f720564398454b974e28542168bb728da10e45e644b3885a2eda0e1c70b079a2dda079c37704d102d63d3831b0169003e0078b7709a603cc5b6932b09ea51da079c00f09ea03cc503819916ee2df40e18b6706a62dbc22bc78b08ae508a0e1c19916ee2df4a0c88b9238e03cc5038b6f24f601ac533831502a103ce007819916ee072421e8b7909ea070c5be400f83322ddc0e484d316ea140c0078a07087a01dc5bc8b6f127e22fc42c81df16da2b0c9b682ef05024c4c9d58b6b0d7659a2007c0ed03322ddc1b3800f0f321e445b68b7b23ce299a030c0cf0a95003e5bb8b6f16ea056c0e4897309a6060c28e88b7116622e444b88a3238e03cc0789451034a033406780cb00622dc45b2800f07a61d3c1ce84d30ad212cc3ad848500c115a64b9810f0711003e0e4851d116a21fc45988a302b6060c258840b081a043c2af800f10ce0e522a5c26316c915263ec8c108a8f388c35f453b8c8a1c8a29bc2231dd908360b0808101be0204bc78151008601dc10684d3062a0bbcbc287d909ee14ec33a8537158630cc62181cb2a6a214c47b87930d521b6c2c983d1005609ca29dd4d9058914e624c943925ee151a29bcc1518225544606420d8102054418a978f03a25e1429989d10fb201dc1068a0b146a28dc51884990a6d0836040820d02a114de06f80432482416c5cc4533802e2c62106c319062a0bbc3ec8077144e28ac299849914465e3c09c971b010201f40e88077002e284c106453385de2b821ddc16707750d5e39483568a5f3e6415a96928a57226478b811e8a0f11940ca44b58f32320a20bc79d11a50f561ea815b0a0e5e2c25a8757114e221c20b45078ea61d74b1d85e08497092c283448d802e123205ec4010179149e2b092248a47088484f4521836a15fa034c1b500d1098600b826087e727dc1f9451f81fa4b4a1c9c693072507a606081e888db00fc23644ed836e13b222ac1d508a914368de86f48a17051c39745098f0a2b2a0fdc1fb0c0110ae0db842a85475b5415142dd8c4e0b72283d53b126913e68218aaa829704bc0a541638ad61cd2034c16300d113ce10b8936816b04bc05a44ed83561b0a0f3c1e715cd13ae54982c489d301dc19144c9837e28aa24ec1bf1431124e7c681250145123e10292a8891b1a1c345942a89131e2ca7e44878a2a56b2239d23f0331116e40f8dd2889b1e6c8de43a796de308c60f8c1b09322e6204dc273074e1e8406084770a76575c6eb809b04bd0e9e13987a1278e5aac0ca8dd7074e097a21ac6a105890b6616c854e882716ac2d8410b8c72042a1f5c6150c22184ca1f967685d71914175844087af304c21e8a1c876b01dc2a543b38796409c083844682930b4c0a4438b82060abc5cd4387858e0e1a0a4c07d0292082412b8b01040a20621c3cdff0df221321b0c31316650cd6322896485eb040c157908085c7222417a42c186024bc20c4c815066a09b416083330ade17e42e581890e9d0b064c692cb035e15a41b082c105c50d8696581af0ad209b430f861b2b690cd60ef844085c7434413642c183be09b43d082e30a6e172416087170f924dac1b042e38bf215c422382c1902a110211dc73904750a860ca92ef03310146028933f291508460ed80db232655ba102c07d0102343a04dc9a3262e026caf68255066a153a0dfc0b1033106ce37b883b1661047e5b08ec1079606fc87b81b321c22d84760811f007e041c136824704a241c410280412ed624c48754205837e2d84760811f020e06cc136825120e2091c87b90e10ace00fc79c82112a0a386a0dfc11f16c23b043d981b321c2041c30d8205086e09b487590711e72091c482882310ca3dca0d9c64516c23b0408f805b0c92192c28281bf008210f42178439036506fe08f8b611d82016c324864b0a0a43dc21e862321c200fc2178439036603dcbb5906f21d60fe4acb41b396c208441c3411f823e2d84a00411f96c23b041e78963023e43dc87088fd101a21940d989191e7106ce5b08ec1020e0f3c4b190e111fa) (ReplayFast.packedGroup 6 0x1dc31040b99732003a01ac173006a020406f403581d60a4c18a831b01722e54324842f03b62bb40758293062a0c6c05c8137061e1924217817304c61eac0ed814700fa204c1e290a90482496421c80770c7600d40728ad513d21af43b8899b02a6512c48e40e58ef62e543638601029a266c0568d6901ca3d220b4c2b502690536a3f84690a12130c7ce891c8173053404080b8829b03ac09b848d06360c3c14986490f56076c1e8868b281a05344ff81330e761c446c540b981d604dc3d5831b061e0a4c324848d01721a2c34e842f04c6496421c81db00ee005c035814700fa0f145898b0909a6118427a965902d21ccc0cc8bd7142e07243c8851d23922f52075c3c907960e640b983150872098c3d5830f0636076c03b8017279a191431d83bd24fa503429992ad041203ac0c580070d162c22075c46515ca5ec40cf88e701d5062e17e8199074e27cc6318373022e570a0b9c31504c60c3c0ed8077002e05cc1cd80c31eae549ca6989b1085e273c0b082911066249c269897082e70a4c3d58315063601dc13280c3032205cc31c89c682d32454984824081cb04d415a8eac806b067c5f18bd1165e2f745f28b672c9a3ca41fc80348173191431d864904c60c6c18a8bef16f61eac18781db002e03940b4818b028e01f4040826507960f1440989c90c661a7458484610e76124430086c70a7e02e4b2b8c0503470d1c0cc418b80ee05cc06188c511cd05ce28095d72545039613187ab061e076c0728521254634a20b4d6b52da60f2c132969312aa101c61141598f4e05620aec2bd196503f607e8041281e1b8a0a8c19724da5714a3440eb95d22e045048b8b17062e245bf81c901d5045e08b8b668293071c26c9548826f029422341258032020409285b50032479cace4125803225f4a85807d024a005c84e8cdf04be00840d79286824b4d0c2824085ab3257143f8404f879e013c1e5916c809f46ac0929103026e021400b818b009e05740a49064824b0bbc1e791ab0442049209bc3cb026e1d9483283cf2356085c0a8415d842e221415a94f482a349148b64137879e46ac7c88085079645b4a458867101e0fdc8a341258a56046e37c8b7a81bb158475140a58aba077c0b4811b137203740528077089a0c9206ec43d29fe04944dc871b0be613a42a980dd0e261c44084817312d503764dc811b01ba53ea092c9b9020a03740ca411b93721ce421e87450a7a26fc0ef8077064a1a844dc40b58ab6263a04dc1251f1901be5458077145201bc8d68c49016a311c3c387d9013628ec609837110ae066461080d789ce1fe204dc077145201bc3ec8199235a312404d8c352d1e308461e80db17f20d740988224816b01dc514806f0fb206648d68c492e7613bc61e81c301ae304c18d881480df06c408d81b1016a2fb47288c49062a076c0378077145231040e6809b186a107445988b9107e471c1bc876902a22fe409b9247125a0ba40358c0304ea114407a41519882026c61a8499036202d45f68315048a047a05ac1b1188201dc514809b186a02d46238af5093205441878bf902ba068c41b415d9882026c61a84991452057447d81a391760aca0aec2ef280a09d4154943882a3310404d8c35016a311c24c829b0362036c16f811e816b06c40ed8077002e25f418d919302a2053c05a808104da315411c899280df310404d8c3500de304c0d48bed132e068c62382ef02b906a636c8341069e07446018c490a02501a0d1c06f1882265c623809b186a1264609811f03460be40e889d117f101be620809b186a479c623849900de2fb418a80db023e09145fc406f83b601bc965837918921d9c1a983490332300c059942880df31048f38af5188e01dc51481cd013630d4177806f18920d4c33d81990a720606269816080df01dc62091e7188e026c61a849900de06640afc50102c101be1778a2902ea030c037411ba3ce311a037c1991842070c271806f1f01026e545811b0fb2310404d821c82372a2c0af8199030246b462086710352304c08d8e5107822fb4b2c86bd08be118c4a741a983322a2c0c091ad188219c403b8a29038a1e6456182ef02a201ac61097bd24f506060af8a8b043a310414583c107b5057e54580771452057c62087d9033246b40c08c49187a06a460981c301ad06a60af8c41151646b462487d90332077403b8a290186070c67483db01b648ec18a83cf16f22fb41a9895482bf0874545815f0137140404d415f844e2a2c10e8077145206640af84f5187a308413b86b915ea178445c91c724f601ac0a8811b05de06a213bc199151601dc514821d02be308427a8c3d044e073409c8495073a0f549fe8c2c82bf066410e8277187a089c545851700ee04e4a4c844127fa5e1c1d787690ee22bd4b2c85e1088622cc45184770e9a057c34e86a128fe55f49808c0284ef114c234422795160874269809b0ce2066204dc13900ee07441ee978f029e1ec4187923b013508765458c49043a134c27284d703320eec61e421d844e08746098a3b2655091617d8b78843b066454581db19ca2a2c03b8a2918920c545f6821d1841089e5458139162508963fe842d185906a65618c128347304c36c8bed2d2e28ec0d182ef002e123c54541a3ac362fe417c8a8b132e311a037cc21260a304c112821d18920734269829b188e2bd428e8a8b116e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8407dc11b16d9000e21891d300ee077c09e831d087a224c07d8023020e10c41e8823f000613143bf8249039d08fe21e889303be04f403b8587075906d609e81b4806700cc1ca413d827a1a84082824b027a157409b8017047e0aa41418b290046041c03b82b38516299a141c023087601dc1e18d8d166d092e09e855d026e001c3a580170aa610c411f91d307622c2c15487a1027a154c21e80fb02120b644b541e580460414709413d8d9a04f403b8a8e827b04f40cc9419117e21648b381df18120664a0c88bf10b2459c0e4843d00de169c3038431181504f609e878c8373127c60f413d820e006403b8a81026e074c0ba829b0046041c21e81b9000a0554082882f263a03ec449813d1d5a35dc091413d800a008c0e9843d257e173c8dd854f027a426c64341b9820a04dc0118107051610c4927415389465b8c26f84d915fd03b61118f8c81071e0c80a40238106077c011807714fd008e1e480a50506008c07681df0f3e10c437c82ef298e10ec0838077087a046ca0889250372181c0a98c188237046c5b741b9a6a24e1c63594290689054e21d8607129a251c618411b81762b0c53840ed850602941e4808300f3531c6f140238f1a0ef41e481071652008c041979900f20414473840908be3a8203cc3bd0046020c03c81ad2f320f2414186f9086207946a785210a7e0414128839b08a60fb45024023804610ec03b959904660a0c1e494c7014a378a041c023087601dcacc81df020e11ec274801880470a0c1de8431014a0f2408380ed02361b240a980231cce52940ef810509d206e4169829b222e020c7c190bb11ea52748e9907c810710f42cd806e80470a0c1e48107077a03b40118ef5234645d402684dc8047029414183c9020e046c36480231df21b4408f81df010606e2011c107079202941de82830236054c364807701da00c412596ad004659fc8bc904f00161b4408f81df020a13a45378f6705920b4c9e1801484970ef4141811b0d92092c08f86d112be45e2125c29b036b077c0dc415381da469490f82bb2015046e1de80a50792041c08d91a11dee5e748bb411b8566077c14183c9014a10c408d843b293e10f40ef843b058652944928893048e01bca6396230212041408f810700ee03b42f28f110f360cb4b88815304960a6c02383b1036a0f8c47a42b383be0a0c1e4811b0876293208dc10705de29cc08d428385660a0c08281df077a02941e4843b020e01dc165846504c21a849e382fd2ca609ec36c89908597077c03b843b0c520b2c269932b14fd0b2e08282fd014a0a0c9e383bd0792029421d810700ee0984b29959885070acc0ef83bd014a0f24083807705064d0411987d68507005c159810503be15cc1de83c90876041c03b846505fa520c14182cb0d921a6c4df86b3063a18744db86728597077c1de8077064636345a042b3820a141a154c1df09d10a4627781fa85172c8414441fb815a0ec41f792630ff6153c00d802103f50a2603895fc85071dcc3b5877910b618644de83250d1e1a8c1dc4267812e099a13cc56103ed09de08680b484cf185ca418b1f06ee1802122c2d306ea0ddc321424188c60b1211ac2d328e908ce03b877d1501089e5cb84790b9609e411382250c8a17ec23f944901765d7c1b38f3a844f02945cb4225820e2e5c1758b9708f2172c217846e843b0c9c11941f5867e0f240858311062e18cc8f38a7883af095455e41cf8bae24f2009c01b002656b20e3c0e92b69042e1e7810a836b3bdc7558e7282c7245c888410b800a0062022c983000b001403b8649166a1924377856b2c8e1bbc3249323008a1bbc32480171c46058a022c6ef0c92001403b8045166a4c8a022c56b000a192437796470b6e16041e79303079201dc9c2827303b6011206fc7f9134101a60e581cf144d011695c857c800b192402280050f424dac377856b25e20f0c0ef8a5f08821c4c10c40058dde01a432483c9021601145408005026e037c0ef80c31235037e08584690dde011471f85830b02388c3478d7f038e4b9406f942f036a16bc19b41c78742130c0eb410b8dde011471f856b25e22a041e781c71afe001423084650a06042c25e81d786ee0b2a085c29b026e550c08541c79afe011454080050dde04dc2b58abb087210ec21683c9079e118427792f11c464c8c1f6829b0186042e4648ead2a965b946b28215131501163248273038e15ac37792f104d22a0400b8005087e0c8cb2385470d4210c4022896b23a6520c00b81371e3e47bc11a8951079204d206fc0170ad61a3c2a885830b021a84a178377076d01a699186ef21522e540fa4045820a037a002c045000a1bbc2808017172a42a40859322808b001421f80050dde15ac02285b7002e1bbc09b810b038642a2022c1d5000a1bbc2c28321018a4f2caea95d728a900160028543002e0af4377856b07920f3c32480450b6e151c03487bb064503ae00b80431065001632483c901d6075cbcd84fd000a375c2be40eb820a1bbc711856b2c8e0f0c15e844101d6087427b9257216d087600b95d72aea151c19141f5802e042a0e3c2671afd070e9e38510835f0c2427541a98f16138423e418b8ea61d7431840c18bf6030406141378c8a0a2409b417386861c4c359415392d6277c0fa410b8c8e042a0a6cac315f1051e12b8cf905ed03ae0db93ba81cb) (ReplayFast.packedGroup 6 0x79613186451b4206e400b800723e61d2cb79890108be1c3438784d107961d2400c8245092e003cacc8f24817334a405c41b9837210f4abc41c38a3e00620dcc1b9031906ee0138018837310f406195d70c8a001c21e81e90c9200a49e38f570372075407586a104c609940bf82ed28fa0f420dcc645000e4fac38981c314b610f40f48029002e520cb78845b02fd063621e8019004e030a0bfc321006a0c7a089ced91daa044c1fe8ece829f00d441540ed800609ca06cc309137502660768e7881234c4c1408b7d0b864eaa039c2c900e5008e01186b2811f023c053809901220a8204cc4071841024620384d3007202444ce843903710246325863b00ba3b346ca9597266a16fc2e08ecf1d524afc2d78251050e48f2047c40700ba38c49f2886680bb053c86a813722860174048910f07b2023cb5a83d124f21b7a047c05d029e435409b9143011e44f4048910f080e07948a291371c3e0a6c7de83c522361af4230912f08ea306a047c4d3011d0246047818d0205023e081805d014e05fa02ec0031e9e017413e8f4f011e000c0a790d5020604dc8a1910f0abe100c89e8091228a118489780991dae24341f0932502ea40f414d8fbd29825484ac4409980063d3c233805c8123040c571910e811f017404c80d91d6e053c86a81030076500c09b91430376443c0489075072e023cae58e1f0e42451414d8fbd137e15146b692650fce0c04208911b15ba40f20ddc00304fa017206cc00300ba09f40a790d501b2443c23480911c3e5a7c14d8fbd02ba205c1e296b481b30174001827d08e10176081805d221e03640c6c465228a4a9c1d140d980ba443c1e5814f21aa04dc8a180711dae2a0495680310006449c89e95af298203648a282bb23d9036689e805d221e44dc021814f21aa04dc8a18071224e005c23183bd225e4be4b2c911b094a11d4649405d80ba024604b9217037501760a790d5026e450c038810300ba00f489390750122572c8a283971c3e023c9e0885d08c20a943c491df23ca44bc1188905296612bc256832b1086496a02ed13d20ea053c86a8137228601c48938dd5007a0e5c42e886123ca4864a7194b3095612a48ef80910abe16fc9e0931b04622414303872501b2473c1b588e511be2224939883f271e093ca2b865900b9053e08182af029e063470f910e829f040c0c6910f029e0abc201913d0abe0bbc1c38461264a44ba0a7c18d221e0bbc8a18645044a053c7a7820307f6449c2e58871070d08960c6910f168a040a101c10302ff05fc1b1418d840606348a1420387963b5c1de911b009a5a0408141e582060f2cae5910e81ef26d407b41bb80063d5c6de910f01ee5ad4922414f886e450a047c44b072d009e0f281d1004e059428a808f002e02048c98b3b04064c7401080970c9618ec50d9338804f079441581bb0466079403e8017010226c4586822b044a074404784390c8a464c59d814f19f22b3c0bc853f07963b24013809914d2134c08383e88377079421e80171676464c03e80810376204a119c1e5005212ea112c22504570794047882b050108960f28439044a2c3408f8c1f183612640148c22844b12ec0f2c43d2586524c0f28645085e0f2c540960b25f608920f2c08f0c9218ec325837b036b4f141cf92b50ed906061289482811f10e4842837b011e06040e88c4318221e4c21e8a2700d610bc4e88c2b172625a20c0c4391511023e21e808f13de10f4842808f1456188c1bd83d703020c0c2e6418183022b0a047d085011e0dec21c843d0c8a188c035842f079607940e89193161a05844e88a9909a6140408f8ac3036a09fc4a991d323710796842808f087201ac0f295c52b32047c0088a83169a4e520f2d08506f601ac4888a8314fe074e0e693dd2509023e0e981d106f6053c476864902f216349478a9903a6074421e801700b60dec0a7864929063d0412b88ed18aa091c14d81750c8a01fc01380412926021c15f8123058e20643f68833064e477cb5d822b011e41b2013c017004e020421784f70a35074e1bd948304ae3d043b281c1058e074c0ca41dfab32047a0e9c439078a4c4c08f959908c225ba0e0c05b0b6a1e8c28241b587ae305c07881cd23924e8209ec0b127b104ee290809f0a9d04ce25e85028237156c2cf410785ea0aac15a807e80f3041c18d81b1023604cc1e592a3023611941e494c700f21e8c08383192c4604dc37986b5003a277c1e5813306262b7c217813b1552140a09dc107063201e49c28313063601dc35891d304fd046e3d18079020e0c4c18c813a80f3041c23283c9026e01e4083831908ca046c18d82ef2f6210e48ed40dd8aca037208dc285020d0426a438b8a820f0f2472541058c5e502207dd3f10205029616a956e8007193c001402382e6378a001c6cd01f6008c00180a51586134c00340fb80061a4c59486cd01f6008c56184e30332029407d802315860794269843103a649d4082819281f7008c00181df027a10ec03b801115362b0417f894b0db229e2011c07703be29fa001cb290aba005c177843b03be04f48ed8109020a06d4052802300ee03ec0018005038201dc0ef813d063a16cc2d686f108621aec0528107087a173c8e988e313ca1dfc12e828f29ee08cc9f4400382360414052802300060a2208dc07703be0bbc21d8105014a008c08385930006)) (q (ReplayFast.packedGroup 6 0x88c02e4067a75e310a02ac1531786137c5df4051866e254201fcf13099d002601c8009020600fc332805d0796156c01d805100aa432c36b8221055e1f8c1838805101a202c40391df0fe620f43db83052ab60b2488287c9206615ec14e811b2116047414c8327086e1ddc7a1907325764e240914055820600ec02e855b072a219c407805500e6019c0838e4680e71914449406780ce0a6c7234067845215bc1e5800308c2065c17082070476379ca85966480ab0ecc442829b020e1ddc0a84051a222148c86b403f80ba0f2c00181370ab6444401f839510ba217c40887b700a240fcb69857b1a0a2214311829b054a09b4849824703fe065a028c1370796444401f839510ce203c0ae9093054a391a004c10300ba00e41e58067021e015409b855b222200fc1ca885d23be478c416888d011a01cc88e857900a211d484983ab089e0af433382352a9a00242988d47048e087483b408d826e40fc25383c5223901ce09b92790f9201cc8494055820600e41e5805d00ce043c02a855b0442371202ac03907960174081806721ae040c01c83cb2196522c433880f10ba478c01d93f7021e000c21b87771e662acc83582a500aa0f148668475074a10441754067a262442409b8523219d00e605f82a100723b2c2328ed31db6019c081406384a20a1a01cc0bf1cda043401c93352d6a04dc76c808f021a4cd409b8ed900c65ad405f8e6d00ba000c311808d1d520944138824501b23aba01cc0bf021a01740d5880d10ca39b401c95ee817f000c0618175021a01742ad8ed3017e040c0338edb08ca3b2c230890d1da1019e086805d0576018c03340bf8006030c0b08ed5017e3b640608ecb08062a02060c0bf1db2000c13e8ecf07fa2a0205fc0bf000619140608332817f044c08680f12d6a018c08182bb054a3b6c75780bf24f20f42078c1031da6043402e8113026e3b642aa86c92bca201c3db955b1d9a00ec49185a31d2e03c4bbd8ea881e3043402e8113026e3b642aa86c92bca201c3db955b1d9a20148ef857b1d2e019ca3e87c91db6091c35d86ed120a03c2089c0291545030600180c0821b04341e48ecb000a3b6c5718102821b04fc75e40f98c9207d407640f189363b3a05fc0430536000c232810301f20a947578667070a0b4c54a88452a4102362aa85c10c46165c001808d010e3b2c136824725b60dfc125408d817e164c04680d9854a040a05fc64d0006188c2c98eaf266a5ad4046826d05a60a6c12b848104e5021e1be844480c70174001933504425ad410b808d021a018c12382511d5202fc11581371db24a5473685c100ba156c0fb8805101a477c3f9822f001a021cb398175024e040a05fc05d0ab652e47654063826e3b6402e855b00060a1c0318e6d265a202490c845d1d9e09b4325863b07e6520c1ba80d880c751f414381371db2000c0788271017e0dd41bb8309062a148410582090b122f9c4dd85350a7e079431588511da62b4c55f80630856044a078c28704ce3aa409b8ed90006192c31d80290c0210e40f28ed304fa3b3c078890523be201411940f1814e000c0d0801b1052082418583091c16277413d891301e10796765933708060fe476a91831d9d04360469335026e0174b5a82210006043413696b500ba088499a8137011a0434a41803514f1043676c8003048e094475492951cda01bc014826317de28645f0936506d9023699a81371db201742ad96b50006188c2cb859b04063aa40f28893048e09640468bef045a08fc086822506fa0dfc765824b877a3b3211fc1371db2189c312855b19d60bc437f89bf1db6378c32882dd13660892116c0030fc203c450c410d8cb2195c7578cb31da1023699a805d04425ad42ad8623026e3b6431286270b2e166c44982470006080c0f28e6d1d52023418687c91d9a0dfc08682258b8220043ff8805104a477413c410d844a04347574225861a3aa415e81031db62b8ca8186531d963b3c76887cf2952531ca14410d8caa1a6c76d408d848e000c09b8ed90c46080c0f28ea919d6089404682c905a63abc116810d0cba1964178410d820600ec086954503ed08b600187e1109e03c4adb8a36811b04dc76c85c119d61f24766837f046620148ef91e3100208bc11689050012023438483ab07521ab4171841a846704dc76c8279045700ec0814225862a2a32101c25102760a1c1388bef06ea1e9c18889bb0b12027a0f2d76d1d5104ee128828704e20c241ba837704b6162409d41ab8ab623649be8e6c80ef1cec0b08711018e04dc350873b02c205cc03b80c305de1dcc3b387711e9a44fc4d48401224a475c58540b9831e2c2c48d4007817200640038693000e1a8421e80b90a5238e496581ab04c6001c40a81e5259a5a1c6d581e9aace077a0f2d5d5020e29e205cc0070d26001c0f2803502fe2a3421e89ef14ce192432282ef0cea06e421c8a891502073420a8a851b5211ec0a18ad501720a2a0f2c6a1000f19240a78006817318ec3ce842f1615001e0f282c703ca19143a597171b42098c8f9879d0d1a0b143358007037210f41ba8309035e11549858cab1c72589c2199599017107960f282630c8a368400b847109a647cc386870f09a207a41ba8321052e19148f9870f087a005c38684d10d0e1e7453c81112f6235143e995990866589a0f4c6450f3a247c158842f0be9) (q (ReplayFast.packedGroup 6 0x6b404a86e50052090c0058645005600bc5cc959928de29e4b078f7102560452017c1b9014e2ddc2e68061169a5082005c00b0872006406f803503720644956802e801710e400c80df061606e4005816103224ab4afd951514ba010c71392552bf2092c6f782408017002c0728ea0805f010c185846500d20b14a8a850301c647bc3378dee8017006406f830b0536002c017802b00ea00ec02340758ab619143118e871d1e54449de81f0808f156c3118dc12426201c3db95110b423a6c2bb80ee805f002c21c802f0032037c14d803505de191477e8e8d03e220343f980470202586403a8efa808f191477e8edf0c1604a477d808b1de1002e01580df008e002a03ac07108ca01a4713400b853600c400594f90f7a201c0f7400b9ff20e3c0058d64808f00ac00c80df06160a6c31180310ab6025c9098dc1101a201c3f987d50f6e01d42d080470aee083c4e18f9a81df05e410792a32bf500be06f829b00720174311855b020600bc0398e6b0056039404b903481cb006406f80352a8608cc0e880692f1e03ac78e40e39c4e59f206fc029003200d44ec8f648183302c08d8c1118120344a1180ef182e1e440d88c14817b0a9433440b7833210e40608b2b0396115c06f8c10811711841494089937e42a202cc1b10d65014eaf493550275005e00c82d10032087c00c8037071a0f1402980bf002e09cc1378ebe802f0104009822d052e1d94afc920b01c6016484d8a5302ba075451983830ed2059c00b857c80a700640728013242d00de19f89950032022486e80371e6a4fdc87283c500fe436c01d808b2052014c279824705a2224a045c765017a41b4045948301b651d2045c07f0076091c48291df100a07dc15a90ca806f02244ca80190312439c9fb80a7006e46e404580bd20da03fc12380b7252903fe07f80bd80b60944ab69483076a004a045c089132a06248dc90e721ba16fc9fb902903c64df405e85cd1a6a20140e28623102247944499559048e07f49ff40898116265400c976f033641b4044813301ff0624873906d0b823cd401b93f71126188c07f852715e2235c8ef8f8b068e432a099c0892ede3cd4113822f037e1734449948303c610e4325800700b604cc202422f804e224a044c18921ce1704bb78f35011200dc9fb90e5048e4a54117829b23be209440295ff03c6095c05b83c521b60dfc2bc87ff0c9a0b3c0cc802701da2c6c0ea89fc859f5dbc11383c51e6a02c486d811f0d7a03c423a8d4b21bd02de2e08089048e08bc8ef88d710461f7405b87b506a6432a0cdc99500325dbc79a803727ee439466b8eb32052078c123857b2a52014c16a408b932a00640c490e72106022cbb78f3500fe0a94996880510220b3c8368cd71d6640a40f1819a859f5dbc79a818921ce420ca4e90ca8337091c0fe82d481172654841801927ee43740458f352f4641b40cd82cf007601fa0cdc19b10090b3e0fb82a500fd066e4ca91df1cb6432a045c9950312439c86e85bf0702420c9fb90e51b6e00dc8dc808b03362014406880923ca1f7490c9559059e02dcab2922f0bda034438181c501ea189c31293ff0fc20bc42bc86591001066e9fb819b21950b561e290da85a3009caa142cf880222a20c2cc1f184a023c0c28bfe859b088c82442cb9dce39cc2008ef6852b01c404d829507fe463a118cab91522034ebc8854e805b1704044802d00ea0e243e687d123be20041a580d30461080e10192a0851b250cb0887610dc109d6068924884c312ec3ba41b389321aa424181a5036508760df89a882af055c28e413d838a04f20e3c61f038d06b60d68520841b0624b7941b183120982027c04f1e01000635780008257191458e40c383124e6204bc223160d01a60d8842f041a074410e938506320c2c17782c5049a025c12e824d014e09d4165816109a65e3c3ec81f901862b0c03481a7188654d4032885301a220d414640c3a54604ac3ec8549096a030c0e6811a8187147445b88b9106a471c16680c327b23162165c0ed037209320ffc64b096d072e31181a703960f5a0e4c1c9038a069a0d9c3df2f6503060ff86f7018206ca137c26f11250b0e1d789fe8553067c5f7883921663e1a150c27f1845062632285fb0c8a04dc0c480ec822b04542a7429dac0e0f2c144429986be033c1944297808256b20e5c24f2c2503060e580c0851f3a2c4ad8ff6850b0a7c7d9413b80e24682001c003027503f6001957880d3000c0344017802e03f20acc01702b10a0e00b848e824b000c092427f8006132213ec017082506ce00181b28313000c0c44205802e08120cfc003033d0866001821880bf000c02f427b802e1d8a13cc0030ba909ce00b8b3a84e3000c1b3426f80061a52136c003120d099e001836484bb000c13f414b802e052a02bc00300ad096e00b850a849f000c22c424b802e4be2071c01701c508fe00b91208477000c59342358006284a119c0031ead08b60018e388457005c9434225802e44aa10ec01713cd080e00b892883ff000c41d41e5800624aa0b5c01702d506ae00b85a882eb000cb38415d800609ba0a9c00313e105460018a0c827f000c50541278006286208ec00313dd046e0018a1c8227000c515410f800628f2086c003142103c60018a228187000c51640c18006280a05fc0030881023e0018a1e811b1acc01c40738072) (ReplayFast.packedGroup 6 0x23644049219077a002c32286231ece45dc22e916e814300d4a414097950210e4013803505de527a045c1b1118501962178c1880c31b3c5bd4027804e0062029c00b0c8a0b2a01fcc8d021e32945d780d10606018201dc19924ba00ec5d98303195900ee0cc8ac31106093c0e98c90804f192c1e783cb00d6006c0058645007600fcb05829d1eb6009c36b805b0a0a014a01fc03f085e10e40358aa5016d009e01d863b0c9600fc1e783cb004e01ac00d800b0c8a582c0328a2f036900ee01f9483079e0f2c013806b0036002c322808b04a200ec0328135131a0cd4a3b403b807e10bc21c806b016e00fc1e78027087200ec4c68a2f0296016411b90270fed00ee0138199007e10e43118b91289e0b9462e803a811700fc21783cf0796009c21c806b0036188c092808b033202dc5c8944f18ba0ce401d408b80161914b05829d1eb604d436b92df271a0a0c960406580161914b05829d1eb61b5c5bd827f0436008a01fc03f029e2a0201fc263000e1eac1e783cb004e10e4035801b00161914b05829d1236140c03286fb0df204bc95a803f0a7605bc0b8823c80cb002c3228f5b0dae014e1108b7a80473c8c79483f91e41006e217801a803b002c3228edc8037007400d800b0872008c029803500ca025c26984e304c20662032c31905de069c6158c43182203440458064812f0c641778ac31816046c60a80d10f225084045c1bf24ea4f7a029c01d08720bbc02980910115025605d961c812319145448a7f1586134c1018a24811710e4029801d05de4d74029801d064609a421c801b0c921914acc847b0ede1b14b0788e303fd014e00e801b07a60c241318b2314cd008e5408c1f05de00d418c949f181202dc6118ac300d612642698c1b02c204e495693b1018d00764ca8019003a10e4324801b0536474c1e9806b004e024404a8023012e028400e84390c920244013801b053601ac04a83d323a6008c04b80ad0442007421c800b0c920244013801b053601ac04a83d323a6008c04b83350c8a014c04581ff15320b8415f40a18016191411080a2812f002c05d800f04e23d145bd4023804e066421c81c900d6002c32281c1024a008a04ad54b006d0246013806b033210e48e983d3183e2dbc0478c19039205b49428bd3238e098c0928855181253a4611401d9502006421c80270332072400983f10a7e01ac32483d30016191400e82632702008e4b280a0803b10e41e28027033201ac060811d24f6471c42a9167003a4b440e08d8d2626077a00ec00b0c8a008c4b280908037025400d8097023e0f141e5806b0872192400e800b014e008c02d80b7044e02b4325850503fe12841708d8d020e27ca05bc0b7183d008e011800b09fe0cd413c80b79812023c0e98c18814f006c00e8439012e02541e580230332047c32483d30016001c131808b09fe0cd413c8c19184a33f45e9408b84c61eac02d81410116141406d9598812f02541e5806b0872192400e801b07a6002c14081990f56001c13181c90142025c9c0805b0a6a150428286a505620aa204bc2810016025c19a86dd150102862e68b7102da2d9204bc00b09fe0cd40cf82f317e901d605d8075047602c40a6409580360062011c00b16de003c113401d8376006e8e9801d0036025430a923304be03842e983ef03fe1da404e84250036025430a91d3003a48cc2e981ff0ed2027412f80e107de06dc06482ef0016192404b802302fe1b1466984b906862554b5a8279054201ac81c84990f223034a2d80f08047474c00d80950c2a007491985d304be06dc07083ef03fe1da404e809705de19144df80230726066431193b300760dcc05b409daa360c9204bc00b27bd025600d9482811329b453a8a6f0176242200dc01d06ea00d41318a790c7600d400387ab012a1dc46d4801b0112025c0db8110812f001c04a8771006a36a400d80890f56474c19e85750e91006e1f8877f0036008404e928b0a9d025601a80070f560f4c00589ed13ee18041f880ad0e2a004c4ba819904fa318c21c8b6516e22ddc67e8b7c803b0fac00e87ab06ea098c14381ad13ee0fcc069401d87d6474ca41801d04d20c9418e86c90f461aec151876d19a627dc58580ad09861c540d593f123f62a04661911900e602ea00ec3eb0c8a025c18f87c90d921e8c00e80a127c212fc263817124ea2784b9d9711078e12841a181991e920dcc88c401d812e0c7c3d1948304ae191458080a70dd21b9c35b8df7012a0074011850d00e62d9a053d48304ae2c0404b831f0f461b243e483eb001607fc4f689f7161648f4056871503564fc407d8d47032a5cec88c819929ce478204bd48300160b6c1698207062602540cc81ff02e602b4b7c8d3b0e22130c38e814701f6077417e931529ce27ca04ad27503a2051a049c6450176024c2048083012a088cb3040958016191405e40938016191404d82230cd20a94732408b841629ac1044075827e2b0c0864061994a24ec087404784ee3c6a021c0cd01e900ee4c3818480170634132800a805f27340d7400b8c92002a015c8f106121f4a005c00b032100a60388223042e3a741fc8e98801700ac00581a10dca024c12e8a6700e600a400c81a1012a1b940dc832305a60cdc1a2402baa86010c0ea82352bae13f4aa181d5003208cc07587ab0342024c31d8111008608d4aeb84d304c6)))) (q (q (ReplayFast.packedGroup 6 0x552a012c035041a0094016404980aa2a34544859b039a0a32016c189278e5aac4e987a103aa275c1f98192800f1e542f088b911c2471c459883f24e622fc0ad84d9039a18244f580cf0532146494e97c1141e4e7ca3995bb009215ec2aa802c8007001c0014057800e067202ac00700dd014e003903a80a3001c136404f800e1ec2026c007077d011e0038c96807f001cace403b800e510a01ac00701d9009627d8007006a02fc20f802509ea16bc9608218806b001c05f8423004a2ae40e78027800e224a012c6a1000e1d0439d850f004a063c349869d09f6119405f841f25e24c3c3c08df725a23634076852903d10096003842124c613c405f4023800e0b0200ec007017d002e00594108037015c580400b8e523a9c8314007803a009c02a8007006a1924005801b1812008c126807303325a9c1a880c31849008e1e5806b004e001c01a801b181210e4217805506320bbc005803f1586134c130805f0075006e00e86490036002c322802500d60f2c14e8217008e008c005801b0c8a10bc0138055000e10e401283cb1236192c18594750942095c25d8b0100be1302023c00b004a009c02a80070632011c25d82a0804b011c0128055004e001c01a8069003a0c643248073009a030c96f404d804e01540038319006a4e32012c02700aa001c18c8439008e002c00d8645003a192414583bd057a09340268b5b08ca118c012404d8d420152023c059000e10e40138055061600d414d86490036002c32286230c96013403583cb00c20a7409a891b20460af46e0804701ce51d4250882704a2130402840478036002c3228ead00aa0a6c023404d80b20074324801b0016191414583bd009a013c2cc8465009e001c02a8027255a0af4005801b0c8a0074324828b08720a6c350846309962974111828f1d6a02d2027c00b0036191400e86490516119414a404d8016006c322801d0c92015414583bd0536013c14e807101360a548be918f009a037422f89892c06020a027c01d00a6192400d86cf014e088c0058645009e39ea030c0530c92006c005864500d60f2c14e86cf07210166003800b049900760138007006a0bbc21c809500f2001e21c800700aa009c18b82ef0121001e02a8027003a09a487e842f0872001c1318a67023a2a245128a7b14ee2a0c54781cd27424d7cb94401d94ce2a0400e800b1502006c3228649004e0154145843900a6566423d95ab0646118c131824505890076324801b00161914145801d2822239c22f846500e2100429b8ee5254e3a2202ac055150210e402c83cb00aa191400d800b026a3ab415a8a7880b30154324801b00161914159805514ce01941de802702fe1b24030864904c61eac03a8245050e082c379857708ca016203ac64900e6015400d864528220074038846529e229e2032c06100aa014c013831108f65662030c0550c92009c1778269064a0c743d186bb237a19d434994830c2a027437f80610ae60ef430e822527e201cc04440618c92520c0138055064a1e8c30a809d0dfe0c748de86930cea09a4177801b00161914030828b1e7a0222030c05515010166322801b0016192414a91af0c46156c111859d0cd2235440781f701260a94147402580a6192400d800b0c8a0a541118eef0cd20094771405580c2016401380350c92006c0058439049a0194956807508ca1acc2318073099609c402a8f4c80eb018402c8027006a19143ce80771d8901961e5805980c2009c01a86490036002c322807500ca0a2c040807d0c9618ec217808d026a0934359805902e60d0c05c817f05ae17fa045c361172901960328439085e009c035803505de02da032c027006a302432482ef0016188c0458065011e10e41e880d1183e0e74561924b0f32134c42b8b150eea22ec44481992832052420c80a912fd02360508026811701d401380350c921914a0881810016009c00d825b25460664324864500ea50440058099004e00d460482ef011e2f8c217843907a23c741a6821d0492114c063407580ea01e60a88027006a3024177800b085e10e45d48baf2c3203443cc81d309a62c54035877504e101d63228027006a0bbc00d800b1c2610e475681690211018602986490036002c32280a3011601e403a828b051201841c84075804e00d4051805300f227640bf84390116192400d800b0c8a0234b038075012e02b4053804f8802013a056c01b00161924322960700a61b3c1504097ad8a39ec16986cf2f262fba03ac00b0c92006c322960700a6009c1778b7b00ea1b3c73d408d811a009c03c817f0592022c05186490036191404b8071006246aca0882d3218a4a4404140978446023601380350146014c03c89d90872022c32482ef001619143118b7b00ea026c6ba86cf00620ef44238f6e80f3022c0518027006a192400586450f46531c04b80790eea1d1c04683bd0c8a028c0458439012e006c005864900f20a543ba86c9004e00d41778223017601d473a409780a61924bb8801b00161914311828b105e5aec1448391119216947358f1d1315022e21c800b049a028c04b8027006a022c0cc864905de06c40398baf18fa586204bc199004e00d460480a300a619240bf809708f627d41a6807303b1029e29b919081470f2c04bc293004d014e00d800b0c8a025c7ad80970c92006c322862302760f2c2ad80530a26) (q (ReplayFast.packedGroup 6 0x2cb48b4401d879e084c11082ef003a1d9482c805d0556001c01a8815145e0bbc042401d806a010410f95f90fb2036c013976f21f20072007c3cd0312003cb818b6a80933e8410a8e8c808f085c7c9400b80165ad2022d5a5184500ce3c485e509ce00ca021d29520f100f60128b1a80770abc081403184ae55ba017c111005e001a014c0570b360132012c02502ca550a012c025003200a40ea8a3307061d9c059833c8053009400c81c31bbe076c1ac833c804b550c01880250312075406284d3007a010c00380490fb20c3c1bb80f70c2e011408884f9133e2c0433a80052f5e336c2fb8fbd00522dec02681e516ee015424c81cd020a2ef2014d4110076015c014859b008d01260218007007a03140ea80310642011452986fd0286336c4a49598808b094c0134043807a009c129803d06ee03145298315061254b4119814500860cec162877108c259440284043aa5a0c541848233028a1b941bb802703ae0af4245403d83aa010c18a830928521d9c013959b018a48fc99c82bd28521dcc01e8a5304be26d46ae95ab2e56117c87c8266808750a43b381d50ee64ce41b7923f004e00f6074801c80631e9c2a6831106360c5c01e81d5018a07d4021952d0061010e013800701ee185c1298a53022254b411981451ee2079a01ec54d062e001c18d83110f4e0184a8a8031004e0dd430b81f504a606c427c850d2f1219d40cc8a89150e4e8c5474031862e001c18887a703ea0cdc0bb850c804b062438980fd0fc9004654080550022009403480308067035c472890b26cd00c65448a7f00c22a32012c0250022179454483cd151d00960088a89004a04740df83cd01aa00c453395430b363e341e4810b1ec23e4433d954a80630f3408e8a65008a29d2012c0111512252401a4011823a00c449980af015600cc0e68011151e4d642f28489020a169c9a488b71172155c3b086050c0620d48e3803514ce166c0218a8d2e4259ac0038a7b264e19e409692e2802300cc008802514fe2b0c26a8065150d00960198011007a047428b81b113a62a345338a870b8e01245419599004a36c201ec11d126600cc0e6879514ee18242d38a8f2906274c54384d50f8e055c53e4031823a073401e8a8f26b217942448979116e22d453b889710fe103c20683d300da10443a7839d075e2a140d481050b4e069406580cd0ac61d843028603090a472c018806280db04740e6803d151e122445c88e10bca1e54a228a82807b00cc08e81cd0a2e00740328025150e13545628a770e9e06c41ce83af00de2a32019c517031204740df9543003a00f401985e5151e066454389eb09c629dc0368a8d00e20f9c20f8075285e09ec27a869d25d501d6acc84f51f0101b60c48392806700f428b811d2a8606fc00e81890f8606645438a7709c6278c45a887f081e10341c683d30e9e071c1d783c505123d6c46485592b3200cc1c9885d151e204492e95f314fe1a14794403d8332047451c88b510fe49bc0df84d5158a1e540ad8183030e01b42f28933151e29dc0d88a8d00e20f4c01e840a80e3145c08e81bf003a07343a7839d075e01be0d98a84807b177c2f1815b147222cc45188b711ee13543ca83f9007a0e5434184b110ba1c1c9928801055a0ae42ca846a80db04740df8a39116a49bc0c3879502b613540c1887f0fbe103a022c42d008a2b32029c055000e2dbc1a987f90bca242c39b4045827a1fa49a6400780aa2f8c003842d17ca049c02980b1008a071413a4053800e01a45f087ad08e5011600383cd17e1001e53c806917c2479c5f78075000e057c0294007800e2fa45f7807500aa01a45f0818916ce166c0298be3033e550c27a87a10e22124c0228746800f2fac093805512f601bc0cc806d000e2f42036cbef00de066403a8beb024e0154036932f1172238445988a316ce166c9a6818b17ca25b41e9874f078601c45f1407597d6049c02a806d265e22e4470862d16cd01be0af8bef17d6049c02a806d265e22e44708b6700a618b2036c4d300da058453c406d97d606642718be280d30da401a404380da010a032c02526f5018e22493c907c9018640a806106362a02030c061269e550a030cabb085a0c6c18b81370d9207843d68065079215b4232839903f6541cb1194c7047e176403183cb235e0ef4030807300ba36d40f9406187960f3415b806080cb2aec216831b03c21eb414881371d5a04d415a8055026e04d4756842d06360c5c9a783cd02a62a5c52a8aa1038a05ec13a406180a650445b3405fa136009a025d5f300963db2006c00d0031005e0de80a4801b005c0068189079e3cfc03580372916219c407807f21fe0fdc86b400d801a01ac01b948b10ce203c03f932100b30f3c02e401780d6005a006c06b006e159ca45885f0f6e016400b886124320184433880f00fe4c8408f88ff0bd617a402f852d0b7616f42ce86cb0daa36cc00682f102fa5922030c06b006e0184a45405980d600dca45805900c301fc433880f26420e340c480172485016603580590b360f1400b806b006e522c433880f00fe4c84431889f023e017c86692b7219e01ac01b807f2916219c40788ff2642436403580372a96522c433880f00fe4c84230838b0019017e03f806b006e522c433880f26423cca006c03d0abe0e5443387f513820034090405980d6491401b402d8536) (ReplayFast.packedGroup 5 0xfc01381890536076c728822b009a006c5bd888522c61b5c8b4401b8312049434c823902b100060008034802f094c2768b00802701440814003855600ea000c0130002003411082ab00b10006009800307960c3c000801700ba042c319401780060f2c0ed8013061e0c6c1bb8017000207ac0f6829b0312007415a82b702163ef42978fa11606402480a817700f6065c33394a12ade0e540109003064e217490491e31f56129c12983311ff2006c21482c28003000c18d8013061e01542cd8bfb06ba044c1e581db06ee005c00e8217049a066497e85970b2614bc17781eb03da06240158c4b0f120d4c01996d312aa007c31285dd02620004043402b8226015403583cd008a310a00bc07d01020a6c1148df728ea4b4491d82570a6a150458081110d4a05ac0c7857c8027004c0018007062a06241e5801d00d6552c01b822101b651d41e7824704a245a40218f5e8027000c003831503120f2c00e8013079e259470f40138796011a001c3cb00260a6c0c4822d003a408c00b802d058e0b140aa826901e643f41ba8369008208a400180271566273401582471016202485a832700aa21240cc816300ae0d5439485e5153a0d2c83d40579e864a548394041802e01041e78056808300740c480130536005c016805b058e09a41b483cf02aa2acc405884922d63fbc1ab804080b7164c8269693208e3e6402086cf0e5251ac47f402d802e0074811801305360624085802d03c63fbc7cc8041057a2c14085964d265a20343f99220805b062408596bb002e0074009829b156620343f9802d00ba3fc47af817b024500b602d81f9002e004c116801d0442003413480f3230a43f415e837501ce000c01389c50a7e095c37f80550b362fec21a8c4b0f1200b423095ab186e276c1358ab90c0e43e4617402d832a2aec0cc8f5d00ce443200bc02d0027001c009801707961c12023c3cf03c5005e1e5810b0026001c00b800d0442261200bc10b0026001c116852f070a005600a82b520a9005614281028027001c0f581ed045a004c00e806105560ad414f800d04d203cc1ba82b70216005402386c1002e5754031805f2b3601944fb83f480cb0e340c48ead1501018e198832f0c02153c213825502ea121a023c0471f790056079838d031208b4009822900b637dc1c286011e0a3efc48c801510c20d2c7d28251013e4ed492c9381259a022a030c0070312007454083cf00c2003411082af1a7d0186540838d000e06241168013003a09a40798375236a040c09a83c5054a018c35e80612b25018e796840721250186360801713ee08c202bc3cb2d250146152901e803b0074132800c8083))) (q (ReplayFast.packedGroup 4 0x3c0d18f2c80430034bd88017000a088c7de401f856e564410a82a680370a7c06c4019801a424c15a8fbe8027003400982b506b5004e0068012802f00340008039056a0a7c73f400d803600d400680170422004200bc001003600d400f800d8002006400683c9026e037400d800700020adc01c805d02060aec375895f208249e488f400b81ba00048d781f7003a002400588e7101605ec903400d802e0084000802b001a008c00c400d8042003400b80070216000415b810305762502015c0f90041005e00b802a805b0c5401a402b8042042c1634021804e000c00d803506ea003400e8021000e0ad415b80310011008600d8007001a007415a800305a60022006c003003600040068035003f004418783750cce4a0200ec00100e5002600080088037000c00bc035062a004200ac015042a0b3200ac00127c5002602482231cf9000e00c80018796000c13280010006004400d801f002e01f4040881300121e5c08b82052599002600d80070006000400f8017002a336c085806b02060024152801c802f00443338021004e2dec02780db002e528408c803d28fe17345be819909a6014a010c0110636013a00fc0010036003600392450e09000e00d80070006003200ec3d91e59006e00d8011062a013a00dc3cb001a0f3c00080110102) (q (ReplayFast.packedGroup 3 0x7c00a40098042004c0088007006a0dd400680092a8608cc07582c480130004009801d11ce002c00485070401002e01a801306d2002a009c03506ee0dd4013800104ae0964009954304660094010802f000e03ac18492408027004c0108005002b003416280068027008401a837706ea0004003831506121f241e880070026118cad5846505fa1494acc4013801a0b12008d54b0029003e008800f000a006400697b0801f00440078019000211b4008800d004e00d41239247002e3ef402580130f920f42007c011001e00660168006801f000400892ad00aa003401a837523ce006c7de97b12f5e0064014954304e2) (ReplayFast.packedGroup 0 0x1890006003c01a8001062e00840034001801a00040098009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37041 : (runProg 6 (evenMask 217) (s37041,get4 s37041 0) p37041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h22 h74 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7151 u74 74),(R u1 Z3 1)⟩,⟨(R Z940 u17 17),(R Z4759 u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1934,(R (R Z5359 u22 22) u86 86),Z1934,Z1934⟩,⟨Z2806,Z6579,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z182 100),Z3680,(R Z7567 u94 94),(R u100 Z182 100)⟩,⟨(R Z1259 u17 17),(R (R (R (R Z4943 u12 12) u22 22) u86 86) u102 102),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2212,Z5748,Z2212,Z2212⟩,⟨(R Z2989 u42 42),(R Z6736 u74 74),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z3868,Z7686,(R u88 Z393 88)⟩,⟨Z1409,(R (R Z5073 u22 22) u86 86),Z1409,Z1409⟩,⟨(R u106 Z2393 106),(R Z6012 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3125 63),Z6883,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z691,(R (R Z4270 u22 22) u86 86),Z7805,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5222 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6260,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3261 127),(R Z7027 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,Z7322,(R u65 Z28 65)⟩,⟨(R u18 Z985 18),(R (R Z4791 u22 22) u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u104 Z2006 104),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2855,Z6615,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3732,Z7594,(R u65 Z238 65)⟩,⟨Z1294,(R Z4978 u12 12),Z1294,Z1294⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R Z5810 u102 102),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u106 Z3010 106),Z6775,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z3988 u22 22) u86 86),(R Z7706 u94 94),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1444 u84 84),Z5112,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u104 Z2494 104),Z6064,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3177,Z6922,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4310 u22 22) u86 86),(R Z7846 u108 108),(R u15 Z730 15)⟩,⟨Z1783,(R Z5264 u84 84),Z1783,Z1783⟩,⟨(R Z2670 u36 36),Z6409,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3294 127),(R Z7065 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R Z7352 u94 94),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),Z4877,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5412 u22 22) u86 86),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2899 104),(R Z6675 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3765,Z7628,(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5027 u12 12) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2331,Z5855,Z2331,Z2331⟩,⟨(R u127 Z3061 127),(R Z6824 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4086 u12 12) u102 102),(R Z7729 u94 94),(R u79 Z556 79)⟩,⟨Z1501,(R Z5162 u102 102),Z1501,Z1501⟩,⟨(R u113 Z2531 113),Z6099,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3215,Z6981,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z753 79),Z4500,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),(R Z5304 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2707 49),Z6484,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3326,(R Z7106 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7395,(R u65 Z127 65)⟩,⟨(R u88 Z1216 88),(R Z4918 u12 12),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2168 106),Z5640,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2940 113),Z6711,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R Z7647 u108 108),(R u79 Z340 79)⟩,⟨Z1382,(R Z5052 u12 12),Z1382,Z1382⟩,⟨Z2362,(R Z5959 u74 74),Z2362,Z2362⟩,⟨Z3096,Z6846,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z645 79),(R Z4156 u102 102),(R Z7760 u108 108),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5191,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6148 u74 74),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3241 63),Z6999,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4688,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1894,(R (R Z5329 u22 22) u86 86),Z1894,Z1894⟩,⟨Z2761,Z6539,Z2761,Z2761⟩,⟨Z3392,(R (R Z7124 u74 74) u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R (R Z7164 u74 74) u108 108),(R u1 Z8 1)⟩,⟨(R Z964 u84 84),(R Z4770 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1944,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1944,Z1944⟩,⟨(R u63 Z2815 63),Z6587,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3686,Z7577,(R u1 Z200 1)⟩,⟨Z1265,(R (R (R Z4948 u12 12) u22 22) u86 86),Z1265,Z1265⟩,⟨Z2230,(R Z5790 u102 102),Z2230,Z2230⟩,⟨(R u106 Z2994 106),(R Z6740 u74 74),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3876,(R Z7691 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1421,(R (R Z5077 u22 22) u86 86),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6023,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3137 63),(R (R Z6890 u74 74) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z706,(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z7810 u108 108),Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5229 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3266 63),Z7031,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,Z7333,(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4796 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2022,(R (R Z5392 u22 22) u86 86),Z2022,Z2022⟩,⟨(R Z2880 u40 40),Z6623,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z249,Z3739,Z7602,Z249⟩,⟨Z1298,(R (R Z5003 u12 12) u102 102),Z1298,Z1298⟩,⟨Z2303,(R Z5814 u102 102),Z2303,Z2303⟩,⟨(R u63 Z3024 63),(R Z6782 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4032,(R Z7710 u94 94),(R (R Z485 u12 12) u42 42)⟩,⟨Z1452,Z5134,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6072,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3195,Z6930,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z741 15),Z4364,Z7850,(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),(R (R Z5277 u84 84) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2678,(R Z6432 u108 108),Z2678,Z2678⟩,⟨(R u127 Z3298 127),(R (R Z7071 u74 74) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,Z7359,(R u1 Z90 1)⟩,⟨Z1141,Z4894,Z1141,Z1141⟩,⟨Z2102,(R (R Z5416 u22 22) u86 86),Z2102,Z2102⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6683 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z300,Z3773,Z7632,Z300⟩,⟨Z1341,(R Z5032 u12 12),Z1341,Z1341⟩,⟨Z2342,Z5860,Z2342,Z2342⟩,⟨Z3071,Z6828,Z3071,Z3071⟩⟩,⟨⟨Z608,(R Z4100 u12 12),Z7733,Z608⟩,⟨Z1507,Z5168,Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R Z6119 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3225 u94 94),(R Z6986 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4604 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5309 u84 84),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2731 113),(R Z6496 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3341,(R Z7110 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z139,Z3642,Z7422,Z139⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z4923 u12 12) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5661,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u113 Z2952 113),Z6718,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R Z7655 u108 108),(R u79 Z346 79)⟩,⟨Z1390,(R Z5059 u84 84),Z1390,Z1390⟩,⟨(R Z2369 u42 42),Z5984,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3106,Z6860,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z656 79),Z4176,Z7766,(R u79 Z656 79)⟩,⟨Z1606,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2568 113),(R Z6156 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),Z7005,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4708,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R (R Z5335 u22 22) u86 86),Z1912,Z1912⟩,⟨(R Z2776 u22 22),(R Z6551 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3399,(R Z7128 u74 74),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7168 u74 74),(R u65 Z19 65)⟩,⟨Z969,(R Z4780 u84 84),Z969,Z969⟩,⟨Z1977,(R (R Z5369 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z6595,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3703,(R Z7585 u94 94),(R u1 Z213 1)⟩,⟨Z1282,(R Z4966 u12 12),Z1282,Z1282⟩,⟨(R Z2237 u108 108),(R Z5795 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3002,(R Z6747 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z3881,(R Z7695 u94 94),(R u1 Z426 1)⟩,⟨Z1427,(R (R Z5083 u22 22) u86 86),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6031 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3153 127),(R Z6895 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4292 u22 22) u86 86),Z7816,(R (R Z720 u74 74) u94 94)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5238 u84 84) u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2645,Z6315,Z2645,Z2645⟩,⟨(R u63 Z3270 63),Z7036,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3560,Z7342,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4853,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5396 u22 22) u86 86),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6656 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3756,(R Z7618 u108 108),Z262⟩,⟨(R u18 Z1303 18),(R Z5009 u12 12),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2317,Z5824,Z2317,Z2317⟩,⟨(R u63 Z3036 63),Z6808,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4058 u12 12) u22 22) u86 86),(R Z7721 u94 94),(R u15 Z531 15)⟩,⟨Z1491,Z5144,Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z6084 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3199,Z6970,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z745 79),Z4400,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),(R (R Z5283 u84 84) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2685 100),Z6448,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3317,(R (R Z7096 u74 74) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,Z7371,(R u1 Z103 1)⟩,⟨(R u88 Z1156 88),(R (R Z4904 u12 12) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),(R Z5554 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2917 49),Z6692,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3797,(R (R Z7638 u94 94) u108 108),(R u15 Z309 15)⟩,⟨Z1366,(R Z5043 u12 12),Z1366,Z1366⟩,⟨Z2347,Z5868,Z2347,Z2347⟩,⟨Z3086,(R Z6833 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4112 u12 12),(R Z7743 u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1516,Z5180,Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R (R Z6128 u74 74) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3229 u94 94),(R Z6990 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z785 79),(R Z4616 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5313 u22 22) u86 86),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2739 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3353,(R Z7115 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3649,(R Z7429 u108 108),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4933 u12 12) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z5720 u102 102),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u113 Z2958 113),Z6723,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3849,(R Z7673 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1395,(R (R Z5064 u84 84) u102 102),Z1395,Z1395⟩,⟨Z2377,Z5992,Z2377,Z2377⟩,⟨Z3115,Z6871,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7773,(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5200 u22 22) u84 84) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6164 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3253 127),Z7010,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z4737 u12 12),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z1920 u102 102),(R (R Z5339 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,Z6559,Z2781,Z2781⟩,⟨Z3417,(R Z7134 u74 74),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R Z7172 u74 74),(R u65 Z23 65)⟩,⟨Z978,(R (R Z4785 u22 22) u86 86),Z978,Z978⟩,⟨(R Z1999 u40 40),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2847 127),Z6607,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,Z7589,(R u65 Z227 65)⟩,⟨Z1287,(R Z4973 u12 12),Z1287,Z1287⟩,⟨Z2248,(R Z5805 u102 102),Z2248,Z2248⟩,⟨Z3006,Z6769,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R Z7701 u94 94),(R u65 Z449 65)⟩,⟨Z1436,(R (R Z5087 u22 22) u86 86),Z1436,Z1436⟩,⟨(R Z2475 u40 40),Z6052,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3164 127),(R Z6900 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4302 u22 22) u86 86),Z7840,(R u15 Z726 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5254 u84 84),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2662,Z6347,Z2662,Z2662⟩,⟨(R u63 Z3274 63),(R Z7058 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R (R Z7348 u94 94) u108 108),(R u1 Z42 1)⟩,⟨Z1065,(R Z4870 u102 102),Z1065,Z1065⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5407 u22 22) u86 86),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u88 Z2892 88),Z6664,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z275,Z3761,(R Z7623 u108 108),Z275⟩,⟨Z1307,(R (R Z5023 u12 12) u102 102),Z1307,Z1307⟩,⟨Z2327,Z5831,Z2327,Z2327⟩,⟨(R u127 Z3050 127),Z6816,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4068 u12 12),(R (R Z7725 u94 94) u108 108),(R u79 Z545 79)⟩,⟨(R Z1495 u94 94),(R Z5157 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),Z6091,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3208,(R Z6977 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z749 79),Z4448,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z5298 u84 84),Z1808,Z1808⟩,⟨Z2700,Z6456,Z2700,Z2700⟩,⟨Z3322,(R (R Z7102 u74 74) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7389 u108 108),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R (R Z4912 u12 12) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2115 106),Z5600,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2927 49),Z6703,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R Z7642 u94 94),(R u15 Z320 15)⟩,⟨Z1375,(R Z5047 u12 12),Z1375,Z1375⟩,⟨Z2352,Z5890,Z2352,Z2352⟩,⟨Z3092,(R Z6837 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4126 u22 22) u86 86),Z7747,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5185,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6136 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3235 63),Z6995,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z789 79),Z4648,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1875,(R (R Z5325 u22 22) u86 86),Z1875,Z1875⟩,⟨Z2750,(R Z6531 u94 94),Z2750,Z2750⟩,⟨Z3372,(R (R Z7119 u74 74) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3665,Z7450,(R (R Z167 u12 12) u36 36)⟩,⟨Z1238,(R (R (R Z4938 u12 12) u22 22) u86 86),Z1238,Z1238⟩,⟨Z2193,(R Z5724 u102 102),Z2193,Z2193⟩,⟨Z2972,Z6729,Z2972,Z2972⟩⟩,⟨⟨(R u88 Z382 88),Z3861,(R Z7681 u108 108),(R u88 Z382 88)⟩,⟨Z1401,(R Z5069 u84 84),Z1401,Z1401⟩,⟨Z2384,Z6000,Z2384,Z2384⟩,⟨(R Z3121 u108 108),(R Z6877 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z682,(R (R Z4258 u22 22) u86 86),(R Z7790 u108 108),Z682⟩,⟨(R Z1655 u94 94),(R (R (R Z5205 u22 22) u84 84) u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2597 49),Z6244,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3257 127),Z7014,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z917,(R Z4749 u12 12),Z917,Z917⟩,⟨Z1930,(R (R Z5349 u22 22) u86 86),Z1930,Z1930⟩,⟨(R (R Z2802 u86 86) u102 102),Z6567,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3456,(R Z7142 u74 74),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R Z7160 u74 74),(R u1 Z4 1)⟩,⟨(R Z941 u17 17),Z4764,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1941,(R (R Z5360 u22 22) u86 86),Z1941,Z1941⟩,⟨(R u63 Z2808 63),Z6580,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 Z185 100),Z3682,Z7568,(R u100 Z185 100)⟩,⟨(R Z1260 u17 17),(R (R (R Z4944 u12 12) u22 22) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2214,Z5749,Z2214,Z2214⟩,⟨(R Z2990 u42 42),(R (R Z6737 u74 74) u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u104 Z394 104),Z3873,Z7687,(R u104 Z394 104)⟩,⟨Z1412,(R (R Z5074 u22 22) u86 86),Z1412,Z1412⟩,⟨(R Z2398 u102 102),Z6015,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3127 63),(R Z6885 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z693,(R (R Z4272 u22 22) u86 86),Z7806,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5223 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6264,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3262 127),(R Z7028 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,Z7330,(R u65 Z29 65)⟩,⟨(R u18 Z986 18),(R (R Z4793 u22 22) u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u104 Z2007 104),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2859,Z6616,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3733,Z7595,(R u65 Z239 65)⟩,⟨Z1295,(R Z4980 u12 12),Z1295,Z1295⟩,⟨Z2295,(R Z5811 u102 102),Z2295,Z2295⟩,⟨(R u106 Z3011 106),Z6776,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4016 u102 102),(R (R Z7707 u94 94) u108 108),(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1445 u84 84),Z5116,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u104 Z2495 104),Z6067,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3182,Z6924,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4312 u22 22) u86 86),(R Z7847 u108 108),(R u15 Z732 15)⟩,⟨Z1785,(R Z5265 u84 84),Z1785,Z1785⟩,⟨(R Z2671 u36 36),Z6412,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3295 127),(R Z7067 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,Z7354,(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),Z4879,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,(R (R Z5413 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u88 Z2900 88),(R Z6676 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3767,Z7629,(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5028 u12 12) u102 102),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2338,Z5856,Z2338,Z2338⟩,⟨(R u127 Z3062 127),Z6825,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4088 u12 12) u102 102),(R Z7730 u94 94),(R u79 Z557 79)⟩,⟨Z1503,(R Z5163 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2532 113),(R Z6107 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3217,(R Z6982 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z757 79),Z4508,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5306 u84 84),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2717 49),Z6491,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3327,(R (R Z7107 u74 74) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7396,(R u65 Z128 65)⟩,⟨(R u88 Z1217 88),(R Z4919 u12 12),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2170 106),Z5648,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2943 113),Z6712,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7648,(R u79 Z341 79)⟩,⟨Z1383,(R Z5053 u12 12),Z1383,Z1383⟩,⟨Z2363,(R Z5960 u74 74),Z2363,Z2363⟩,⟨Z3097,Z6852,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z646 79),Z4160,(R Z7761 u108 108),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5192,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6151 u74 74) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3244 63),Z7000,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z810,Z4692,Z810,Z810⟩,⟨Z1896,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1896,Z1896⟩,⟨Z2765,Z6540,Z2765,Z2765⟩,⟨Z3394,(R (R Z7125 u74 74) u94 94),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R (R Z7165 u74 74) u108 108),(R u1 Z9 1)⟩,⟨(R Z965 u84 84),(R Z4773 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1946 u40 40),(R (R Z5365 u22 22) u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2824 63),Z6588,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R Z7578 u94 94),(R u1 Z201 1)⟩,⟨Z1267,(R (R (R Z4949 u12 12) u22 22) u86 86),Z1267,Z1267⟩,⟨Z2231,(R Z5791 u102 102),Z2231,Z2231⟩,⟨(R u106 Z2997 106),(R Z6744 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z3878,(R (R Z7692 u94 94) u108 108),Z406⟩,⟨Z1423,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6024,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3140 63),(R Z6891 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,(R (R Z4282 u22 22) u86 86),Z7812,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5231 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6288,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3267 63),Z7032,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3542,(R Z7338 u108 108),Z35⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z4797 u22 22) u86 86),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2029,(R (R Z5393 u22 22) u86 86),Z2029,Z2029⟩,⟨(R Z2881 u24 24),Z6624,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z251,Z3742,Z7604,Z251⟩,⟨(R u18 Z1299 18),(R Z5004 u12 12),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2304,(R Z5815 u102 102),Z2304,Z2304⟩,⟨(R u63 Z3025 63),(R Z6788 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4044,(R Z7711 u94 94),Z512⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6079,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3196,Z6936,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z742 79),Z4368,Z7852,(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),(R (R Z5279 u84 84) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2679 100),Z6436,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨(R u127 Z3299 127),(R Z7079 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3603,Z7360,(R u1 Z91 1)⟩,⟨Z1142,Z4896,Z1142,Z1142⟩,⟨(R Z2104 u42 42),(R (R Z5417 u22 22) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6684 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3774,(R Z7633 u94 94),(R u15 Z302 15)⟩,⟨Z1343,(R Z5034 u12 12),Z1343,Z1343⟩,⟨Z2343,Z5861,Z2343,Z2343⟩,⟨Z3079,(R Z6829 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R Z612 u74 74),(R Z4104 u12 12),Z7735,(R Z612 u74 74)⟩,⟨Z1510,Z5169,Z1510,Z1510⟩,⟨(R u113 Z2536 113),(R Z6120 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3226 u94 94),(R (R Z6987 u94 94) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4606 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5310 u84 84),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2732 113),(R Z6500 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3342,(R Z7112 u74 74),Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R Z7423 u94 94),Z141⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4924 u12 12) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5704,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u113 Z2953 113),Z6719,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z3843,(R Z7662 u108 108),Z349⟩,⟨Z1392,(R Z5060 u84 84),Z1392,Z1392⟩,⟨(R Z2370 u42 42),(R Z5985 u94 94),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3108,Z6861,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z657 79),Z4180,Z7767,(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2569 113),(R Z6159 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),Z7006,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u18 Z878 18),Z4720,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1917,(R (R Z5336 u22 22) u86 86),Z1917,Z1917⟩,⟨(R Z2777 u22 22),(R Z6552 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3405,(R Z7129 u74 74),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7169 u74 74),(R u65 Z20 65)⟩,⟨(R u18 Z972 18),(R Z4782 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1989,(R (R Z5370 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u127 Z2840 127),Z6596,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3704,(R Z7586 u94 94),(R u65 Z221 65)⟩,⟨Z1283,(R Z4968 u12 12),Z1283,Z1283⟩,⟨(R Z2238 u108 108),(R Z5802 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z3003 106),Z6764,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z429,Z3882,(R Z7696 u94 94),Z429⟩,⟨Z1430,(R (R Z5084 u22 22) u86 86),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6032 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3154 127),(R (R Z6896 u74 74) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4294 u22 22) u86 86),Z7817,(R Z721 u94 94)⟩,⟨(R Z1735 u36 36),(R Z5243 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2647,(R Z6331 u108 108),Z2647,Z2647⟩,⟨(R u63 Z3271 63),(R Z7055 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z7343 u94 94),(R u1 Z39 1)⟩,⟨(R Z1049 u17 17),Z4854,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u104 Z2064 104),(R (R Z5404 u22 22) u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6659,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3758,Z7619,(R Z268 u22 22)⟩,⟨Z1304,(R Z5010 u12 12),Z1304,Z1304⟩,⟨Z2318,Z5826,Z2318,Z2318⟩,⟨(R u63 Z3037 63),Z6809,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4059 u12 12) u22 22) u86 86),(R Z7722 u94 94),(R u79 Z539 79)⟩,⟨Z1492,Z5145,Z1492,Z1492⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6087,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3200,(R Z6971 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z746 79),Z4419,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1799 100),(R (R Z5284 u84 84) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2687 100),(R Z6449 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3318,(R Z7097 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z7374,(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z4905 u12 12) u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2110 106),(R Z5555 u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2920 49),Z6695,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3799,(R Z7639 u94 94),(R u15 Z315 15)⟩,⟨Z1369,(R Z5044 u12 12),Z1369,Z1369⟩,⟨Z2348,Z5871,Z2348,Z2348⟩,⟨Z3087,(R (R Z6834 u94 94) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z616 u108 108),(R Z4114 u12 12),Z7744,(R Z616 u108 108)⟩,⟨Z1519,Z5182,Z1519,Z1519⟩,⟨Z2541,(R Z6131 u74 74),Z2541,Z2541⟩,⟨(R u63 Z3232 63),(R Z6991 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4620 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6520 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3355,(R Z7116 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3651,(R Z7434 u94 94),(R Z164 u36 36)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4935 u12 12) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2189,(R Z5721 u102 102),Z2189,Z2189⟩,⟨Z2961,(R Z6726 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3854,(R Z7678 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1396,(R Z5065 u84 84),Z1396,Z1396⟩,⟨Z2378,Z5995,Z2378,Z2378⟩,⟨(R Z3118 u108 108),(R Z6874 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z669,(R (R (R Z4191 u22 22) u84 84) u86 86),Z7774,Z669⟩,⟨(R Z1631 u24 24),(R (R (R Z5202 u22 22) u84 84) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6166 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3254 127),(R Z7011 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4745 u12 12),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1922 u102 102),(R (R Z5341 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z6560,Z2790,Z2790⟩,⟨Z3418,(R Z7135 u74 74),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7296 u94 94),(R u65 Z24 65)⟩,⟨Z979,(R (R Z4787 u22 22) u86 86),Z979,Z979⟩,⟨(R Z2001 u40 40),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),Z6608,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3725,Z7591,(R u65 Z232 65)⟩,⟨Z1288,(R Z4975 u12 12),Z1288,Z1288⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5807 u102 102),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u106 Z3007 106),Z6770,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R Z7702 u94 94),(R u65 Z450 65)⟩,⟨Z1439,(R Z5093 u102 102),Z1439,Z1439⟩,⟨Z2477,Z6055,Z2477,Z2477⟩,⟨(R u127 Z3165 127),Z6919,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4304 u22 22) u86 86),Z7841,(R u15 Z727 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5257 u84 84),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2665,Z6404,Z2665,Z2665⟩,⟨(R u127 Z3291 127),(R Z7059 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3582,(R Z7349 u94 94),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1069,(R Z4871 u102 102),Z1069,Z1069⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5408 u22 22) u86 86),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6667,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z284,Z3762,(R Z7624 u108 108),Z284⟩,⟨(R u18 Z1308 18),(R (R Z5024 u12 12) u102 102),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2328,Z5833,Z2328,Z2328⟩,⟨(R u127 Z3051 127),Z6817,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4072 u12 12),(R (R Z7726 u94 94) u108 108),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),(R Z5159 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),Z6092,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3209,Z6978,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z750 79),Z4464,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5300 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2701 49),Z6460,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3323,(R Z7103 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7390 u108 108),(R u65 Z117 65)⟩,⟨Z1167,(R Z4915 u12 12),Z1167,Z1167⟩,⟨(R u106 Z2116 106),Z5604,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2929 49),Z6704,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3817,Z7643,(R u79 Z328 79)⟩,⟨Z1376,(R Z5049 u12 12),Z1376,Z1376⟩,⟨Z2356,Z5902,Z2356,Z2356⟩,⟨Z3093,(R Z6838 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4127 u22 22) u86 86),Z7756,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5188,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6139 u74 74),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3237 63),(R Z6996 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z790 79),Z4676,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1880,(R (R Z5326 u22 22) u86 86),Z1880,Z1880⟩,⟨Z2753,(R Z6532 u94 94),Z2753,Z2753⟩,⟨Z3375,(R (R Z7120 u74 74) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z172,Z3666,Z7452,Z172⟩,⟨Z1239,(R (R (R Z4939 u12 12) u22 22) u86 86),Z1239,Z1239⟩,⟨Z2198,Z5740,Z2198,Z2198⟩,⟨Z2978,Z6730,Z2978,Z2978⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3863,Z7682,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1403,(R Z5070 u84 84),Z1403,Z1403⟩,⟨(R u106 Z2386 106),Z6007,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3122 u108 108),Z6878,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z688,(R (R Z4259 u22 22) u86 86),Z7791,Z688⟩,⟨Z1659,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z6248,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3258 127),Z7015,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z922,(R Z4751 u84 84),Z922,Z922⟩,⟨Z1931,(R (R Z5350 u22 22) u86 86),Z1931,Z1931⟩,⟨(R (R Z2803 u86 86) u102 102),Z6568,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3460,(R Z7144 u74 74),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7162 u74 74),(R u1 Z5 1)⟩,⟨Z960,Z4767,Z960,Z960⟩,⟨Z1942,(R (R Z5361 u22 22) u86 86),Z1942,Z1942⟩,⟨(R u63 Z2811 63),(R Z6583 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z188 u84 84),Z3683,(R Z7573 u108 108),(R Z188 u84 84)⟩,⟨Z1262,(R (R (R Z4946 u12 12) u22 22) u86 86),Z1262,Z1262⟩,⟨Z2215,Z5750,Z2215,Z2215⟩,⟨(R Z2991 u42 42),(R Z6738 u74 74),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3874,(R Z7688 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1418 u12 12),(R (R Z5075 u22 22) u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨(R u63 Z3128 63),(R Z6888 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z7808 u108 108),Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5224 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6272,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3263 127),(R Z7029 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,Z7331,(R u65 Z30 65)⟩,⟨Z990,(R (R Z4794 u22 22) u86 86),Z990,Z990⟩,⟨(R u104 Z2009 104),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2860,Z6619,Z2860,Z2860⟩⟩,⟨⟨Z244,Z3735,Z7596,Z244⟩,⟨(R u18 Z1296 18),(R (R Z4982 u12 12) u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2300,(R Z5812 u102 102),Z2300,Z2300⟩,⟨Z3013,Z6777,Z3013,Z3013⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4020,(R Z7708 u94 94),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1446 u84 84),Z5124,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R Z2503 u108 108),Z6068,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3191,(R Z6927 u108 108),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z735 15),(R Z4336 u102 102),(R Z7848 u108 108),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),(R Z5266 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2672 u36 36),Z6416,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R u127 Z3296 127),(R Z7069 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3596,Z7356,(R (R Z87 u74 74) u82 82)⟩,⟨Z1075,Z4889,Z1075,Z1075⟩,⟨Z2095,(R (R Z5414 u22 22) u86 86),Z2095,Z2095⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6679 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3769,Z7630,(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z5030 u12 12),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2339,Z5857,Z2339,Z2339⟩,⟨(R u127 Z3063 127),Z6826,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,(R Z4092 u12 12),(R Z7731 u94 94),Z562⟩,⟨Z1504,(R Z5164 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2533 113),(R Z6108 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3220,(R Z6983 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z760 15),(R Z4592 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5307 u84 84),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2719 49),Z6492,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3328,(R Z7108 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z7397,(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),(R Z4920 u12 12),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2179 106),Z5650,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2946 113),(R Z6713 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,Z7649,(R u79 Z343 79)⟩,⟨Z1388,(R Z5054 u12 12),Z1388,Z1388⟩,⟨Z2364,Z5968,Z2364,Z2364⟩,⟨Z3099,Z6857,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z647 79),Z4168,Z7763,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6152 u74 74) u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3247 63),Z7001,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4696,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R (R Z5332 u22 22) u86 86),Z1897,Z1897⟩,⟨Z2767,Z6547,Z2767,Z2767⟩,⟨Z3395,(R (R Z7126 u74 74) u94 94),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R (R Z7166 u74 74) u108 108),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R Z4775 u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1948 u40 40),(R (R Z5367 u22 22) u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2826 63),Z6591,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3697,(R (R Z7583 u94 94) u108 108),(R u1 Z206 1)⟩,⟨Z1268,(R (R (R Z4950 u12 12) u22 22) u86 86),Z1268,Z1268⟩,⟨Z2235,(R Z5792 u102 102),Z2235,Z2235⟩,⟨Z2998,(R Z6745 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R Z7693 u94 94),(R u1 Z414 1)⟩,⟨Z1424,(R (R Z5080 u22 22) u86 86),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6027,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3151 127),(R Z6892 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4284 u22 22) u86 86),Z7813,(R (R Z718 u74 74) u94 94)⟩,⟨Z1712,(R Z5232 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6292,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3268 63),Z7034,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,Z7340,(R u1 Z36 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4827,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5394 u22 22) u86 86),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6627,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z256,Z3746,Z7609,Z256⟩,⟨Z1300,(R Z5006 u12 12),Z1300,Z1300⟩,⟨Z2312,(R Z5816 u102 102),Z2312,Z2312⟩,⟨(R u63 Z3030 63),Z6790,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4048,(R Z7719 u94 94),(R u15 Z524 15)⟩,⟨Z1471,(R Z5139 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z6080,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3197,(R Z6960 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z743 79),Z4376,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,(R (R Z5280 u84 84) u102 102),Z1791,Z1791⟩,⟨(R u100 Z2681 100),Z6440,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨(R u127 Z3300 127),(R Z7081 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7361,(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),Z4897,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),(R Z5533 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2912,(R Z6688 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),Z3793,(R Z7634 u94 94),(R u15 Z305 15)⟩,⟨Z1362,(R Z5035 u12 12),Z1362,Z1362⟩,⟨Z2344,Z5863,Z2344,Z2344⟩,⟨Z3083,(R Z6830 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4106 u12 12),Z7739,(R (R Z613 u74 74) u108 108)⟩,⟨Z1512,Z5178,Z1512,Z1512⟩,⟨(R u113 Z2537 113),(R Z6123 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3227 u94 94),(R Z6988 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4608 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1860 100),(R Z5311 u84 84),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2733 113),(R Z6503 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3351,(R (R Z7113 u74 74) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z147,Z3645,Z7424,Z147⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4926 u12 12) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5707,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u113 Z2955 113),(R Z6720 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z3847,Z7663,Z353⟩,⟨Z1393,(R Z5061 u84 84),Z1393,Z1393⟩,⟨(R Z2371 u42 42),(R Z5988 u94 94),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3110,Z6862,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z658 79),Z4184,Z7768,(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5197 u22 22) u84 84) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6160 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3251 127),Z7007,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u18 Z879 18),Z4732,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R Z1918 u102 102),(R (R Z5337 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2778 u22 22),Z6555,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3412,(R Z7131 u74 74),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7170 u74 74),(R u65 Z21 65)⟩,⟨(R u18 Z973 18),(R Z4783 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1990,(R (R Z5371 u22 22) u86 86),Z1990,Z1990⟩,⟨(R u127 Z2841 127),Z6599,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3706,(R Z7587 u94 94),(R u65 Z225 65)⟩,⟨Z1285,(R (R Z4970 u12 12) u102 102),Z1285,Z1285⟩,⟨(R Z2240 u108 108),(R Z5803 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3004,Z6767,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R Z7697 u94 94),(R u65 Z446 65)⟩,⟨Z1432,(R (R Z5085 u22 22) u86 86),Z1432,Z1432⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6040,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3162 127),(R Z6898 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z4298 u22 22) u86 86),(R Z7834 u108 108),(R (R Z722 u74 74) u94 94)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5247 u84 84),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2652,Z6336,Z2652,Z2652⟩,⟨(R u63 Z3272 63),(R Z7056 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7344 u94 94),(R u1 Z40 1)⟩,⟨Z1063,Z4855,Z1063,Z1063⟩,⟨(R u104 Z2065 104),(R (R Z5405 u22 22) u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2888 104),Z6660,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z270 u22 22),Z3759,Z7620,(R Z270 u22 22)⟩,⟨(R u18 Z1305 18),(R Z5011 u12 12),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2319,Z5828,Z2319,Z2319⟩,⟨(R u127 Z3045 127),Z6812,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4060 u12 12) u22 22) u86 86),(R (R Z7723 u94 94) u108 108),(R u79 Z543 79)⟩,⟨Z1493,Z5146,Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z6088,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3201,Z6972,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z747 79),Z4420,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1800 100),(R Z5288 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2690 100),(R Z6452 u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3319,(R Z7098 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z113,Z3617,(R Z7383 u108 108),Z113⟩,⟨(R u88 Z1159 88),(R Z4907 u12 12),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2112 106),(R Z5558 u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2921 49),Z6696,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3800,(R Z7640 u94 94),(R u15 Z317 15)⟩,⟨Z1370,(R Z5045 u12 12),Z1370,Z1370⟩,⟨Z2350,Z5872,Z2350,Z2350⟩,⟨Z3088,(R Z6835 u94 94),Z3088,Z3088⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4116 u12 12),Z7745,(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1522 u22 22),Z5183,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2542 49),(R Z6132 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3233 63),Z6992,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4628,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1873,(R (R Z5319 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u113 Z2744 113),(R Z6521 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3357,(R Z7117 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3661,(R Z7441 u94 94),(R (R Z165 u12 12) u36 36)⟩,⟨Z1235,(R (R Z4936 u12 12) u84 84),Z1235,Z1235⟩,⟨Z2191,(R Z5722 u102 102),Z2191,Z2191⟩,⟨Z2965,Z6727,Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3858,(R Z7679 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1398,(R Z5067 u84 84),Z1398,Z1398⟩,⟨(R u106 Z2380 106),Z5996,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3119,(R Z6875 u108 108),Z3119,Z3119⟩⟩,⟨⟨Z671,(R (R Z4254 u22 22) u86 86),(R Z7788 u108 108),Z671⟩,⟨(R u88 Z1649 88),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2593 u82 82),(R Z6168 u74 74),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3255 127),Z7012,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z4746 u12 12),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1923,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1923,Z1923⟩,⟨(R Z2800 u102 102),Z6563,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3420,(R Z7136 u74 74),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,Z7304,(R u65 Z25 65)⟩,⟨Z980,(R (R Z4788 u22 22) u86 86),Z980,Z980⟩,⟨(R Z2002 u40 40),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),(R Z6611 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,(R Z7592 u108 108),(R u65 Z233 65)⟩,⟨(R u18 Z1290 18),(R Z4976 u12 12),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z5808 u102 102),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u106 Z3008 106),Z6771,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3976 u12 12),(R Z7703 u94 94),(R u65 Z452 65)⟩,⟨(R Z1441 u84 84),(R Z5106 u102 102),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2478 u40 40),(R Z6060 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3166 127),Z6920,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4306 u22 22) u86 86),(R Z7843 u108 108),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5259 u84 84) u102 102),Z1765,Z1765⟩,⟨(R Z2668 u36 36),(R Z6406 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3292 127),(R Z7060 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R Z7350 u94 94),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R Z4872 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5409 u22 22) u86 86),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u104 Z2897 104),Z6668,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z294 u86 86),Z3763,(R Z7626 u108 108),(R Z294 u86 86)⟩,⟨Z1318,(R (R Z5025 u12 12) u102 102),Z1318,Z1318⟩,⟨Z2329,Z5834,Z2329,Z2329⟩,⟨(R u127 Z3056 127),(R Z6818 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4076 u12 12),(R Z7727 u94 94),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),(R Z5160 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),Z6095,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3211,Z6979,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z751 79),(R Z4480 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5302 u84 84),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2705 49),Z6472,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3324,(R Z7104 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7391 u108 108),(R u65 Z118 65)⟩,⟨Z1174,(R Z4916 u12 12),Z1174,Z1174⟩,⟨Z2135,(R Z5623 u102 102),Z2135,Z2135⟩,⟨(R u49 Z2930 49),Z6707,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,Z7644,(R u79 Z331 79)⟩,⟨Z1377,(R Z5050 u12 12),Z1377,Z1377⟩,⟨Z2357,Z5955,Z2357,Z2357⟩,⟨Z3094,Z6840,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4128 u22 22) u86 86),Z7757,(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5189,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6140 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3238 63),Z6997,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z791 79),Z4680,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1892,(R (R Z5327 u22 22) u86 86),Z1892,Z1892⟩,⟨Z2755,Z6535,Z2755,Z2755⟩,⟨Z3378,(R (R Z7122 u74 74) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3670,(R Z7480 u108 108),(R u100 Z176 100)⟩,⟨Z1242,(R (R (R Z4940 u12 12) u22 22) u86 86),Z1242,Z1242⟩,⟨Z2199,Z5743,Z2199,Z2199⟩,⟨(R Z2986 u42 42),(R Z6732 u74 74),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),Z3864,Z7683,(R u88 Z391 88)⟩,⟨Z1405,(R Z5071 u84 84),Z1405,Z1405⟩,⟨(R u106 Z2387 106),Z6008,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3123 u108 108),Z6881,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z689,(R (R Z4262 u22 22) u86 86),Z7794,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6252 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3259 127),Z7024,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z936,(R (R Z4752 u22 22) u86 86),Z936,Z936⟩,⟨Z1932,(R (R Z5352 u22 22) u86 86),Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),Z6571,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3462,(R Z7149 u74 74),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R (R Z7163 u74 74) u108 108),(R u1 Z7 1)⟩,⟨Z961,(R (R (R Z4768 u22 22) u84 84) u86 86),Z961,Z961⟩,⟨Z1943,(R (R Z5362 u22 22) u86 86),Z1943,Z1943⟩,⟨(R u63 Z2814 63),(R Z6584 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3684,Z7576,Z194⟩,⟨Z1264,(R (R (R Z4947 u12 12) u22 22) u86 86),Z1264,Z1264⟩,⟨Z2229,Z5752,Z2229,Z2229⟩,⟨Z2992,(R Z6739 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3875,(R Z7689 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1420 u12 12),(R (R Z5076 u22 22) u86 86),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6019,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3136 63),(R Z6889 u74 74),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z695,(R (R (R Z4279 u22 22) u86 86) u102 102),(R Z7809 u108 108),Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5226 u84 84) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6276 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3265 63),(R Z7030 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R Z7332 u94 94),(R u65 Z32 65)⟩,⟨(R Z995 u24 24),(R (R Z4795 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2013 104),(R (R Z5391 u22 22) u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2870,Z6620,Z2870,Z2870⟩⟩,⟨⟨Z247,Z3738,Z7601,Z247⟩,⟨(R u18 Z1297 18),(R Z4989 u12 12),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2301,(R Z5813 u102 102),Z2301,Z2301⟩,⟨Z3018,Z6778,Z3018,Z3018⟩⟩,⟨⟨(R Z484 u42 42),Z4028,(R Z7709 u94 94),(R Z484 u42 42)⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6071,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3194,Z6929,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z739 15),Z4348,Z7849,(R u15 Z739 15)⟩,⟨(R Z1787 u36 36),(R Z5267 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2673 u36 36),Z6428,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨(R u127 Z3297 127),(R Z7070 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3598,(R Z7357 u108 108),Z88⟩,⟨Z1129,Z4890,Z1129,Z1129⟩,⟨Z2096,(R (R Z5415 u22 22) u86 86),Z2096,Z2096⟩,⟨(R u88 Z2903 88),(R Z6680 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3771,Z7631,(R (R Z299 u86 86) u102 102)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z5031 u12 12),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2341,Z5859,Z2341,Z2341⟩,⟨Z3068,Z6827,Z3068,Z3068⟩⟩,⟨⟨Z599,(R Z4098 u12 12),(R Z7732 u94 94),Z599⟩,⟨Z1506,Z5166,Z1506,Z1506⟩,⟨(R u113 Z2534 113),(R Z6112 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3224,(R Z6984 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z761 15),(R Z4600 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1854 100),(R Z5308 u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2727 113),(R Z6495 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3335,(R Z7109 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7413,(R u65 Z130 65)⟩,⟨(R u88 Z1228 88),(R (R (R (R Z4921 u12 12) u22 22) u84 84) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5659,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u113 Z2947 113),Z6715,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,Z7650,(R u79 Z344 79)⟩,⟨Z1389,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1389,Z1389⟩,⟨Z2368,Z5983,Z2368,Z2368⟩,⟨Z3101,(R Z6858 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z648 79),Z4172,Z7764,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6155 u74 74),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3248 127),(R Z7004 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4704,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R (R Z5334 u22 22) u86 86),Z1911,Z1911⟩,⟨(R Z2775 u22 22),Z6548,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3397,(R (R Z7127 u74 74) u94 94),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3496,(R Z7167 u74 74),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z967 u84 84),(R Z4778 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u40 40),(R (R Z5368 u22 22) u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2834 127),Z6592,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3699,(R Z7584 u94 94),(R u1 Z211 1)⟩,⟨Z1274,(R (R (R Z4951 u12 12) u22 22) u86 86),Z1274,Z1274⟩,⟨(R Z2236 u108 108),(R Z5794 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3001 106),(R Z6746 u74 74),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R Z7694 u94 94),(R u1 Z415 1)⟩,⟨Z1426,(R (R Z5082 u22 22) u86 86),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6028,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3152 127),(R Z6893 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4290 u22 22) u86 86),Z7815,(R Z719 u74 74)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5234 u84 84),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2636 113),Z6311,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3269 63),Z7035,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,Z7341,(R u1 Z37 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4832,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5395 u22 22) u86 86),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6655 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z260,Z3747,Z7611,Z260⟩,⟨(R u18 Z1302 18),(R Z5008 u12 12),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2313,Z5823,Z2313,Z2313⟩,⟨(R u63 Z3031 63),(R Z6807 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4052 u12 12),(R Z7720 u94 94),(R u15 Z530 15)⟩,⟨Z1490,Z5142,Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6083 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3198,Z6961,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z744 79),(R Z4388 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),(R (R Z5281 u84 84) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2684,Z6446,Z2684,Z2684⟩,⟨Z3316,(R Z7095 u74 74),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R Z7365 u108 108),(R u1 Z101 1)⟩,⟨(R Z1154 u24 24),Z4900,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),(R Z5553 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2914 49),Z6691,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3794,(R Z7637 u94 94),(R u15 Z308 15)⟩,⟨Z1364,(R Z5042 u12 12),Z1364,Z1364⟩,⟨Z2345,Z5865,Z2345,Z2345⟩,⟨Z3085,(R Z6831 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4108 u12 12),Z7742,(R (R Z614 u74 74) u108 108)⟩,⟨Z1513,Z5179,Z1513,Z1513⟩,⟨(R u113 Z2538 113),(R Z6124 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3228 u94 94),(R Z6989 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4612 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5312 u84 84),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2738 113),(R Z6512 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3352,(R Z7114 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z153,Z3647,Z7426,Z153⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z4928 u12 12) u84 84) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5719 u102 102),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u113 Z2956 113),Z6721,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3848,Z7665,(R Z375 u40 40)⟩,⟨Z1394,(R Z5062 u84 84),Z1394,Z1394⟩,⟨(R u106 Z2375 106),Z5991,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3112,Z6870,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z659 79),Z4188,(R Z7771 u108 108),(R u79 Z659 79)⟩,⟨Z1629,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2572 113),(R Z6163 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3252 127),Z7008,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R (R Z4735 u12 12) u22 22) u86 86),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R Z1919 u102 102),(R (R Z5338 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2779 u22 22),Z6556,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3413,(R Z7133 u74 74),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R Z7171 u74 74),(R u65 Z22 65)⟩,⟨(R u18 Z974 18),(R (R Z4784 u22 22) u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1998 u40 40),(R (R Z5372 u22 22) u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2846 127),Z6600,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,Z7588,(R u65 Z226 65)⟩,⟨Z1286,(R Z4971 u12 12),Z1286,Z1286⟩,⟨Z2241,(R Z5804 u102 102),Z2241,Z2241⟩,⟨(R u106 Z3005 106),(R Z6768 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R (R Z7700 u94 94) u108 108),(R u65 Z447 65)⟩,⟨Z1433,(R (R Z5086 u22 22) u86 86),Z1433,Z1433⟩,⟨Z2454,Z6043,Z2454,Z2454⟩,⟨(R u127 Z3163 127),(R Z6899 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4300 u22 22) u86 86),Z7837,(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1737 u42 42),(R (R Z5249 u84 84) u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2654,Z6339,Z2654,Z2654⟩,⟨(R u63 Z3273 63),(R (R Z7057 u74 74) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3578,(R Z7345 u94 94),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1064,Z4857,Z1064,Z1064⟩,⟨(R u104 Z2066 104),(R (R Z5406 u22 22) u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2889 88),Z6663,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z272 u22 22),Z3760,Z7622,(R Z272 u22 22)⟩,⟨(R u18 Z1306 18),(R (R Z5021 u12 12) u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2326,Z5829,Z2326,Z2326⟩,⟨(R u127 Z3049 127),Z6814,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4064 u12 12),(R (R Z7724 u94 94) u108 108),(R u79 Z544 79)⟩,⟨(R Z1494 u94 94),Z5147,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),Z6089,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3203,Z6974,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z748 79),(R Z4436 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1801 100),(R Z5291 u84 84),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2695 u84 84),Z6453,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3320,(R Z7101 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7388 u108 108),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R Z4910 u12 12),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2113 106),(R Z5599 u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2926 49),Z6700,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3810,(R Z7641 u94 94),(R u15 Z318 15)⟩,⟨Z1371,(R Z5046 u12 12),Z1371,Z1371⟩,⟨Z2351,(R Z5882 u74 74),Z2351,Z2351⟩,⟨Z3091,(R Z6836 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z618,(R Z4120 u12 12),Z7746,Z618⟩,⟨(R Z1526 u22 22),Z5184,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2543 49),(R Z6135 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3234 63),Z6993,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4644,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1874,(R (R Z5323 u22 22) u86 86),Z1874,Z1874⟩,⟨(R u113 Z2745 113),(R Z6524 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3359,(R (R Z7118 u74 74) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3663,(R Z7442 u94 94),(R (R Z166 u12 12) u36 36)⟩,⟨Z1236,(R (R (R Z4937 u12 12) u22 22) u86 86),Z1236,Z1236⟩,⟨Z2192,(R Z5723 u102 102),Z2192,Z2192⟩,⟨Z2969,Z6728,Z2969,Z2969⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3860,(R Z7680 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1399,(R Z5068 u84 84),Z1399,Z1399⟩,⟨(R u106 Z2381 106),Z5999,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3120 u108 108),(R Z6876 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z678,(R (R Z4256 u22 22) u86 86),(R Z7789 u108 108),Z678⟩,⟨(R u88 Z1650 88),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2594,Z6236,Z2594,Z2594⟩,⟨(R u127 Z3256 127),Z7013,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4747 u12 12),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1929,(R (R Z5348 u22 22) u86 86),Z1929,Z1929⟩,⟨(R Z2801 u86 86),Z6564,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3452,(R Z7141 u74 74),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7321 u94 94),(R u65 Z27 65)⟩,⟨(R u18 Z984 18),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u104 Z2004 104),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2852 127),(R Z6612 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3729,Z7593,(R u65 Z237 65)⟩,⟨(R u18 Z1293 18),(R Z4977 u12 12),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z5809 u102 102),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3009,(R Z6774 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z3986 u22 22) u86 86),(R Z7704 u94 94),(R Z455 u74 74)⟩,⟨(R Z1442 u84 84),Z5110,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2479 u40 40),Z6063,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3175,(R Z6921 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4308 u22 22) u86 86),(R Z7844 u108 108),(R u15 Z729 15)⟩,⟨Z1782,(R Z5262 u84 84),Z1782,Z1782⟩,⟨Z2669,(R Z6408 u94 94),Z2669,Z2669⟩,⟨(R u127 Z3293 127),(R (R Z7063 u74 74) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3589,(R Z7351 u94 94),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1071 u86 86),(R Z4875 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2076 104),(R (R Z5411 u22 22) u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2898 88),Z6672,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z295 u102 102),Z3764,Z7627,(R Z295 u102 102)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z5026 u12 12) u102 102),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2330,Z5853,Z2330,Z2330⟩,⟨(R u127 Z3057 127),Z6819,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4080 u12 12),(R Z7728 u94 94),(R u79 Z555 79)⟩,⟨Z1499,(R Z5161 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6096,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3214,Z6980,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z752 79),Z4492,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1847 100),(R Z5303 u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2706 49),Z6480,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3325,(R Z7105 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7392,(R u65 Z126 65)⟩,⟨Z1181,(R Z4917 u12 12),Z1181,Z1181⟩,⟨(R u106 Z2167 106),Z5628,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2932 49),Z6708,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3826,Z7646,(R u79 Z334 79)⟩,⟨Z1381,(R Z5051 u12 12),Z1381,Z1381⟩,⟨Z2358,Z5956,Z2358,Z2358⟩,⟨Z3095,Z6845,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z634 15),Z4136,(R Z7759 u108 108),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5190,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6147 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3240 63),Z6998,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4684,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1893,(R (R Z5328 u22 22) u86 86),Z1893,Z1893⟩,⟨Z2756,Z6536,Z2756,Z2756⟩,⟨Z3380,(R (R (R Z7123 u74 74) u94 94) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z178,Z3672,Z7483,Z178⟩,⟨Z1254,(R (R (R Z4941 u12 12) u22 22) u86 86),Z1254,Z1254⟩,⟨Z2209,Z5746,Z2209,Z2209⟩,⟨(R Z2988 u42 42),(R Z6735 u74 74),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 Z392 104),Z3866,Z7685,(R u104 Z392 104)⟩,⟨Z1407,(R Z5072 u84 84),Z1407,Z1407⟩,⟨Z2390,(R Z6011 u108 108),Z2390,Z2390⟩,⟨Z3124,Z6882,Z3124,Z3124⟩⟩,⟨⟨Z690,(R (R Z4266 u22 22) u86 86),Z7795,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5208 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6256,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3260 127),Z7025,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z939 u17 17),Z4757,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1933,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u102 102),Z6572,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3464,(R Z7150 u74 74),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37041 ok37041)
