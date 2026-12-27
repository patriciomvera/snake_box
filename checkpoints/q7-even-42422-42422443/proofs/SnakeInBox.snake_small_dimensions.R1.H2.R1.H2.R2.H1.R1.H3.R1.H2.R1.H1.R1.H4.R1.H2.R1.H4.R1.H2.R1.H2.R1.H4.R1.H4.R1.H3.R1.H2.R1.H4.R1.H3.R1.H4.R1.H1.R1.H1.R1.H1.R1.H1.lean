import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 7748515317645549535288) (lf 57349)) (node (lf 85837127663780156267462668) (lf 1116976278524985368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 105012487749640) (lf 614467) (lf 614467)) (node (lf 110620845065368920025317422) (lf 882780298319003656) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9740061028098481635332) (lf 3539297) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 136349911810076) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 1098959680724262932) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 828739301008506892) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 1080953530431176720) (lf 11745222795) (lf 11745222795)) (node (lf 1974417) (lf 1671348) (lf 1974417) (lf 1974417)) (node (lf 138003407855819) (lf 1004411580500721714) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 9002920916466635718676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838659603) (lf 15033720928) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023577) (lf 16913105020) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638241477) (lf 111063492952138) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 8560054953404329705510) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3522881) (lf 107759387836476) (lf 1597575)) (node (lf 1319063) (lf 8265006119719660945432) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 1098953083654496264) (lf 56630687948871) (lf 56630687948871)) (node (lf 8657969261) (lf 765686707470549000) (lf 8657969261) (lf 8657969261))) (node (node (lf 2885804043) (lf 3260781) (lf 2885804043) (lf 2885804043)) (node (lf 31338833174565) (lf 13691682856) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668972421186) (lf 111063492804644) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440393833) (lf 1044912086343712780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956873) (lf 963859940924637212) (lf 9731956873) (lf 9731956873)) (node (lf 102816619585683) (lf 7084387493895012302902) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 122607895281720) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 91266713174052) (lf 1056863) (lf 1056863))) (node (node (lf 31338296188949) (lf 1135030262339436640) (lf 31338296188949) (lf 31338296188949)) (node (lf 1116998273120780440) (lf 136354475212896) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16040911015) (lf 122609640243282) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 891803990382575654) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9003056050843736145988) (lf 9463472261)) (node (lf 6509830173) (lf 9150566928849641881624) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 945860934504169484) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 9002839845076273135624) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994520702000933650442) (lf 1135012667535654952) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 2007189) (lf 1004400584578973734) (lf 2007189) (lf 2007189)) (node (lf 17249018089) (lf 747678906030800916) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013723795) (lf 100067639058486) (lf 12013723795) (lf 12013723795)) (node (lf 134152768102548) (lf 8855301948771138011194) (lf 134152768102548) (lf 134152768102548)) (node (lf 876647) (lf 127558314950716) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 101161244229668) (lf 1958111) (lf 1958111))) (node (node (lf 12416393353) (lf 864770297587630096) (lf 12416393353) (lf 12416393353)) (node (lf 1126004372998078618) (lf 8855419053356566134862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117024664621465828) (lf 134153237332076) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 9003056034351061729318) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 1099005860212736104) (lf 9597689991)) (node (lf 15101075617) (lf 1008905283047260188) (lf 15101075617) (lf 15101075617)) (node (lf 112713566560397) (lf 860288693830090772) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641320629) (lf 9002920909869565952008) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112710479093893) (lf 89619861889040) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 13691633710) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761433) (lf 1099000915765919782) (lf 1761433) (lf 1761433)) (node (lf 16980599003) (lf 8560117993903508357140) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312403) (lf 1008908582051905594) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 136352327729216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 107759388057668) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 108857825738788) (lf 17249050865) (lf 17249050865))) (node (node (lf 8043618171440365453450) (lf 138548129792016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 127558314950719) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 6272559592575707807752) (lf 16846250187) (lf 16846250187)) (node (lf 3457321) (lf 1098976173398392882) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548869) (lf 3391803) (lf 9002893914660080746552) (lf 548869)) (node (lf 720662262378037388) (lf 12080840728) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 1004411577682149384) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 1044909887320260616) (lf 16175194287) (lf 16175194287))) (node (node (lf 84122371432581) (lf 3260771) (lf 84122371432581) (lf 84122371432581)) (node (lf 56628540137479) (lf 1135019266753396764) (lf 56628540137479) (lf 56628540137479)) (node (lf 7584096335) (lf 105014769303588) (lf 7584096335) (lf 7584096335)) (node (lf 7986798679) (lf 76973061996556) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892968591) (lf 864780748853870616) (lf 13892968591) (lf 13892968591)) (node (lf 63225878470707) (lf 15033860192) (lf 63225878470707) (lf 63225878470707)) (node (lf 999919527894007962) (lf 1044957721042681906) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 114852675792889672121417788) (lf 81371108966420) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893319) (lf 16912769148) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297269) (lf 131955220676686) (lf 136901614297269) (lf 136901614297269)) (node (lf 7449944167) (lf 111063493083210) (lf 7449944167) (lf 7449944167)) (node (lf 3457287) (lf 801731999311478822) (lf 3457287) (lf 3457287)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 108858899480636) (lf 7158066364012550996100)) (node (lf 1269911) (lf 113259898847256) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 105012755988492) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663541480) (lf 765686710691774472) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 57728185999399) (lf 837769590141796392) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698602707) (lf 12818546724) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543863466164280) (lf 1044912086343974924) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 720655664502898824) (lf 1134996726765027356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929043885775664726162) (lf 918839889314185270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843423) (lf 1098983324787834936) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 909820588183601188) (lf 2105595) (lf 2105595))) (node (node (lf 10330428896601853558792) (lf 5756068777307456864272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064422427) (lf 138555109113976) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076870068535266164902) (lf 127556167467100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227925) (lf 91266713354278) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 1098987168514932806) (lf 13221601413)) (node (lf 4362346513) (lf 98966515810332) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 1044957718492545036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 74772965195784) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094371930116) (lf 3219847) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12550791339) (lf 14630469672) (lf 12550791339) (lf 12550791339)) (node (lf 65426781003847) (lf 882810541465698342) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 9002758786880050085908) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161436819) (lf 837769597188259894) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 131953878499386) (lf 31339772698647) (lf 31339772698647)) (node (lf 942187) (lf 891820491177246788) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 107756703416356) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 12080775184) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 9298240000213807661152) (lf 68723839311931) (lf 68723839311931)) (node (lf 136355549880548) (lf 630578717038575624) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522847) (lf 828755793951522858) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 11208351879) (lf 11208351879)) (node (lf 319523) (lf 8855274910680699322396) (lf 319523) (lf 319523)) (node (lf 13758972044) (lf 1004410478975811604) (lf 13758972044) (lf 13758972044)) (node (lf 16980582645) (lf 74774039199752) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171471) (lf 123156241842243) (lf 1171471) (lf 1171471)) (node (lf 11745452175) (lf 837769598329110582) (lf 11745452175) (lf 11745452175)) (node (lf 1843353) (lf 1004411579963850794) (lf 1843353) (lf 1843353)) (node (lf 16846250203) (lf 891794094777925652) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516071190661) (lf 12886237248) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 1008918479602712640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 1099000917779185732) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 115454895603748) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 6862891440528599253016) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 666607518017028104) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 7231790284410349322248) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260715) (lf 9002920932959310135346) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 101162318266424) (lf 77978150488493595035746308)) (node (lf 86321998758028) (lf 7084369463003828371480) (lf 86321998758028) (lf 86321998758028)) (node (lf 178125514752004) (lf 1004418174752014344) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040911023) (lf 6789149491433807593480) (lf 16040911023) (lf 16040911023))) (node (node (lf 83572078723204) (lf 3178857) (lf 83572078723204) (lf 83572078723204)) (node (lf 100617059360903) (lf 8265105201110486532124) (lf 100617059360903) (lf 100617059360903)) (node (lf 184725470445646) (lf 105015708942372) (lf 184725470445646) (lf 184725470445646)) (node (lf 16712130743) (lf 765688906493804556) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973581) (lf 1080953530968047640) (lf 1140973581) (lf 1140973581)) (node (lf 11289920815357227327522) (lf 117661435854934) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725987057755) (lf 1099000916571226162) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946164) (lf 1098959680724369428) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12282159239) (lf 1008919577168183374) (lf 12282159239) (lf 12282159239)) (node (lf 106115288703129) (lf 123159664394326) (lf 106115288703129) (lf 106115288703129)) (node (lf 7449927751) (lf 1099000918181838922) (lf 7449927751) (lf 7449927751)) (node (lf 3260681) (lf 828753594928267302) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 115455969345596) (lf 2483101701)) (node (lf 1237135) (lf 131951596797976) (lf 1237135) (lf 1237135)) (node (lf 127007486173319) (lf 860285394758287372) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852679219) (lf 828737102253850632) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 3195253) (lf 13624254603) (lf 13624254603)) (node (lf 57727112224777) (lf 1116992771199516712) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 12818677796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 828743699055018004) (lf 16712130805) (lf 16712130805))) (node (node (lf 3422724115) (lf 548904) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 117659958689846) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843297) (lf 122608700391484) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 828760191729549348) (lf 2105535) (lf 2105535))) (node (node (lf 10268893321) (lf 702640709391581200) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 1117010369023246422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642341) (lf 14966161500) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375385) (lf 9002893904764476096550) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 111057922916426) (lf 1006706695)) (node (lf 10805813393) (lf 112160655343644) (lf 10805813393) (lf 10805813393)) (node (lf 120410282221707) (lf 1098955282677751820) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867123) (lf 882780299929878536) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 15772115115) (lf 16912449576) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248672278) (lf 945860936248999974) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 801722101559345172) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 1008906383028650038) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258007) (lf 9298239979323086733370) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925349) (lf 945863686705791044) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 6174507044) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 105562780467216) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265465914) (lf 122605479125012) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315742795) (lf 630578718649188360) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 8560172049193664806954) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 13356032135) (lf 13356032135)) (node (lf 1400995) (lf 8855301932278463594524) (lf 1400995) (lf 1400995)) (node (lf 7449731147) (lf 1004418175557320724) (lf 7449731147) (lf 7449731147)) (node (lf 16712114357) (lf 1098953083654602760) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301723147) (lf 98966986424336) (lf 5301723147) (lf 5301723147)) (node (lf 96218744414351) (lf 1135007173736103990) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 105014769844266) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1044916484390223892) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 1008911880586788928) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 9298239982621621616704) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 1044943978019749958) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 134148203970596) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537050976269) (lf 8264843990133075312664) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 74773166325768) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441399517284) (lf 8559955857719852957704) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457327) (lf 882806686598266936) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1098979471933669432) (lf 1335429)) (node (lf 778273) (lf 7084387477402337886232) (lf 778273) (lf 778273)) (node (lf 15369609413) (lf 1044940126038065160) (lf 15369609413) (lf 15369609413)) (node (lf 62129856946281) (lf 8560036922513145774088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 1035927981531652258) (lf 100067638165544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 184725470445584) (lf 107764957872164) (lf 184725470445584) (lf 184725470445584)) (node (lf 16577781943) (lf 828739303424589836) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 837759151358033948) (lf 2214731789) (lf 2214731789)) (node (lf 100617462112403) (lf 1008919578309034062) (lf 100617462112403) (lf 100617462112403)) (node (lf 1567320846489067610) (lf 1004410481391730744) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17181942004) (lf 91263491948580) (lf 17181942004) (lf 17181942004))) (node (node (lf 1253401) (lf 1008926174237950042) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 131956025983066) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16577798375) (lf 1044950575089516626) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 8560118003799113007142) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 1099005860212703292) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 963882480644571160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 882810539720867852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255332403) (lf 7748461248061741924360) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624369291) (lf 3342709) (lf 13624369291) (lf 13624369291)) (node (lf 10920940896786378440712) (lf 12885426216) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16443400389) (lf 134155384815652) (lf 16443400389) (lf 16443400389)) (node (lf 17249018101) (lf 1044916484390027284) (lf 17249018101) (lf 17249018101))) (node (node (lf 10134659219) (lf 123156241842216) (lf 10134659219) (lf 10134659219)) (node (lf 134152768102578) (lf 138550679928886) (lf 134152768102578) (lf 134152768102578)) (node (lf 140752589668512) (lf 12818546748) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056383) (lf 101159096746020) (lf 2056383) (lf 2056383))) (node (node (lf 10268876937) (lf 8043483056850111528976) (lf 10268876937) (lf 10268876937)) (node (lf 138001260109979) (lf 1135030265090900064) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196222757368004648) (lf 127558314983528) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522841) (lf 1044926379995136038) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3227987) (lf 1098993765584830546) (lf 4764852231)) (node (lf 12953329817) (lf 864790094971142172) (lf 12953329817) (lf 12953329817)) (node (lf 8043708269824413548682) (lf 860278798225293332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1675405039932162148) (lf 7453376393276635529224) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10537279629) (lf 3441023) (lf 10537279629) (lf 10537279629)) (node (lf 1392780) (lf 138552156323880) (lf 1392780) (lf 1392780)) (node (lf 14430036119) (lf 1044957720237375526) (lf 14430036119) (lf 14430036119)) (node (lf 8255266875) (lf 7305739396888977145876) (lf 8255266875) (lf 8255266875))) (node (node (lf 1243008891927830532) (lf 12483584058) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 101717107957927) (lf 117660629778496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 122608700588100) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 107758314094628) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111123) (lf 119856431841296) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 107764958093380) (lf 532543) (lf 532543)) (node (lf 8255266859) (lf 8559919828922833928200) (lf 8255266859) (lf 8255266859)) (node (lf 3211559) (lf 7231952437086679138354) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (node (lf 10773348921001831055364) (lf 117658213859356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644899552838074382) (lf 105013293449236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443547829) (lf 7231790286609372577804) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956875) (lf 10939924496) (lf 9731956875) (lf 9731956875)) (node (lf 1433745) (lf 12886376512) (lf 1433745) (lf 1433745)) (node (lf 67626206978123) (lf 1004403883919212594) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558109) (lf 9002893894868871446548) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1237015) (lf 1671203) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 14631403610) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564549) (lf 1098987168514957382) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 6789167522324991524902) (lf 3219847) (lf 3219847))) (node (node (lf 85835946946058649289785356) (lf 819738698689347608) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17248559289) (lf 860285394489851912) (lf 17248559289) (lf 17248559289)) (node (lf 7584210991) (lf 765686706262540296) (lf 7584210991) (lf 7584210991)) (node (lf 3195187) (lf 1044936275599523896) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 882806688208945208) (lf 90117)) (node (lf 85837127663781805736230924) (lf 95667712540696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 122604673794056) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 891787497707962376) (lf 16175194347) (lf 16175194347))) (node (node (lf 9740061028098951421958) (lf 3162467) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 30239724199943) (lf 138548935098396) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998050958) (lf 1099000914557960212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 76969840771084) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 1116982327450206224) (lf 13892706443) (lf 13892706443)) (node (lf 131954281660560) (lf 13825900622) (lf 131954281660560) (lf 131954281660560)) (node (lf 120410684874907) (lf 1004413779524010034) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 945837291782946836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659591) (lf 16107044899) (lf 5838659591) (lf 5838659591)) (node (lf 66524279021593) (lf 117661569302606) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443547845) (lf 122609103241290) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 801731997163995174) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1098986069003108412) (lf 1204363)) (node (lf 1319055) (lf 9150449835259330035736) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 1099000913752653832) (lf 56630687883271) (lf 56630687883271)) (node (lf 13577380161132323242088) (lf 7231889363602151653384) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033287691) (lf 3309933) (lf 5033287691) (lf 5033287691)) (node (lf 22542605918217) (lf 123157382692904) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470404365078690807826) (lf 122609103093796) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621122665) (lf 76973062193164) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731940489) (lf 981874339434151964) (lf 9731940489) (lf 9731940489)) (node (lf 133603213631667) (lf 918836590779252790) (lf 133603213631667) (lf 133603213631667)) (node (lf 778331) (lf 1044940129259290680) (lf 778331) (lf 778331)) (node (lf 974959) (lf 1098969576328445988) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 1117024659922944112) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120764056) (lf 138553498501216) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 16577781959) (lf 1098993770618060882) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 909818389160493094) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 1098986069003436100) (lf 10000343173)) (node (lf 2214797329) (lf 9298140881439586730008) (lf 2214797329) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 1004418175020449804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662515) (lf 882780298319200264) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206973497100812292) (lf 3506553) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10994736881380318601250) (lf 1671208) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443285653) (lf 1004403883113906214) (lf 16443285653) (lf 16443285653)) (node (lf 141303956185273) (lf 7231871355800711905300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 105565197197376) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9150449853951027707962) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 12818677820) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 1044936275599491108) (lf 1958079) (lf 1958079))) (node (node (lf 6789122479188201341064) (lf 9664004112) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998013082) (lf 8265123247394833252438) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131957033582820) (lf 134148204101727) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440927) (lf 1098969576329019430) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 8265006124671490523280) (lf 1135006072613863452) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13758972100) (lf 1004403881905946644) (lf 13758972100) (lf 13758972100)) (node (lf 16980549875) (lf 945830694713180168) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758472325) (lf 89620667195420) (lf 13758472325) (lf 13758472325)) (node (lf 11142328850567594852366) (lf 113261375242286) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16711950551) (lf 860288695306485802) (lf 16711950551) (lf 16711950551)) (node (lf 16980598971) (lf 828743702544842772) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147925139) (lf 1080966176089964602) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 122608700719172) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 1098987168514752548) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 8265123208911926280208) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 860264503768612872) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 6567707497755597504520) (lf 16846250155) (lf 16846250155)) (node (lf 3522857) (lf 8560172053591711318066) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 90119) (lf 3440955) (lf 8560181064089500958776) (lf 90119)) (node (lf 720662262378037388) (lf 112162266873880) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1728707) (lf 909832137216704520) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 74774038741000) (lf 16040943823) (lf 16040943823))) (node (node (lf 684626317392527492) (lf 3309923) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 7896134290838605381660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510206993) (lf 122606955348004) (lf 6510206993) (lf 6510206993)) (node (lf 7986798647) (lf 6789149493632830849036) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842263877932630150) (lf 112161126023192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225610002451) (lf 16107602032) (lf 63225610002451) (lf 63225610002451)) (node (lf 1126021967331868826) (lf 105015306715186) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852565098911132447113276) (lf 1098959680724238356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282175639) (lf 119860458971226) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 136353267253326) (lf 106115288719513) (lf 106115288719513)) (node (lf 7986815079) (lf 111057922941002) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 8560090982201348735014) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3260741) (lf 111056849027132) (lf 1089541)) (node (lf 1269903) (lf 117657945423896) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 122604942032908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 7231925392399170682888) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 57727112241161) (lf 864791188308672552) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134419) (lf 14966030372) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259417144) (lf 76973062455308) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1204243) (lf 102265520603176) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 9150449851752004452406) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827035) (lf 1098979471933562936) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 93464662720548) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598984) (lf 7084234350616960499728) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 32439015923739) (lf 981897982155374670) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 127558314950748) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 1098969576328626214) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 1098987168515063878) (lf 13221666949)) (node (lf 6509830161) (lf 837755296490520604) (lf 6509830161) (lf 6509830161)) (node (lf 120410416455883) (lf 105012756578316) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 1044909887320457224) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940491) (lf 3391869) (lf 9731940491) (lf 9731940491)) (node (lf 11745452171) (lf 15033172008) (lf 11745452171) (lf 11745452171)) (node (lf 47834326425623) (lf 1004410480183771174) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 6789167512429386874900) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 138550948364346) (lf 65424767508519) (lf 65424767508519)) (node (lf 876579) (lf 1004411581708681284) (lf 876579) (lf 876579)) (node (lf 8658067577) (lf 108856349261860) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644171) (lf 1135006071808557072) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 122604673818632) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925227) (lf 6124949611188743929864) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 1044928579018129450) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 13355835527) (lf 13355835527)) (node (lf 352291) (lf 9150422815860589019164) (lf 352291) (lf 352291)) (node (lf 13758922892) (lf 1004411578487455764) (lf 13758922892) (lf 13758922892)) (node (lf 139104933028021) (lf 1098953083654471688) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154255887) (lf 734170311808974864) (lf 3154255887) (lf 3154255887)) (node (lf 16040452267) (lf 864791196093382710) (lf 16040452267) (lf 16040452267)) (node (lf 2039961) (lf 122606955757610) (lf 2039961) (lf 2039961)) (node (lf 16846250171) (lf 909808493555843092) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876933) (lf 12885450816) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 1080976073640771648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 1004413780866187334) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 115455969345572) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521685) (lf 7084252369413516525592) (lf 51129505521685) (lf 51129505521685)) (node (lf 70922862567481) (lf 1004384089891045384) (lf 70922862567481) (lf 70922862567481)) (node (lf 13429788193594314408036) (lf 7305577260705321746440) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 1098976173398655026) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 1098979471933538360) (lf 1106053)) (node (lf 87971467526284) (lf 100065759117336) (lf 87971467526284) (lf 87971467526284)) (node (lf 1459221259480481796) (lf 74772965220360) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040714415) (lf 747672308961034248) (lf 16040714415) (lf 16040714415))) (node (node (lf 83572548509830) (lf 3211625) (lf 83572548509830) (lf 83572548509830)) (node (lf 127005875364007) (lf 9298239962830412316700) (lf 127005875364007) (lf 127005875364007)) (node (lf 184724396556304) (lf 122607894986788) (lf 184724396556304) (lf 184724396556304)) (node (lf 16577880279) (lf 9002812825677532119052) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973577) (lf 89620666974236) (lf 1140973577) (lf 1140973577)) (node (lf 11289920813158002606098) (lf 119860459110490) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555816989) (lf 105015708975160) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754468946164) (lf 765703198936973348) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429642887) (lf 1080977171206242382) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184565) (lf 131955757547606) (lf 136902151184565) (lf 136902151184565)) (node (lf 6912794663) (lf 115461539463250) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 7231952430489609371686) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 127550328897596) (lf 4630585349)) (node (lf 1826967) (lf 136349643374616) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 1004400582834143244) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986896979) (lf 7231952413996934955016) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476787339) (lf 3228021) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999369) (lf 864793387331960872) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728709) (lf 14966161444) (lf 1728709) (lf 1728709)) (node (lf 16712130793) (lf 81367887282196) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570207763) (lf 13691543592) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573461) (lf 123157516910646) (lf 134702322573461) (lf 134702322573461)) (node (lf 8657838173) (lf 122608834625596) (lf 8657838173) (lf 8657838173)) (node (lf 2056439) (lf 97860561813540) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 6862891436130552741904) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 1008926176989413466) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642281) (lf 134148203995228) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 9002902911963730853926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 1098989367538319434) (lf 2617319431)) (node (lf 12953329821) (lf 1134992876326158364) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 1099000914021089292) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 8560172030501967134728) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13758472331) (lf 3359103) (lf 13758472331) (lf 13758472331)) (node (lf 102816082649227) (lf 123158993305640) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 1004418176765280294) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 9002812830075578630164) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243008891927830546) (lf 1080963977066709046) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 93696104730989123407855654) (lf 9298276008120105762874) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990885) (lf 1004418178778546244) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 127550328635428) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 8265006115321614434320) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 12818571300) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315742763) (lf 7231754255613330292744) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 945849386410852394) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466531) (lf 9150449837458353291292) (lf 1466531) (lf 1466531)) (node (lf 7449731143) (lf 122605479362580) (lf 7449731143) (lf 7449731143)) (node (lf 16980549861) (lf 666609713080860684) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154239495) (lf 819744752043212816) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971431) (lf 864793395116638266) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 93465736896554) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 81371108704276) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147990677) (lf 1080969474624847936) (lf 12147990677) (lf 12147990677)) (node (lf 35737953558553) (lf 9298276011418640646208) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 1044957722384859206) (lf 7852630117) (lf 7852630117)) (node (lf 9482761497348356702400) (lf 127550597431332) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 51129237020685) (lf 9150287705672744402968) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 122604673597448) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1639378441600868452) (lf 666607518889443336) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506479) (lf 891813885987225656) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 891820483057057852) (lf 1138823)) (node (lf 221199) (lf 9297996766251510611992) (lf 221199) (lf 221199)) (node (lf 13758931077) (lf 1044957718224109576) (lf 13758931077) (lf 13758931077)) (node (lf 7584211053) (lf 747672312182259720) (lf 7584211053) (lf 7584211053))) (node (node (lf 1812045835) (lf 3178861) (lf 1812045835) (lf 1812045835)) (node (lf 1035923583015338118) (lf 102266661453864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 122608700391460) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 8560117989505461846028) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731785) (lf 864780749122306076) (lf 2214731785) (lf 2214731785)) (node (lf 133602945179827) (lf 1135020367875637326) (lf 133602945179827) (lf 133602945179827)) (node (lf 1567305453124927516) (lf 1004411580903374904) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056891) (lf 882796790993436708) (lf 1056891) (lf 1056891))) (node (node (lf 13745439023113) (lf 1135026963804553306) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780468) (lf 136354072559706) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15638257863) (lf 1044957723190165586) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 828753598149492774) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 134148204101692) (lf 2483200005)) (node (lf 2214830105) (lf 981896879154085912) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1004410478438940684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7718199347) (lf 828737104401334280) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 112163071459368) (lf 1400875) (lf 1400875)) (node (lf 14161584277) (lf 1004396186532397094) (lf 14161584277) (lf 14161584277)) (node (lf 16712114409) (lf 81371108507668) (lf 16712114409) (lf 16712114409))) (node (node (lf 10403094675) (lf 131952334995496) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 1008918478931623990) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 843877) (lf 6376095804) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 882806686598234148) (lf 2023663) (lf 2023663))) (node (node (lf 12416393365) (lf 8264843985735028801552) (lf 12416393365) (lf 12416393365)) (node (lf 138001260044443) (lf 1135043459230433400) (lf 138001260044443) (lf 138001260044443)) (node (lf 136905372803303) (lf 1099005865245966440) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 91266713616422) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3277139) (lf 127550597431388) (lf 4764917767)) (node (lf 15100813465) (lf 12080873500) (lf 15100813465) (lf 15100813465)) (node (lf 8634004080183119200394) (lf 1004393986301149204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1675407238955417700) (lf 891787499184635912) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 837768498414829614) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 122606687453222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 7453313349478921994260) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516071190675) (lf 112162669617210) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 119859653066816) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892547) (lf 1044942878508122180) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 1044942872669356068) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 123154966773776) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 122608834625599) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 630578721870413832) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 9002839868166017318962) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10773348921001831055364) (lf 119857237147676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 81371108990996) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298276040563618513076) (lf 666609717912698892) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731956871) (lf 112161125957648) (lf 9731956871) (lf 9731956871)) (node (lf 1974447) (lf 112163072409664) (lf 1974447) (lf 1974447)) (node (lf 51133398212635) (lf 122607492366386) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558077) (lf 891794096254402580) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3691192343) (lf 1671331) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 15034056800) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 1099000917913403462) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 765703200144965670) (lf 3227907) (lf 3227907))) (node (node (lf 85837127537679366701088780) (lf 864774695634141208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 1004400582565707784) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960527) (lf 801715503818375176) (lf 7449960527) (lf 7449960527)) (node (lf 3227955) (lf 101162318004280) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 8560172056890246201400) (lf 155653)) (node (lf 86322065875085) (lf 819754098428919832) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 882810539452432392) (lf 1614019) (lf 1614019)) (node (lf 16175194343) (lf 909801896485879816) (lf 16175194343) (lf 16175194343))) (node (node (lf 9740061028098951421956) (lf 3195235) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 56628540203047) (lf 981896879422521372) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 105014500835364) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896983) (lf 882782497342259212) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222791) (lf 1134996725959720976) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 14362771542) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 122607492628530) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 945837292856688660) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 16107462768) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 119860592590926) (lf 106115288719541) (lf 106115288719541)) (node (lf 134155989721284) (lf 1044946177043005514) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326211) (lf 7231925408891845099558) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3178821) (lf 108857825738812) (lf 1335435)) (node (lf 1564833) (lf 9298023787849274884120) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 860268902083624972) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194345) (lf 765686709618032648) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033385995) (lf 3342701) (lf 5033385995) (lf 5033385995)) (node (lf 57727112241189) (lf 131953475846184) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470512451469747699730) (lf 115461539381284) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077753) (lf 8560172032700990390284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715085) (lf 1008895937198424092) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 9297996782744185028662) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778327) (lf 105015709368376) (lf 778327) (lf 778327)) (node (lf 974943) (lf 828755793682972708) (lf 974943) (lf 974943))) (node (node (lf 10330320810210796666888) (lf 1135039058432458864) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 1098993765584724050) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 91265639612454) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 9002920943954426413126) (lf 13221568645)) (node (lf 4362346521) (lf 9150593950447406153752) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 122604942491660) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880275) (lf 891787497708158984) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094371930122) (lf 3539321) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 10994736874783047434250) (lf 13825065000) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134154513055892) (lf 105014501015590) (lf 134154513055892) (lf 134154513055892)) (node (lf 17249018041) (lf 747678908178284564) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013756563) (lf 123157383241824) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 13691732026) (lf 31339772796967) (lf 31339772796967)) (node (lf 843843) (lf 134148203995196) (lf 843843) (lf 843843)) (node (lf 1827007) (lf 101162317971492) (lf 1827007) (lf 1827007))) (node (node (lf 1269787) (lf 1134986279256391696) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 8855446081551400173658) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136355080093924) (lf 134155384815724) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473695) (lf 801734196187250730) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 1335331) (lf 6863008536317934354460) (lf 1335331) (lf 1335331)) (node (lf 112713499443340) (lf 122605479100436) (lf 112713499443340) (lf 112713499443340)) (node (lf 139104664576181) (lf 945830695786921992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13758603405) (lf 10939293736) (lf 13758603405) (lf 13758603405)) (node (lf 11142328850567594819598) (lf 123156980039726) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101255833) (lf 882810541734133802) (lf 15101255833) (lf 15101255833)) (node (lf 16846315739) (lf 9002839851673342902292) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339658901) (lf 1135009371618508858) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 927853686309896256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1597603) (lf 1098986074036666436) (lf 1597603) (lf 1597603)) (node (lf 17249050817) (lf 111056849027108) (lf 17249050817) (lf 17249050817))) (node (node (lf 15944730714125) (lf 9298140877041540218896) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 666607515869544456) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 6789068426640514777096) (lf 15772246187) (lf 15772246187)) (node (lf 3162411) (lf 9002893911361545863218) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 8560199078488010473528) (lf 155655)) (node (lf 87971467575444) (lf 1116991673835913240) (lf 87971467575444) (lf 87971467575444)) (node (lf 1613893) (lf 1004413776705437704) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 1098953083654012936) (lf 16040943791) (lf 16040943791))) (node (node (lf 684626317392527492) (lf 3342691) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811120682653817520134) (lf 8043708243428550230044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583948817) (lf 105015306240036) (lf 7583948817) (lf 7583948817)) (node (lf 7986667575) (lf 747674507984289804) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 112163273506840) (lf 1187857) (lf 1187857)) (node (lf 63225878437907) (lf 16644472952) (lf 63225878437907) (lf 63225878437907)) (node (lf 1126021967331803290) (lf 122607492759602) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792886373586534460) (lf 1044916484659019796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 123158993854560) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 138552290541646) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274567) (lf 122609103372362) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 801732000385220646) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1044946171204288572) (lf 872488965)) (node (lf 1564827) (lf 119856968712216) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1004393985764278284) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255348851) (lf 8560090965708674318344) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403029131) (lf 3539313) (lf 10403029131) (lf 10403029131)) (node (lf 31338833158153) (lf 12214255656) (lf 31338833158153) (lf 31338833158153)) (node (lf 16309248211) (lf 127556167467044) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710125199416) (lf 1044912086612508684) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1543675923) (lf 105564055535656) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 13691699254) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 1099000916973879352) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 1044928579017981988) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345582600) (lf 83572547584016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 67623924949035) (lf 1008919579919646798) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642343) (lf 12818677852) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 8560172046994641551398) (lf 3293461) (lf 3293461)))) (node (node (node (lf 882786900221427845) (lf 3244369) (lf 945866978596896842) (lf 882786900221427845)) (node (lf 6510092321) (lf 864776894657396764) (lf 6510092321) (lf 6510092321)) (node (lf 129206509478091) (lf 76973062479884) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 74774038937608) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (node (lf 15772016811) (lf 16107044904) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856248672326) (lf 1004411579695415334) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615731) (lf 765693304540315668) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220629) (lf 112162401181750) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1008918479200059450) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 909834889686761540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 111055640952868) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 100065222246416) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 105012488036360) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449976939) (lf 6567671468958578475016) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 93465736609834) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 417827) (lf 105563585773596) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 909832138022010900) (lf 1695823) (lf 1695823)) (node (lf 16712114405) (lf 1044909887589253128) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 734172510832263184) (lf 5301739535) (lf 5301739535)) (node (lf 11745419407) (lf 12215287862) (lf 11745419407) (lf 11745419407)) (node (lf 16711950489) (lf 1044940128319766570) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 945837291111677972) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147957909) (lf 112163072270400) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 1117004870659801152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 1004418178912763974) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 127550328897572) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537319477261) (lf 85772107743256) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806208975238779568160) (lf 74771018842120) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1639371844329750628) (lf 7453151213295266594824) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359023) (lf 9003056040948131495986) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1044936275868319800) (lf 1138821)) (node (lf 270363) (lf 918834389742698520) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 105012488011784) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8855513644349823500462) (lf 7231871349203642138632) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83572548509828) (lf 3228009) (lf 83572548509828) (lf 83572548509828)) (node (lf 127005875298439) (lf 9298275991627431346204) (lf 127005875298439) (lf 127005875298439)) (node (lf 184725470298128) (lf 12818284580) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577880247) (lf 828739301277106188) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143082815497) (lf 98966986522652) (lf 18143082815497) (lf 18143082815497)) (node (lf 11289920815357025861650) (lf 123158993993824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605853) (lf 122607895019576) (lf 68725718605853) (lf 68725718605853)) (node (lf 17181942010) (lf 801731996492808228) (lf 17181942010) (lf 17181942010))) (node (node (lf 14429905047) (lf 1008923975214694486) (lf 14429905047) (lf 14429905047)) (node (lf 136901614280857) (lf 138552827412566) (lf 136901614280857) (lf 136901614280857)) (node (lf 108203214782563847118569510) (lf 115455097012306) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326217) (lf 7453313359374526644262) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 7248511036) (lf 1409392645)) (node (lf 1564815) (lf 138548666662936) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 860288693293219852) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986896947) (lf 7305739390291907379208) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 10920724715757726105608) (lf 12482723880) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 2007251) (lf 134153237332004) (lf 2007251) (lf 2007251)) (node (lf 136905775456441) (lf 882786895388770324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570256915) (lf 117653516083240) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025301) (lf 131953610063926) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321697) (lf 122609640030268) (lf 6510321697) (lf 6510321697)) (node (lf 2056431) (lf 882803388063301668) (lf 2056431) (lf 2056431))) (node (node (lf 10805780629) (lf 7084252365015470014480) (lf 10805780629) (lf 10805780629)) (node (lf 102816351084699) (lf 1135026966556016730) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860044900) (lf 134155384815708) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473689) (lf 9002920926362240368678) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 115455969427538) (lf 4764803079)) (node (lf 15100813469) (lf 95667980976156) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 105013292859412) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936103172250681444) (lf 882780301003620360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 131955086458920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134471) (lf 105014501277734) (lf 14430134471) (lf 14430134471)) (node (lf 8255332411) (lf 828743699323617300) (lf 8255332411) (lf 8255332411))) (node (node (lf 1243006692703223812) (lf 1135007172595253302) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407855638) (lf 13691781184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 107764958068804) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 7248248868) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698127515) (lf 13691387920) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656265465884) (lf 122606687084582) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7449960523) (lf 7748263089678137262088) (lf 7449960523) (lf 7449960523)) (node (lf 3326245) (lf 93465736871978) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 1315073083908046852) (lf 13691486236) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5302181903) (lf 1044940126843371540) (lf 5302181903) (lf 5302181903)) (node (lf 139104664461493) (lf 6789068428839538032652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301723143) (lf 837759150552727568) (lf 5301723143) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 12483723322) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626206978131) (lf 1098983323848310826) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732084829) (lf 1098959680723976212) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12147925125) (lf 1116998271643877440) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023607) (lf 13826097230) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 108858899685446) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 1099005860212703268) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 9297861658262689251352) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 1004393985495842824) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1957999) (lf 9002677715489687502856) (lf 1957999) (lf 1957999)) (node (lf 3522863) (lf 945857082320977976) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 107758314094652) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 105563317338136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026932878448541828) (lf 105012488142856) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211049) (lf 9002758780282980319240) (lf 7584211049) (lf 7584211049))) (node (node (lf 2885787659) (lf 3195245) (lf 2885787659) (lf 2885787659)) (node (lf 1035927981061849222) (lf 105565196386344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026216531) (lf 108864469516324) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 891789696731414540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 10940022812) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816485367955) (lf 1008926175378800730) (lf 102816485367955) (lf 102816485367955)) (node (lf 1567320846489067548) (lf 1004413779926663224) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056887) (lf 91265639432228) (lf 1056887) (lf 1056887))) (node (node (lf 31337759301653) (lf 1080987066810892384) (lf 31337759301653) (lf 31337759301653)) (node (lf 9150449853405433594008) (lf 138553095848026) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15638257831) (lf 115461539594322) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 9002839861568947552294) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 8560235113882099269700) (lf 4630683653)) (node (lf 2214830097) (lf 1135019266484961304) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1004411577950584844) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 32438747488267) (lf 1080969471201902632) (lf 32438747488267) (lf 32438747488267)) (node (lf 2007237) (lf 860285396503117862) (lf 2007237) (lf 2007237)) (node (lf 136905641238713) (lf 1098959680723779604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013707411) (lf 138549404860456) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 1117004869988712502) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 876645) (lf 14966030396) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 909828284765110308) (lf 2023647) (lf 2023647))) (node (node (lf 10805780617) (lf 9297861653864642740240) (lf 10805780617) (lf 10805780617)) (node (lf 855786745484361882) (lf 8265105228598277226574) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136905372803301) (lf 1099005860212703327) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 1098969576328888358) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 1099005860212703324) (lf 4765048839)) (node (lf 12953329809) (lf 112162266906652) (lf 12953329809) (lf 12953329809)) (node (lf 8634058123378647646346) (lf 1004396185324437524) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1675407239156768868) (lf 891787500258377736) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 13758505101) (lf 3506559) (lf 13758505101) (lf 13758505101)) (node (lf 25841409253391) (lf 105564793733166) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843415) (lf 1098983323579875366) (lf 1843415) (lf 1843415)) (node (lf 16980599027) (lf 7748461254658811691028) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876947) (lf 927843788759089210) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 123158187999296) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892515) (lf 1044957722250641476) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 107759387836452) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111115) (lf 131951059927056) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 122609103093823) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 666607514057605128) (lf 16040943819) (lf 16040943819)) (node (lf 3375401) (lf 97862709379122) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1315106069256880132) (lf 123155772080156) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 122605479493652) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 9002677717688710758412) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 927831143100301328) (lf 11745239183) (lf 11745239183)) (node (lf 1581201) (lf 1116998272784728128) (lf 1581201) (lf 1581201)) (node (lf 104576584825608357357961242) (lf 882810542271004722) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492573) (lf 9002902902068126203924) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838675991) (lf 1671363) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 16107798640) (lf 35737953443865) (lf 35737953443865)) (node (lf 6778560549) (lf 945866985240674378) (lf 6778560549) (lf 6778560549)) (node (lf 3252619) (lf 7231889380094826070054) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 10200875032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 860288693024784392) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 828737101985251336) (lf 7449927727) (lf 7449927727)) (node (lf 3277107) (lf 1098979471933276216) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 882806689282687032) (lf 286725)) (node (lf 88521223348365) (lf 864790094702706712) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 1004410478170505224) (lf 1630403) (lf 1630403)) (node (lf 16175194319) (lf 74772964999176) (lf 16175194319) (lf 16175194319))) (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628003266567) (lf 1008918477186793500) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092016033906830) (lf 122606686879780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896951) (lf 1044912086343516172) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 98966986489880) (lf 13892706439) (lf 13892706439)) (node (lf 32439284424723) (lf 14631207002) (lf 32439284424723) (lf 32439284424723)) (node (lf 1126021967331868874) (lf 1044940128856637490) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792889672658288700) (lf 9002956945263654748180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 16107044931) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 123159127523406) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892455) (lf 1044957722653294666) (lf 1892455) (lf 1892455)) (node (lf 3408135) (lf 7453286337776762372134) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1044943972181000252) (lf 1335443)) (node (lf 1826977) (lf 13691453464) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 1004384090159480844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17248952553) (lf 8560054936911655288840) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033517067) (lf 3211631) (lf 5033517067) (lf 5033517067)) (node (lf 31338833174537) (lf 138550545711144) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512453668770955282) (lf 122609640030244) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259515448) (lf 945832894810177548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805715081) (lf 1080953531236483100) (lf 10805715081) (lf 10805715081)) (node (lf 8929061901273753084066) (lf 105565330604086) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778319) (lf 122607895412792) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 93462515236900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598996) (lf 1135043456478969976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 138554572243056) (lf 33539064487979) (lf 33539064487979)) (node (lf 15503777959) (lf 1099000918718709842) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 1044926379994873894) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 108858899660870) (lf 10000375941)) (node (lf 6509830169) (lf 9298167903037351002136) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 1044940126306500620) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 909801896486076424) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094170578948) (lf 3187075) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 10994736881380117200906) (lf 14362001448) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 122606687060006) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 8560036929110215540756) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161240211) (lf 131953476264048) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 123157785346106) (lf 31339772796951) (lf 31339772796951)) (node (lf 843811) (lf 134155384815676) (lf 843811) (lf 843811)) (node (lf 9445859000902036996286) (lf 1098979471933243428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 95667175669776) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 9298239996915272777818) (lf 35738222026781) (lf 35738222026781)) (node (lf 136355549880550) (lf 5460866824533992112136) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490079) (lf 9002812842170206535722) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 13355786375) (lf 13355786375)) (node (lf 303139) (lf 102265050841116) (lf 303139) (lf 303139)) (node (lf 112713499443340) (lf 882810540257738772) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662517) (lf 1044909887320719368) (lf 16443662517) (lf 16443662517))) (node (node (lf 7526974222789667537028) (lf 13691543619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 131953073193006) (lf 11745452199) (lf 11745452199)) (node (lf 2040033) (lf 1004410480452206634) (lf 2040033) (lf 2040033)) (node (lf 16846315707) (lf 882786895388966932) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537345173) (lf 12885426211) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 963882483328925760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 1098986069003329604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 1098989367538040868) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237069845) (lf 9298167898639304491024) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564847) (lf 860268901815189512) (lf 1564847) (lf 1564847)) (node (lf 1126030764498567338) (lf 666607515668217864) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3244331) (lf 9002902918560800620594) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 1044936275599786040) (lf 155659)) (node (lf 87971467575436) (lf 1135006072345427992) (lf 87971467575436) (lf 87971467575436)) (node (lf 178127595151426) (lf 945860934235734024) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040911055) (lf 6272640657369000624136) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174032212100) (lf 3539303) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811120685952352403462) (lf 8043744272225569259548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7584096273) (lf 122607492284452) (lf 7584096273) (lf 7584096273)) (node (lf 16712130791) (lf 8560036924712169029644) (lf 16712130791) (lf 16712130791))) (node (node (lf 9346855575561) (lf 1008895936929988632) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289668611578869858322) (lf 16912908412) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956382669815962) (lf 1098983324385181746) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946164) (lf 9003056024455457079316) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429642899) (lf 138552156643452) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 119861129461846) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047274535) (lf 1098989367538212938) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 9002812839971183280166) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1044950569250865212) (lf 1409359877)) (node (lf 1826971) (lf 123155503644696) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 860280996711710732) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679251) (lf 9002812823478508863496) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999397) (lf 112162400288808) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698569875) (lf 127558314950692) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554793) (lf 1098955282677858316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1812111379) (lf 1335336) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 113261912113206) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827023) (lf 107764957872188) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 1098971775351734308) (lf 2105567) (lf 2105567))) (node (node (lf 10268893333) (lf 8264825971336519286800) (lf 10268893333) (lf 10268893333)) (node (lf 67623924883483) (lf 1008923977966157910) (lf 67623924883483) (lf 67623924883483)) (node (lf 66527500754985) (lf 7248535644) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326229) (lf 882796793678037030) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3260753) (lf 1044946171204436042) (lf 1105927)) (node (lf 10805813401) (lf 10469310492) (lf 10805813401) (lf 10805813401)) (node (lf 113813212455051) (lf 1098983321835044876) (lf 113813212455051) (lf 113813212455051)) (node (lf 2007157) (lf 1098953083654209544) (lf 2007157) (lf 2007157))) (node (node (lf 10537246859) (lf 3441021) (lf 10537246859) (lf 10537246859)) (node (lf 12550758539) (lf 16643981352) (lf 12550758539) (lf 12550758539)) (node (lf 12617996332616565440534) (lf 1004413778718703654) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615723) (lf 9002776801278559600660) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182728842672787832836) (lf 981884785264377910) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 1135019268766662714) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 1004413780731969604) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 115454224334884) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361555) (lf 102264245534736) (lf 10537361555) (lf 10537361555)) (node (lf 1423172670715281436) (lf 105012756471820) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 8255283307) (lf 6789032397843495747592) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 1098971775351881770) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 13355901063) (lf 13355901063)) (node (lf 1368227) (lf 8265006121918684200988) (lf 1368227) (lf 1368227)) (node (lf 5302214727) (lf 1004413777510744084) (lf 5302214727) (lf 5302214727)) (node (lf 136905641205941) (lf 9003056017858387312648) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154239499) (lf 89619861667856) (lf 3154239499) (lf 3154239499)) (node (lf 16040452263) (lf 1116992775226589238) (lf 16040452263) (lf 16040452263)) (node (lf 136354475983000) (lf 1044957720505810986) (lf 136354475983000) (lf 136354475983000)) (node (lf 9298289549712696230074) (lf 81370034962452) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626117) (lf 981890282822516800) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1135019269169315904) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 122608834805830) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 7248511012) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129505521677) (lf 8043483061248158040088) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705601592) (lf 105012487553032) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639378441600868458) (lf 666607517815701512) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440943) (lf 1098976173398786098) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 9003056044246666379320) (lf 1204357)) (node (lf 270359) (lf 9150404799263056248856) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 122604674056200) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 747672311108517896) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 819750800901554310) (lf 11677319208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513271053890732048) (lf 14965768228) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16577781975) (lf 7231952416195958210572) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957193) (lf 819744752848519196) (lf 1140957193) (lf 1140957193)) (node (lf 102816619602099) (lf 138552156782716) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057693) (lf 882810542673657912) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980590836) (lf 828753594659684388) (lf 16980590836) (lf 16980590836))) (node (node (lf 7896026202252887867526) (lf 1135024764781297750) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184537) (lf 123159932829786) (lf 136902151184537) (lf 136902151184537)) (node (lf 16040927463) (lf 122609640112210) (lf 16040927463) (lf 16040927463)) (node (lf 3457291) (lf 828753597075750950) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 127550597431356) (lf 2483134469)) (node (lf 1826959) (lf 927853683625541656) (lf 1826959) (lf 1826959)) (node (lf 1035941177349128326) (lf 1004403881369075724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255332435) (lf 7453313342881852227592) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476885643) (lf 3309941) (lf 11476885643) (lf 11476885643)) (node (lf 10920940896786378440740) (lf 1135009369000722472) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1728661) (lf 134148203995172) (lf 1728661) (lf 1728661)) (node (lf 16712130745) (lf 81370034765844) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570453523) (lf 119857706909736) (lf 5570453523) (lf 5570453523)) (node (lf 101167217918100) (lf 136351656640566) (lf 101167217918100) (lf 101167217918100)) (node (lf 12987084341976450695200) (lf 6174531644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 1098976173398310948) (lf 2056415) (lf 2056415))) (node (node (lf 101715094446217) (lf 85771570872336) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001260109995) (lf 1117015866581385312) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282160193960349040680) (lf 127556167499880) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490073) (lf 945847188461338662) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3195219) (lf 1044950569519480914) (lf 2617368583)) (node (lf 10805780625) (lf 837768497206870044) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478226456770) (lf 122605478903828) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1675407239156768882) (lf 9002893888271801679880) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9731940485) (lf 3408255) (lf 9731940485) (lf 9731940485)) (node (lf 1400973) (lf 136353133035560) (lf 1400973) (lf 1400973)) (node (lf 16577650887) (lf 122606687322150) (lf 16577650887) (lf 16577650887)) (node (lf 8255266907) (lf 7231952420594004721684) (lf 8255266907) (lf 8255266907))) (node (node (lf 1243008891726479364) (lf 864793393975787578) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 113262583201856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 107758515617860) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 134148203708452) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 122608700391487) (lf 1564735) (lf 1564735)) (node (lf 8255266891) (lf 630578720796672008) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 828760191998033970) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 13745036271623) (lf 13745036271623)) (node (lf 1315106069458231330) (lf 113260167282716) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 61028197556295) (lf 1044957719029415956) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549813) (lf 666609714691473420) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301985295) (lf 864780748316999696) (lf 5301985295) (lf 5301985295)) (node (lf 1581231) (lf 1135009372759359546) (lf 1581231) (lf 1581231)) (node (lf 51133398278171) (lf 860288695843356722) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926889558125) (lf 8560172037099036901396) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6641530511650192507012) (lf 1135012670153392192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772715033) (lf 14362968150) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693605) (lf 122608834936902) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 134148204101668) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 98966247374872) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526433) (lf 860280996443275272) (lf 12953526433) (lf 12953526433)) (node (lf 7584211023) (lf 747672307484622856) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 101161244262456) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1044942872669356092) (lf 1335431)) (node (lf 1319067) (lf 918839887300919320) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1098983321566609416) (lf 1630279) (lf 1630279)) (node (lf 7584194665) (lf 6789167505832317108232) (lf 7584194665) (lf 7584194665))) (node (node (lf 5033271307) (lf 3244397) (lf 5033271307) (lf 5033271307)) (node (lf 8486322024707295297670) (lf 1474600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618214931) (lf 122608834625572) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 76971988451340) (lf 2039929) (lf 2039929))) (node (node (lf 9731956877) (lf 112161126055964) (lf 9731956877) (lf 9731956877)) (node (lf 133603213615283) (lf 1135026964945403994) (lf 133603213615283) (lf 133603213615283)) (node (lf 1826911) (lf 1004418177973239864) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1044926379994693668) (lf 1056879) (lf 1056879))) (node (node (lf 18143619751945) (lf 1117015863829921888) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116994424628740248) (lf 131956428636256) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16040911047) (lf 115455969452114) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 882796790993616934) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 1044942872938086468) (lf 4630814725)) (node (lf 4362346525) (lf 8265123213309972791320) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 909832137485139980) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 828737105475076104) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 58827831894059) (lf 1116998268757737512) (lf 58827831894059) (lf 58827831894059)) (node (lf 1613973) (lf 801731999512805414) (lf 1613973) (lf 1613973)) (node (lf 16712114361) (lf 6789149498030877360148) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161191059) (lf 11678277678) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751380) (lf 105565599039546) (lf 134152566751380) (lf 134152566751380)) (node (lf 942181) (lf 127556167467068) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 945857082320945188) (lf 2023615) (lf 2023615))) (node (node (lf 12416458905) (lf 98965710503952) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998078634) (lf 8265123242996786741326) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117024664621465828) (lf 1099005867393450088) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522845) (lf 1044926380263669798) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79187223900077411688054791) (lf 3342675) (lf 134148204101724) (lf 79187223900077411688054791)) (node (lf 15100813457) (lf 981883685282988060) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 1004400583371014164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712114419) (lf 909801897694150664) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246853) (lf 3539327) (lf 10537246853) (lf 10537246853)) (node (lf 61026049810471) (lf 9298023799943902789678) (lf 61026049810471) (lf 61026049810471)) (node (lf 2040023) (lf 1098969576328912934) (lf 2040023) (lf 2040023)) (node (lf 16980599019) (lf 828743701471100948) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626131) (lf 981886984287633466) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 107764958199876) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 1098986069003108388) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 136349106503696) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 122609640030271) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 6124985639985762959368) (lf 16040943787) (lf 16040943787)) (node (lf 3424553) (lf 97863783120946) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 1098983322371915796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 747674506507878412) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 1008895936393117712) (lf 13892722831) (lf 13892722831)) (node (lf 1974465) (lf 1135012671294242880) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357895706) (lf 1004410480989077554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 909808494763917332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 13825761358) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023593) (lf 16644669560) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443580645) (lf 1004418179181199434) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 765703202292449318) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 112160386908184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 1004403881100640264) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 74770817515528) (lf 7449731119) (lf 7449731119)) (node (lf 3309875) (lf 7453367412465659838520) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p31540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c416a443b880e10ea21bc407086d10ce2038432886b101c21a445b8812116a22ec40908b9143e295850e8a1714ac28545098a561422286c52b0a1941c620490708a7314a429c515d880e457a2b2c38f22b900862b28020a15f0f9485745f384de17ca8bcc57f0cf51ece46087b28537169c14d5177807a105a8bac15722e7449c20b51718ab219ea3efc8c10fbd45be402886590fe2192401c8c1100545b616483bca2d7074c10451698cb2105c8b3c82d116d45960988414a2c71eb445b51618b4a1674364515f80e2169c21d4105820a0404014515d87ca1a440c58368a2b714843ae8536a27f456c89f89fd06e62ab289fc37d227d456e50e8b2706ee2ae23dfc8230f7d2afe1268abea2b3095c0e151578dc60efa555c59d0b89284630286030acd27ee1f2818b06c922fe46088be93f3284455589fb06ea27e2555c38106f62aaa508c38306f20dfc508515581b208428a8d1511b8f45540fa81f71b8d45566f781f11bad454e2ce85c0a2a3379c6e881f31c91453e0328043011545363fb882494471cac399870e882b0ff401e8155224e1052500ca231401452e0e880cf04112cae519807913bd2afe290875d0a6e43ac1f9455b881217942b340218ab6008414e43c187c60f02558c21f0452070a511ca2306fa0dcc5584a23957e0ddc5954a17844e08cc0e14a01942e28041b88a22a2930074045514780ca0a728a2c5a50b421d1a189c26d0625450e12781c2a2831b8c1e050e78ec2439a1fdc76507f544fe5098371143944f644b879390ea1e4a89dc0430372024289cc36b03160644048513784de167414c513587c209641fd513381d60b921e1c3e3078544c61f186e3078518462b785b88c1b1844306856695fb09ac04e82c695df15bc20a47998fca1e62506ca0d15fa2bac1c08aee95fb0dcc1bd8afc941b28345028375140d211620085db108a44ba209c039082544be13580a7058d20b643a882ca25b04cc01d90a9214205523d6c8750f5944ae31386250e8d44a61fe81f3215a4384893c82f0f5f20543d751258aae1564377507d8b4e41f23b8c3e10ee209841fd51238ee214e2890c7650e29447e2fc83df01d60b8a88ec75107e11c6607280d9019e1c640348028a2370ff4209c575082544662b980312175445e04e889ea18b15cc86251158aee174c135809d217e0b143f287caa2271b743af8746a223101c297852d08751b0e35a86c30e8d443e05382c48fef231c3fb510d81fe04a2885d10b055a0a9c78d510b9f260a8c79d5043a21615ec2bb9042a2173d742b98f5ea2130524258435587ba0d5203ec033082601f43c6c78d104d1b6e1ec86daa20f00cc209429b84de01c4177829a88b302c422c510583aa074422c5103902e1fb646a87eca203089411a8128a1ff21e43ddc8cd0f751b7636f86dd0acd43f62ee8614a1f709bc14d50f98162116a83ec26f20f943de1f083faa1eb15fc35e85c0a1e71b8438a50f18bf20a0417244838a5e042424150ef81621172876c6e5095a142a875c81f10fb21fc43e50e987ba0dc436dc24d07e9073636d81cd0761439e3018746a1cb14ac1f186ed0e8d438e025841c842719a438942118422087c10950c38a9a430c2f850e18262055a86fc37d06ee2ca213dc57104f543762c9805d0855436e15190d984f2435e03f90d58f9a1e36464878ca1a7066404050d18dc61d1a867c7610e1d433685987cea1970ac413c50c98dfe17c244fc02d022e030a3bec8290c3e1df444f85eca18f1ddc412440f87fa103a862c7010be1430e44d88c71105430637f865a84ef099c13b50bf84ce00dc13e50bd8ba217b285dc26704f9105e1fe8416a173174c2f650b7882617c485ac829216722ec44f50b18e02196a3bfc77f116a196a857c69b032a0da241ec83d118e2092856c579007a105a855c13302ad42a62bd827ca14f090410e85370f82235443b50a5880618bc09984a6a147055c850c7d10f5722a43d5509f8092107284ec1f30191426e0be868103561aac3db887f118522f61ee817b0d060d5c400c6ab1002235445e40958dc2142a049c0950026024a84cc6b30d821d1a84ac409212917ce2ce835f00da0a722f7c5f30a7a17ba84bc5d10be142562f280bb08b5424e37583bea0cf15042db413b827604e411c44838c26120a38cc205040e033c11c813920cd1c5e38b87290e31419e13780e7005208141039066a0eb09cc1999074a10b00240019084a123062c1c381c2a11f14bc24147db8fb620e643a88389063231c41e47778eee20c2003c0070002163c1454f298ba6174479447e5918e1f92846c7050be1422e419883ea113001c00185d30589216e3bf885aa10f002400088938b1a10a23bcc77911251ff63bf87fc90671de441950858ba21112841c84111762162422c4450f061faa3ecc8c90fb11e0e3c188448faf231c3eb47fb8ff61f9e45d87e68f4722ac3d1418f831e064c014508183220634014507f8312061c014507d80e20a7283dc52b0896120a1f9c3d907e541e605982e905a941de197813d065141d609e8643065141ce1108229041d41c60e881d508b941be2b686a50ca541b6111822b041d09e61338278a0d73fe430f8ffaa0d32dec24789d4a0cf01b411c441187fa1042832d06520ce00b40188e72a0cf41946ee80371b8d4196017803500763722831c24d07e1) (ReplayFast.packedGroup 6 0x5ac014522580a60a32911c1cf02c2082a910c21b0761487e0728208a21f04f419247078a6e443c383521d83a6083290dc45103ba143290cc01d02ed485e2259210a42b061434690e6a427076411c52118e521cb4907c50d241b08ac847520b8f661e221edc3db100e1e1c1d88179060a0da2904c22b0a19481e3bc8826a40b1ce438a520380ce44ea900c751236346c41fa42d18dd60b441e151ff8086441c01451fd9c923e941518f50a3f7145c55f51f98f66206c1fa518f8dc2463a8fbce4d1f520a8c7aa51f584c2232a8f9c7630a7147c612a91c4a3df0fcc0ff87bd103d47b630b8302a36f46dc20b51eb8ec645b28f4c2c92261471e0e391c683a3073c0e88028a38f0f2c8e351e782f606aa8f2c1d5041d478e0e781610419478639587330e29477e3d088a4a3bb1b7c8edc2d505b147663b186e30e29475e27480928d271a4c3a346478c8e1d1a8eac5ff05c5474e2dc91d18ef21f328e7c067011947362f182d4a3971f2c85d519d879a46720fec3cb03f947260e391c78da60eca8e2c76d0a71470e1f98709114f229c40c51c1910e218c26951bf83aa463a8dec0e102e2082a8ddc76322f946e613c91b78faa20ba8dac231038546ce1f891b18f6e06aa854d08106d521e606b80cb00511eee346818509a507f636981c707b6145c3a782410a4221dc43c88070f76229c1d983b103fa07fc3848707215202742e98631026217b444d87e50fee1f1c16283130d1617f444251af83160da28d6c04701cd46ae331870ea353062c1b551a780ca43ea8d2c6090c51468e2ce90faa3430704049519f82fa06aa8cec75107e5466e2cd847ea333075428651978b4e10e28cac22b0251464e0e4851523231b4427f518f889614328c6d15f219a17c28c5c24f02ce082a8c4c44b03be1bb42865187847e1d6c1f951858eba0fca8c1c57f0b89460606e846aa2ff1b8428648ad904222b28bec25f0a7145b612a85388f6f1edc40f5139a20e023a899c2fd012544b62ff82e4a25316748a3512382ae003c063511d8a6e1c24887c8a710f1441e0308063047143a63c087c2a1cf087444450e18af245a286dc6070c5143063a790b78a2e14da854c7070ae61c2238cc0470e31429e29090a6a13b0ff485b506387ca44e203ec3fd00f92bbe01890da940300d484e48df8ae6430246ec57b2161236e2b990c8917b0dec45e48d987c645b246bc03315dd235636f90e6908b029c42248d387be44ca466c9f91401232e294912291930f6488e48c784ce44b2460c3fd220d22ee01e9128916b176c887489387fe224a455c03b215122a62bd90ba84f7099c13d487f8eba43a243ac03d21c1084e3af8212861f09b4187427584ce09d21fac3d907e90b8e1ef82e2858709ac16142c784d60b1a162c26b058911262008448884b0ffc212442b87fe10aa1abc3dd06ad0a36134828c851709a4145428f84d20a3a172c3df05c91116200844486a70f741a942c184d60b0218ac26d06290c46136831090db0f6483143f187b20fc21f7c3d907dd0fb61ec83ec904700f420844a588061292213c3ff084d10a61ff84288943100c25044a38806128a27fc52309fd1e5e41187969043208c410480f9046203a3fac8230fe91f8e41187e28f73208c3dc421d90fe08723dec87f0f79211e43f8846902b21fc43647a590fe1e923dbc87f0f6d004640a80108fab20543ea47a1902a1e823cac8150f291e0643a878090a321d4428479f90ea1e7a42ec87510b902a645580a88f0b22ac3c247f191561fc23f0c8ab0fc1218e4608862914f23344654869919a21a2404c8cd1011221646a88848f0f23543c3486191aa2182403c8d5100d223e45488b490e722a443948139152204a438c8bb10e1213645d884c908322ec420479b91761e6a300c8c90c01212e464884a8f8f231c3e34775918e1dd242ac8c710a91c9e46d8726911b237c393488b91ae1c9a444c8dd0e4d221e46c8726910b234c3934601914e18022cac88f0b291536444854c9107221c2a647c9910a15323e3c8830a991f16446854c8f87222c2a6421d8f8e08723e0c7c504391e5e3e4821c8f131f0c10e47878f820872054c7970151017e3c3805e8f0b1e2402f40118f0a00423c0c78100211dee3bd80108eeb1dd4008427d84ce15cc13e43b187b60ec21d9c3db076513f629184fc899b149426644d18a4a1342267c525099d134e29284d288f3149c23c44438802110a223c401088d11062008440894f100c25345378a4214da8adc24d22b5455e1f19156812b14ac04a43fb87c20fea8a3c26f228d156e138855aa2830f8c8a0517b872244d236dc75d0db544be2ed912ea20b1024882445988121162884c64d221143be20490eea15b0ff4856515f8aee42fa0e6c3db039943e620490f8a1bb0ffc86e50e3880a438a84fc405213d43b629590eca1270f8c84942f587ce0bd2243c52f090d1076202841c8a0f14ac283445f8812117a22bc40908ad41de1399076890314bc240447f8a5e11fa242c52f09090d9e1f2836686d70f941b5436d87ca0db21e2c3e307890efe1f183be877b0f8c1de429d84de0a7214cc26f05310a7e137829ea0f309c483c432584e60c92194c273065112c620584b0852f09bc14b4439880e10e226dc52d09b50d961f2836486d30f941b4432d84e60cb2193c273064d0cae139832a85ab)) (q (ReplayFast.packedGroup 6 0x154c2ac9075261233dc34f930b0d3e0f941f0930d1a2606e4466530d8c561a7c46e85530ab217146db530b8b8a36ea6a4c3e307ce352267bc03f053e33dc150925ca6130f941f1910f065e00fc984925c99ef0f941f1910f065e46dc31583050cb233da984c29f05420a8c5fe53078d4a1962982d305007e0a7c152925ca60b0a7c15282771abe0a7c152858f0f9a1de497f53038ba6236a969c4f3088d433613b8c59a19a17b214fc29f18b21d0c39892d30c520f9c1f0908aa603163497fc61f0b6d4bf61f383e106054bee03f913d0b6d4be62378444a11703741815087a2be02743e98d858f3e227a676c5d30ba233b496e8d84a10b0e9c94c4c3f88de42148459086985f30bc96e8c3ea5ef16342db526ba116111262ccc5925a649ac3a1873107ce0f84880862906054bd61f383e122020c0a965c03b25962f9a979c13302a94bc637f8c84a5df1bfc84e52ed8e0a321267bc3e51a5241d467b52eb874e339214fcc59256e0a7a974c03f00662fba973c55f05a94b9635d85be9b4704cc1f183e5254a0cb43218da2a5c713bc317869f0cb14b8604e809f19ca4b746a6478d8066105c3c6807e907320e43e148378efe20da961c79317f10a7e961829f1ab7356c2b8856f1931356e6ad857d19594b7e4018788a52704cc0fa8156853f3164961829ea36f0f8c1f28d0b827a0cb25fcc05501012c8e01d81a3055a494a506c69f141a0e7468b46358ef24a02185c3e307ca0f9c5fc8296853f0f8c1f283e7053e0c2c31a8b2317f30074196855905312c8e1f283e7052d18d61f283e719fa32346858297007e01945fc82b125c209e22fbc3e307ca35949498cfc8617356c5918cac853f17dc6ad8cad1b6e49ac60c829f188e230441787d522bd0a7e14f8d7100aa00fc1f283e70c6a361414c83e307ce155c2c3830b19da352605782d48c6b0a7c6b88055007e0a7c6b883e507ce0a6431a9273107518d62ab858721f211b421445f78bee18d4591926b18092c8e01f91b68c6b17dc9358bee8bef0a7c1f183e507ce17dc15882970532326464e8cb1009e006c2ab858700660b54644830b1942116c2368893061b1ddc41288c08617174c1fe826d07c60f940538417104a1f1c3ba830d06162c8a2fbc29f0bee352492f8c9c8bef0f5c96f8c9917a632c42fb8635194117de019858d00aa0ffc13685d1082e209441788270eee1f1c3ca85f68c6b00cc5e9858d00aa0ffc13683d725ba32242e992e3112e1f0c2db85b90c7618e431a87530c3222244328417104a20bc3bb87950856491404052e380664aaa970c0330fa620b488d52df8b1a015401882790f961f4c3e687770f261de4449807f091a16da96ec3e307ce4b6e2f280bb05a917de3bc8893085618ec31c8635010216dc2dc85f7248a1d4c96cc86511114b0e62c92c307ce0f942a78298a5af1f1c3e58276a5ab47442db52d3a56e3162968c01308394b0e9618c58a59f1eb40ab52cd8bb61112965c031005e3152961c3e507ce4b0c20e52c990b620da8e9c57123a609ea963c57b04f14b1629380f704394a2e098928aa587004c14b52c18af636ea95fc85d0fa54af63c087d2a5771ce411692b98966142a14fc3e507ce169c038829ea56f0f941f39136999300ec0d1928a997b1bc432d4c858aee42ec866909698b332f462c8c85097e332295ac01b01cd321664292b3807e15f48db52b18f961f4c3e788310f3e42cc22280c3091a17b2956c79f018d46de8db90ba99bb16342124cd580ce10e2662c0a70bb6111a65eccd5190a099c9568cdd1156321465e803b0fa61eb466252ad990a00ec25e8cc90afa4ab4957c7d321754ab6642857d00764aae4168416998b33140ab52a983e2055a953c7d10cab223c32a4cd183760e82662c1f5198932f6099813119a232f4952c3e307ca4a8e0a4864d06594a86022841ca53f160484f529da16617aa94dd29704e94a660018005058e1fec18a52978fa61e7c061529582aa458c32c52938c860c9a948c3c715ed4a3e04e80c6a51b174c57e516f8f361f3a52cd16f2491295e52c8a570792298a945c155214209ea944c03b250f05548508278a50b1cc439f9283897a1b22940c58d0c2148fe01f923ea4df166c21c4aeda4de2bb293fc88f0cb149f644787d0a4f718c432c52798af618c493bc65924eb22e4939c7d5217549c68b784d2a4df49bc1b88377140d49be4fb8373153949b62758398a4d70f941f3926980ca0a5a933c2230456487a932caf907922bd2930d26124c7498c5c3848d13b5498e247848913ad49864ee8b8909162e7a92fc03f24bb46e420746478c96191a92dc03b04e949662c1909ea4af1db48be525584a2083a929c08121aa09e2928c053006602043c68410a49f077c376850a8e0f1d3c383524d8112021c014524b838e1b4c1d852498d1a06141ab52478a2e07fa922c17d0d021342921c7d50f894906182864f067d48fe2be8416a47b4204014831906d12e2e5d28489171548ee2448a7ea4730dec0bd868306ad48de8198ea103e63bc291ac19509b548ce28889f4a463091c0d541478d021a9a0a1c147028608e2911c3e303a608e28ded1bd244600a2917c61302121212916c48f174148ae1d9922990122062913d10305c5461612691848b932e844ef848b1715171e2e3854f0b9105ae0c2868d043a20141aa415d82ba) (ReplayFast.packedGroup 6 0x1a262bd80130056011431785e521761f4444786590cb61d2c3e790b304ce172c20187cb0f8e21542ab84a7094a148c26386d108721fec46d8e250d12099c04e91150eea0f7c2fe818301e60a1c21187850e4d1fee7148e5d013a108c3ba47c1802600ac02580450bca172c3178bf11bba2fb47058df91bf604cc2b9826b013a1fec1d587e7058a1f0485987eb91b6381a3e0c1330c5e100c42c87a911061dec25290ab030603cc143842303d21f023f3c5570b96100c3f587e710ba1e0444184a5098e108c70147fb862a1fec9464e038872380a98fc045009600ac6fa8e0d026639c42bb93091c9d4c7604f813303e613cc0ab87a710622154223931b8a92129a958c09f0ba24ac298cc59b086d1f063c287c0a62f428c8af53158c5e04cc0f984f32156129c42a87a6a36f236c0f991b711454c4e39a8506a62310e46f547ff90ba1ffa987c73b0c514c36252800d08554c2e0f890aaa61307c485190baa60b179422e52e98ad64c04967d1d104f14b2608b80c8a557027c061409b880604d404d8774a53306fc0d98238a4b7174430f85eca44b027c2e88444a3df163402a8428a0eb41d40f888b7236f1eb485550b1894e4b244494dd386b20a726d1c58f244935562c685b89a930d641944cf78f5e055233ac6750e21338e34d9234993b00dc0188dd298ab0b3c0ed83bc964304dc18a8b2121751ff63fe853f04ee1f2c3f287f718a91ff618892990ffa32363e882748fd300ec1d38131058e1fa43f287fd0f960c5429f90ba98ab0c441878549001e0b1a5e9c0a325662f4a620c88f062a21d41e5865a986b15f45f3c03f21752f4e051807b187233f414f8c6717a60d1468b803b17ce309685d85771abd2f9e67e8c67026200ec3e987ad02aa06641f283e107320e84338833e97a704c401d8d5f05ae15dc6978ce521760e9c3e587f7061d2c962bd863104f20c4c590c7f70f952bde8ce8787102d2ba611f91ee95b704dc31d84a694cb003c18a41cb90422312054cadb03962ba2051c3e3192a01ec6468c99185202a405182d719120e9c1f28ae9053e0f9c56d81cb85022a6a051cc95192232340518c55066a32d42bc8631039632246a48cb10b9630d20e5cc91066a32d42bc8c9503960e9c31883150fee22bc32d87031951028e0518c8c91871d5c35388c510420fd223ac75707e9028e64a8131196215d4051405784d2028402b8010851f0f8c1f283e116422c941e68a648153230c054419d89e6129a054cc8d015231540ce81cb826e12dc652419d98aa30a40e5819d053e0d143188af683974ba467b81a18372024a0cec4c1196902a66468c29026200f467b80a922e60552054c03d02620a7c1a28c29034206740d18bef008231045e9804f00ce327414f859307fa09a41eb8417104a1ddc3eb87f70eea10a4147830f039611bc23a82bd01521f0257bc31325561ffa03dc07b17ce326457b8c25196a0ccc62a8da319c533de14f810d02462fbc02982a70f19338e62a80a3192931060cc81a3011a2fba051c03d082e20bc3d780a2984b01ec658807b254a32945f38c29193231048db8c55184a41d464a4c419962157c6a48c890ba64a94652862f192a30d6380865b116642cc8624af7a54a0f8c1f28325221e0c9c0958643196a329464c8c55192a30d457b8cb0986b1ce4398871095ef00f41f183e10e0241d457b8aff116e0f1c9674c2599c622da607c1a308292f9e03d8c99118715d465840a382ae07d4654407b860a0a7c03d857d0af617dc6b283310666345c6978c67054200ec6d1925b0fa61eb46aa815680f74a9414f83e307ca4c1467b88c3007e01ec0518c41184a04cc5f38c4f0c86303c1968c35002e007415082790fa61eb40aa8199034602345f14be799ee4c22051c0a3053e09a45f390ad105e33d63ea88aa97cf00fc1f383e1082e20bc41487d521662f9c607830305ae370430b90b919e92f9e01f8be704f1338e41690ac98c3005c01180e697cf00fc14f83e707c20a841818d2505ae185c67185d3179f105c85a85ec814731d40518c610d8e00fc14f83e507c20e840cc81c117ce014c151925293f3154c2ac85c481470a7c150925e80f7230c67b829f01460a8403d8bcf184901ee05188c319ee4c144fc93091b460a7c01f810d054209e43e9879300f61eb485881549b4704ac6d150b1824606641f283e1183242c460f53098c9e4a9426249f9853e00fc15082790fa61f4444787ad254a0f941f08c47188204cc0aa81992612313c31789f90cb14c260cc83e507c242c635d88cc8147230c67b93050146497a5e7c10d053e048c5f38bcd80a61e32051c29f0546028c612812317cd028e14f803f254a09a45e68bcf188230d46078c4f014622aa607c3e307ca42c25e6c29f05462f340918c0ea163190c1988326981f0f941f08bfd183e306435e833107352f3614f82a3007e4a9485d8123179a028c60748c399ee42c463340a38c5e04cc201829f04d20f5c3e587d30fa221543d6888f094a129c85581550cb2196c340817d0da214540e4823b0e961aac84d88c300a6205410e8775014613fa03dc053034601ea858cd2f00764a946a890bb0fa61eb48558d5583ea355283ac62f216133de982829f07c60f9483a91b7221e18ac1978cf71a2e0a8413b87d1111e34bc6b288dd1abd33de01f927507ca0f8c887832f236e))) (q (q (ReplayFast.packedGroup 6 0x31dc01e8dab096a366c09984f30946216c72c4c33897a015a239c4730a662232523c05d0b2610a251fc62f148e42aa02bcdbf0e6e1cbc29580571aba28fc6d584b31b3630cc2308d87239636e2619c52b0a5e11646c384f30a562de251fc0571aba36fc6248227045e14ac25984bf1b56366c63b820b03e628fc6c384f314f528fe25f8c770966366c51f8daa951b14ac297846f09e62a3251fc03521a233bc6dc85d3236d015e6198dbf0af2105c415888f00ae18bc51f86589a1306646574a3f8d3e147451ec199101f14a431cc52d09dd015e51f8dbf0af2105c415888f104a1fdc417851d17c214b428f852b1b36102c8848d09147a18c43d7857907fa21d4098865b0cb208ec0e48639062a0c4c28a84fd079605ec435886f1006203c3cb923900ae472251fcdbf0af2105c415888f105e1ebc41287f707fa14745f0852d0a5628fc6cd840b2212342413686311b5612dc63b88750262196411d81e70626475428b865aa3ab14a4296851f0a5614bc5e18bbf030a491407a908d90c61e2251fcdab147e36fa6a0c383213528fe2bc84170c5e14744158a3f111e15e40cc85290a5a194c657c69f09dd147665791d51aba36ac28e8d871b7215d42e8803f223620a4859908d1a81481e0339110a3ab12cc6cd84bd1b7e14746c38db90e6e1cbc2958dab23971c3c27986ff1739470e2e884f30881465e296852f11a1465658a8a5d0a262c4a60dc13102a9158609981508a3b14746cd8561147b12dc63b45618ac2312401a90d119de0274296852b081214746cd91091a1204c46d581f3018e1e743d581508ac314b429584090a3a366c8848d09026214bc22c8db908c236ac6ae857514791476295852f0a3a312422c8db908c236ac6ae85750ac231dc0998a3d807a105c41787af02a207d46a045618a5e14ac28e8c4908b21184058845f1aba36e42ba85610e821cbc3148409147a06e460d85290a5e05740279261021a01f228eca3d0a3a31dc6dc8dab148605b40b38d410e0a07dc5315163817a0b62868c52b0a5e397605d85e508bd147628e8db89cb320ac20847a99c0a35ca28ec0350266053472c8e5d1aba12f40a887a910e236fc05e87410e5e089c117852f1b56082c37f851d20eb18a43f34e5d806a04cc2018c13082539660f88d409c5300f48568cf799ee20ba07ac0f101ea1dd251ece29148639642948dab0a5628f43e28227045e487a714c4c11c5139666d58d410e0a36e2714cdab148636fc294852b0f8a089c1178d41041e1c0c0728a3c9c4b14b42958bce9c0b14b4295852f086610d42ab801b08bd380e33483a29bf70a8c9284de38e6e1cbc6f0c6770e25291e8b1865a94871cdc3978714947f1c0c6a047c58f8a291c51f85171485291e2898515148d33d60b9820c988303dc8ea4c33807e32ba547c52d0a56144428b8a8e9827449c0a8479b81ee17fc913478f8f361e3a5f8c13f09612fb6296852b025604cc0988c43186619342584be98efe20aa5f2c6310262105c412882f10561fdc3d78c40979f102c8844a1985fa0e8a4f7cc3d22ba30b2468c0670869233e37681df078522a61e683cb143121763a886d123851fee2ba8bce8c7318e436983148fd701c48cb47e7a47629da3e2c9ef246627c2384c76121a119fe20781e9a40e16da0c1c21f232904d63b4917c80bf4c7c02f8135008a012c6ee81330c5e106c01580150306381422e84f1094e217c3d781e8830701140258ddd0056060a0f4d30b1bfd04d602f931f026a19fc0f4857b0c5e106c022802b002a457c98b87cb03e6215425384f108ba4ac472f41e9805604d498f857b0cfe4c24133862f008a100c45588c70f961f4c3e888550f5a223c25384a52156196c32c852302fa07a40f281f30e961b443408709119e2344431881509a613fc04f878100b2304c10e47c180ba0a2a33fc135263e15ec02f862f08360114025802b002a42ec3e58855094e13c422e8ded09e637ba09ad31f00960114099857b0c5e00ac85d87d1111e196c09a87031bdd04d602580450266379a02fd31f008a012c01585cb00be04d40998ddd1bda22a43e588310d1237ba09ad31f00be18bc022804b0056004c09a8ddd1bda099c2bd809f2396155c2e5840310aa1f1c3ba84a5098e108c98842878cb21a7c2e24135a63e011409a82870cfe33d433f857b008a04d4143805f0aae172c317841b0026100c42f87c5094a131c21c87c108422dd4305847e8f83004c2ab84c70872017c022802b1cb24c7472d478585ce43ea33fc04500be172c3178e050cfe21644208e070d13027c969467f808a129c2798e06850f099c7054135808a00ac2b99075026a099c6ff41358ae6172c3178403050e04d43e34287805615cc83a80450f9622ac6ff4183a63a381a09ac02b0ae641d402f85570c5e0114009840310aa12942638439026a1dd42118e59262a396a09ac09f1c8d017e2e5862f008a012c0158013080617943c28305026a37747058df9026615cc135809d20ea1f9c57e82c50306017c3e34183808a226c3f5405f880621543ba84a7094a060c079828708460734404805e826b1e14182802b009601142f285cb0c5e100c133857b0d1242ec09981350f961f445f48be51be637843f287c7111e237488a8afd0cb619642fe86d30e9619fc445880907611e16022804b0f821a2409b81331bc5) (ReplayFast.packedGroup 6 0x1de4215805b088e152c2ea85d7084631ac8ae919718b62fac029811505561dd43088081051a05fc35086a50d461ee40d34423990631cc634856d0072105c4128831013e02f4113822f0416016c237844280b710ac2b68039082e20ac44788250eee10045e8852d0a3e14ac27984f918e2102c8848c5f04da18c421186a10d461f1c2ea843f1112219422284cd09a2016c21444458a5214b42978bbd0a262a2a215c52d0a5e163c2c68c5b22ba31aa211c6310ca607be3818c6483032a042898ba0821f12cc63884f3017a08dc113852b030231ac8cb8beb0252043a0c0c52b0a5e11bc5c24059897e0162087c11713b101662c88473002212dc37a83fd0ade00e402c810f1afe36443178417104a06043e3826719450606296852f0b1e1634667915d1ad5043e01c80110ade0ff425b852d0a3e14bc04f842317be369c0f788d7021e209441788270eee1f5c41887950f421de42238445022a13e424f81811ada4574669858f00a6368c14592510b7216dc34185f902f61a8c27d41818b1a015423b81810855127e1588ca6884700e4344883d082d07be008856f096e30448cb84171ada209441892f880b312dc02c8d7f0ba236820d2c7b1035506062dc80810d421a8c96c9244821f00e42b78417105e1e840874059830201640d28c0c821f043c0614115807207bc08a80c0834b02f411b8227022e119409489d480b311cc0c08d9117ba164437a8039002215bc20b882b111e209442a87770a9615242a083fd017a147c21186d709ee465c6b580590bf6069424f84c9099603d423288610a22194c35188890a6a0872430c52916f51ee63dc888c834b15242a0930c80b3465c6b581b900ea2f74294851f0a5e109421484cb00b211945d68a370a6a482c0d24423807215bc20b882b111e20bc3d0882510aa02f4295852f15b6129c681800f0256108c2328baa884706e402180bd0a5214ac32c86a51a3a0cbc23281771766078c24580c08303164423986f5007200442b78417104a21542a480bd0e5e14a42968227045e1cf42798423094e04ac0c08d11197221846118043037213bc5df86c890c320bc3ea80390f870ac413d41818a9211cc2c886f5007200442b78417104a215427984a7094206040068831013e110c41387791056223c2a087c310c228ec329870318062f162b782b10b7128ee2b78417105e1e543528bc5033206ec5ff82b10101218605e852b00ea06e432c86a10d4a119451d81a908de1ec443084d28f87152423985910dea00e4008856f082e20ac44787c30cb206e45e2c5290a5a32ba3e1c4730b221bd401c80110ade105c279809f104e1de4415888f105e1e84294852d0a562fcc5cb87c30d3e1a9427788b18376324a3e1c5490a82194c5cd85b909d6145c516807901811bd600885290a5a353c6b486f50d3e1a943198d188f0714b4297858f0b1a1be6665915d1a951bd66b484b71aa618bc008856d17ae147c5f08cff1936099c37a85410bb6339c5e288b10ef216e415282b1055e332c6038d1900ca0d6417382968deb13cc317856d08021a244218783111e216c3e186530942129c2c4858b0b1a1bd437c818123812f86317842310aa22bc5e2c65317831c0c6984bbf865e083c0bb44fb89f613e48734867808606dc3d4c0650121186e296852f19c245746bd45b58a5a14ac5f8459188e600446da8591097e35642b68417104e1de430d869f017a119428e85290a5e16d45ba848916f5186e23980111b6a164425f8d590ada105c41387790a5214b430d86a50f51186e008851d0ada14a429685b90c36305c15987a99a4218ce0dd84ee8c3714a429681b909dd164601c84bf1ab11476296852f0b1e163466b915d1add11ce00884c118de31cc04f8c57006e11c43e9879f018e07dc63244718ae242fa211c4f315b5029625e8c6880af190c09e8333065500466198d5d00ae130463b803d1b5610444128855106212d46cd8133014a00446c3842189e611bc2538549088100466198d5d00ae130463b803d1b56104405288271096209442a882f0a3a1ea40be84b51b3604cc1fe8be10a3e4344677826b08e211cc2a184230842129c00884f701421e5c1238243092511ce2388c331aba14ac8688cef04d61d04397862900ae12d46cd87a9098231dc01e8dab082220ac43988250a3a05f409983fd17c214a428f852f189211cc28d8bbf0476079c07a879688e714ac2978b9909122e12238cc331aba14ac6dc857521a233bc2e9826b0e821cbc3148057096a366c3d484c118ee00f46d58411014a1324413884b105621cc412885502660ff45f0851f0a5e11c462487c70c6e16442998473111a186c5e045918a52147c2958519178a1bf430d888c88e313242a185910842129c27a888d0a66188424840a580ae36ac25a8d9b1ae602942798e051b0d0296297852d1ae6457466c8269105621cc4128855106214743d4817d1866357402b84c118ee00f46d584b51b3604cc1fe8be10a3e129c2a486370c66134c43388651c0a361c220844701ea11c405288890f2e14cc11d851a98931ea402b8dab096a366c6198d5d07fa13cc24e8d8721a233bc6dc85d30aea1f1a3d4cc331aba015c2608c77007a12d46cd81330e821cbc6248d871b7218a488d88250eee215425285430f521094294852d1b7f2e442448b92989330cc6ae80570982)) (q (ReplayFast.packedGroup 6 0x14bc8ae817f0c3618bc20185ab0042016443080af151600c42b8826701e2336c26685458b96174436b8cce82ff100c01085ab014a1514261817e8a8b02bc545803111ae066e577882e82ff14b429786f88043152c0578a8b00620ac42b8852d0a5e09e43e587d30fa21fdc42a87ad105a223c664928702ae2f544f7819b22ba00840bf8545175a24d43468b25096a186a49ac52d126a235c2598d4a8d1b296426745458c760c4c25292490d1a49c2010c52f0a5a45740578a8b1c4a0d645d680210806235c6a584bd0c36151432d84a70a2a35ba2a5c1330262152c5d6864d02fd2f566668407015e2a2c15880310ae209e43e8888f0a5214b4664928713de0664277869f0d7e186c2a286588f8700c43e14bc986b20e6a5dfd0a117792bbe3ea87c2815f465c6999197177e218464f80af0ab216ac2b88aee977f465c6668b1980ca16ba577c0590a96201601d93088a9714b4295812b026612c45d645458a5a14ac3178631175a44240bf442b86b241da057d207193e15140bf842b13de0abc2b882671c4a2eb4201920701e216ac0578ce915de352c2a5886108b235ac2ed8805014a130c30d862f25ad152e9038aef1a9615140bf842b13de0abc2b88e25175a00dc13c87d1111e12f42a5861a95df15140bf842b13de28fe1578a378ae2497a057c54502fe10ac4f782af0ae2481c666806504de16ac51b8059014a2184021813d015e00a4202925f1a9528de90390d11ad615140bf842b13de0abc2b8803b04f21f4c4168805082e352a402c54502fe38945d6842b13de481c40284bd0c5e186a402c2af0ae200ec13c87cb04ce38945d6840301e21f1c3c1c5d11aed15169038ccd00ca08cc39e83050a8a0da414e4545a40e33348a391a70a8a327a350c1c1012116be0208123011d15162a2803b0ae20b6c66686a110c20b9c674809d21761f2c3f287f7058a15242d746a1808233342a3c065024607040454545999a16ac02c80a50d422182215d207177d05fe296852f146d03c62c6858f0b0e16ac21580f10f062bbc666853b151605fc2a1c4bf014914ee0e0851d808a1ea20bfc02f0b1a163c078878309662eb42c7858d0b0e2bbc699817f0c3614ec28e819f83ea1c0c51f417f81e212f43c140f1979200f42c6858f08560dbc5ea858b0a76150c2a285470b0e14b428f852f02fe186c20b8825105e21543d78bdb22ba44448cb804f151620146608e2506622eb409984a7094a10540ab8775039205f4269819f163203c48464bdb979200f429d842b0b1a163c0bf861b082e20943fb836f0b16150c2c38ccd0b5e451c54588051a02190c1988329003a0a72402c03d082e209442a87f702621054189819b06ae201425a8865175a134c25245af86860d646808131062505fe5e4803d0b5e05fa5ebc03d082e20943fb8131062648e420a4bd58a5a14bc5ed915d17a916be29d85430b5d2f262c6858f0a76150c2d580a502fe130401f861b0b5f45a420b85af23712f1e93e8278977f33340328dd2977b00ec0aa4baba53a20a251bcd0122ba3302215c58f0b1a27bc5d58e2508562a2c51b802f175a04cc5de4bad8a5a14bc669915d1ad928de51b8a3b8b561a8a51bc58f0b1a27bc397873d0b56186c36486a5161a28dc052816d147528de397873d0b561b2421585290a5a053450b84ee88571cbc294852d0e7a16ac5e38a37178e2eac5d6842b097a1e0c712858d232e2efc6b64b198a5214bc58c85130a392efe5df81330b1e16348cb8ccd00ca14745e4815703e621845e8c04101212f2629d9172978f2eac712858d232e35b45d6842b177e04cc2c789ef0a7606640aa87ab0f5a20ac45b8bc70c3612f420b8782978f14ec2a19306977f00ec0bf4bad837228ea5d5c58f0b1a161c119873d06d22eac2158bad199a2efc017914718112efe2c7858d175a3334119873d06d2161c8a38bab085616342c789ef175a34040988a8b177b068c2c6858f0a76150c60781550f061eb425e88b7260e186a5d6c58715dd2eae119873d06d2163c2c689ef0a76161c0bf82af147606640dc8a8b006209e43e9879315de3334040804f05392bbe296852f08652a2e296852f181245745fa4a3b898216ac39785290a5a1cf451bc6c909dd27be296852f1a36457466148618a5a14bc4f747b980a6494a3d8c7d70f151df615282b117e905fe296852f02fd1a8e26080a48d4306dc091914e814b31f40088c570ae2016461386a3014a320c3508c6f08b231a4639803f25dd1bd637f861f0bd11a8662b8267014a00442b886a30856320c3508401110642cc30f85e90dfe31ca052c6a301491b5e295852f0162117a351c5d10ba631bc8688c5c814b315c00886a301491166295852f08c21162351c571007e127a350c52d0a5618bc3188c71179e317a308c46f1711175e2e887c68bab37146da87051a8d13262648a928b231bfc329454b8c5e4c1a27dc62f0cb113e60298aee899b490c3e144c9978e144c5e4449f8efa105a02cc05921a2458a23bd2d504f111ce09e8176888b11bc52343118fee0c4221fc46f113620c491244238b1e014c155828a82ff163c2c68115990e457464f410f849a1d741fa90eb22b5016e0e084ee80b302f4008852d044e08bc28f852f08e601646398c6f17a2082c6418401013e15b40878c690072105c412882f104e1f5c41887950f42) (q (ReplayFast.packedGroup 6 0x28a62448a28a5ff165c2e1471d870e1c7297cc5590abe1852691c1c71a454bbe1b48367032243ea8ead1d50f114b6643d8536895b12b4225850682ef011c0bb52d783a64b4e18b83c0a59309bc1398366a58b165c2df52a98062435c3e14a598c1e2962947c31f0781102e139840b0c9a159a946c37501911c7618d91ae8d5b15dc13c46a98d5a1c74354528b8d021aaa943c241136946ce0be91b2a4fb12cc26d5271862e42ba92dc19506d9492e1c686c8a1ff43fc29b524780ce120291dc317067d48d610f850aa467145c1e6886ca44f0c5c8a0521f84520db21aac17b06a9134e34084d2a42700fc20b511180aa444497b520b8d060dec35552078cf210642c251e5828a08e2809c7050e02404a8b7c57f0b02395a8adc0310f86015486b5089832a0daa464d29d0f9d21a644d88a50fca1f5484482788f83164c3e048019002492240cc23f079a232233ac8691031085e01b80c522de09e210ac6c722b5080e36385c68403080410a8202835b1cd43968674835306b410b81a8a3ab200c1aa51cb944e2d541c08b7ea3931d5c8d951c180da0a728d9c245236546e603890faa36f09141f8c3f1233b072c355517b80de136421c5177802a006c04851698d0605ec873515b8d7e16128a7c06500c60db28a3d0b5223544f60178e00a1d704ec0bb486da2b643ac4365111a27a01fa0a1c143096144260b6834081931a0c35540c58192000c06250f180ce4c62866c1d30781432e17986148f631ec403f50bf84a20822851c63102620c520f4c1e9082d427609886888e3309bc38c508d8aee4332590c63b164105ae292816aa0ef15d484e50758ada4c1a5f0c24917c1396601b92e88b2315cc2c84dd38ad64bfa6dcc02d259136ae01d928a9b4709049234bd5828a2f524d4c24113511a36289868c9b3700dc13c4d87807609e26bfc56f22ed1c261f187089ae700d49854d6b8072105a6aec56b2601351e2b5925a9a470f7c9624d1d87be43c245ec75511792a2e34d8a8a9a130aac6d14c9d807e3272681c3cb249533be11f919c99d309548f2441387fa104a465c25d119522d613588b49157099c455486d8eba21b266cc76522f5333e0578cd892cb333c6748965078e24a2674c3c9079a2462667c95712ee0f2c48d4cc98ade2302162c09d0ba60b12663c44f02061202661c57f0d762aaa65dc5970b321d1a3c2c59d0f0931de2c092a086ab1a0c1aa4c658592233a624c4a9184d30ce5cb89d909162e12613c1d50a15303e0378434981b08a4110820a97eb177422f4bf180d608e25f3c48f16f92f861f6910311a52f7e12880fb04712f761c482988517163c1454bdb853e0a941508d2297ab08bc1168bad8c8e0caa592c52f01fe08e2577c245034d2a3613784070b4e1b72545c4b5246926a6289853690e308fc124824513512166438885894b3182c2b34a3b8896485c49ac539043e088c2868735211d235e39687350e1d218629592128f07094406d910c8df3094c87b468d839209040ff46898c620c4a320c5290a562e5c53d851717390676099819c8c372154252454b8a5a14ac32084b0899b190c33d44218076428c13c417f82fe12f46b185ab0d4605fc25e8c9b0ae20084210930111321f5401d827a884328ec0bf861b096a0084113822f029a152c2108c9b194e11646518cab041a15145464421829a05fc25a80af0042089c11782b1099a10846038c0308b2303460b820d03ea2a32210c4bd084234622a5c54b0ae200ec25a84bd1aa634c461d81332611186e157854b897a326a0bfc5ab0982029401e856f082e20bc3ea87af0a9605fc5f38133007a30ac9548c968a9705fc2b784b50b56310c02c8035082e20bc3ea856f096a2f9c653417f8ade12d40bf8a3b007a105c41787d50a96329c15782788a9705fc51d803d0ade105c41787d5015e12d426690cb194d133668f8421182105fe2d586a302fe15bc05785ab007a105c41787af0a9632cc15882af099a349a2a5c03d0ade105c41787d50f5e04cc0ab82790a89105602084148a8f1f1c2e586d682ff16ac0bf84c1014a00f42b78417105e1f543d78133015e13340ab90cb0a8b32ac0fa8c96899b108426080a502662fcc26681991779133635f880e884301042a3441580ca048c045417f815e05fc20a82af05662c645f94415815e324c1588b1917fd05fe010856f0b561304052803d082e209c3bc9300815f16ac0bf80a500b230b464384b719a615c4133802107fe03c420a8ce10c5e12fc66580af082e20943e3854519b510562d586a302ff335c01084cd199602bc2b78417104a2154418841519a605fc2a58421199d152e20a8cd3099a332c057856f082e20944188855105e1e842a5882921661b5c66d85cb0c3e17a43828cc68a9705fc61681f30c36152c667461b89e64c6c344454ba1a24a3c65d44cd882a334c66b814d0042089c11785ab099a333c22c8c2d041607cc3a0872f0a5214bc83a8a7c899b14ac297846f09e62e1220ac4b3199615bc05784b3199614b4295840b221233040bf8529096a338431884151a1245a20bfc52d0a5604cc0988cd3179e3302057c03f190d008601080ae822b045c06040af8a5a14bc08a40218b56008405280af096e2eb2057c5ab0042016443080af151600c42b8826701e2100c0bf861b0c5e152c26685cb0dae1e0c6b5454b8a5a) (ReplayFast.packedGroup 6 0x36929f5c043196e149c290923f104a209c3bb884b092604340dc808b27d3149c292804f00ce109c6bc53e785464d229f2c4bf1acd1ee615180310f714f8e31d8312888f174422353e1805a01fa86cc03101ce043486c51d58e0215cc2f5431185420d1413a87fd0f961524188412d825e04b409891d4a7bf27545bd848b16e91f8e14080c9056e1f8c46253dd87ca1a443a34d41848601e46a0530581764c129eac07127a94f6e2de85bb0acd4f663b686070a72088c24253d7941201e44e453d58b4e10da9e9c5570aa2171293bc647064d44b62bd92768c93293c03c89ec8c8b19243228746a163289c4ea807915851ede24c863f909a20a231ec63f0c7a1d1a0a3c2490eae051c1fa44ad8dca12b231bc0f7225913d63ae824d07ea206c45f86810d5605f43db83810d021d74126852107b2122430e810f07ea206c40b87b310c6221457784d3248a18dc27a813300aa42c23dbc3810f6d4f463b583930df14f3e1ca85c6a4630e3c8d447b7a4621edc36d44d382fa134a9e6c7b726954f2e22a8486a7931d7c38740858bde477c0624083810a00040414b4188662d049e3c5a30e8d4f1613782f4a7872c2c4e493c1891a2c0a9dfc24907e542860c581c2829f42840a753bd82ce08329ddc08f00c2019c24253b9886601ae21c806b211d4ede033808ea6a30dfc9a8519da33a0fd29dac6690d914ece12c83faa76319dc38b53af874642ba9d6c5bd0b761b729d5c18b07454ea61d18368a72305fc008415982664a220a9c159000a054a9b5c59b0b854af695e827494970f245254ac1956a293c1e38ab89567293456083cb15652a4e1e48a92a3732e8c5ae83cd14f9432e1679390a113177c8654b6d8afa4daa332c2430cc90d561bd83548e3b1a5438e4b3d8d364222594c5a723712b5e56b8b3d16522db259ec37106fe2cf2594c37916514e269c493a906f20dfc59353a9966e0dc45b053a7973e2e642898a7e8a6f1d5429b53a5a16a103a7cecf9d054a3d1a9d1c017003a02429d0d2c505b14e7e15c939d8fbe206a9cdc019003e02429ccc48913094e5e2cb861487db06ac3db83eca72b01949b353938e6a1cec26d82290a15140e28181e0a723076c1e140c183e6055c00780c09def3ad476182a51ded4dde12f910c9c2f385c7dcd37705620a8c7dc538f96aa043c5bd538d8b420a62311c62326954e2e7c88e3105463ce29c4cab9159e0dd4556538795722b3c1c089fca1971684865536f957e2b2a6e5c33106d92abe6ec82a91b9527fe4ff8abb06e62aba56bcad715760dd45574e1b9c363d149b78e0a9c374e1c9b782a11c354e1e71f82a31f354dbe15682a71e411e6688b87990589133e0be84ce9cdb4dbc7df8f73054639b29b7d36f1c160a9470d536f85624dba456cac5159612245664623915a188a9c2c0fd02514e0e5148a30a68f4d1c5be52cd814e4b3270bce171c0e0a9473353819d0e0a8c747537f855a0a8c7ce47b180a61ec29bec2a71e454dee6e582a51bb14de674382ab1cfd4dde7b682ab1e394dd683f9158a1ab435413a537385220e829b1d36307414dc636385c0a6df3c841558f72a6db0d049b1c359067d3c7e2b890609bef3c7c9b18e091bee0aa46fe5363a6c60abc1508e18a6c74d8c71e4f1fa6da0acc15382ad1e3d4db69b68f1705563d0a9b6c2b105463e629b5c5750ade3dca9b4c5710aee15f481f53678b4243ea9b2c5a105de43ea9b1c2a51c21438601990e0a6c318c432d535f9eb63c6c1558e00a6bb389c1528e0ea6b7223c9acc62f0cb54d5e9ab8e4b1bfe0a947095357a6ae3d4c1558f18a6af0a8c1588fa6a6a316cc99b50fd878e4d42796cb5506fa289a789cf2d05560ac47894f2d9e5a0a8c7c0447b88f643f29aac03d21c14a6e04e929aa6a700ec6f44b6b8aea410a0cdce4d206e3d548108033033633224f8c9f116d54d460e38ae8a4fb49f42775315848a0e049a54b6ba62a2daa99bc757266e0fd29a7c24d048a28ba9a6c245047e27b25abcb5d16ae2d7a9a5c75b07e94d262be925ea68f12245ba534596662cd42448b2e96af12245ab534382e60d02311c75b0c454d0633586c8a67f0884118812893e34c54122823f13e14cf606e8466a67712ac27751e58da2072428a84fc971747941964b53865a0cfa54acb8b174129ae54a83c9079a29aa54aca95078e2d4a992c7430e82177c16a9325016608e299cc48b16ad4cde0e586a8a66b017414653338e6a1cb438a50b782e608426f0c74b216d26ce1e483cd1365051e0e58146936b1cd43968de08ccb091411d89b4835b1cd433281ad1421175e2eb87caa66305941a05301862e4c041e0532f8d060dd41f8532d843e14e2995c42f00e54ca600c802501cd4ad600992b4a3571cd439691aaa64f00dc3564a29945228ba8f2c7430e8205048f25325816e4b12991c3c914cd4c8607f848087e31d5c1f8531f81f601ca98ec055263700c486c51b78eae46da86bc03121ae09d298bcb5f174a0e045185315849a090412389eaa6232c3c5848511160d4b162ef82d496e316049624b418b3e10ca538cb7114e20f2c5a04b3182fa05ec59846658cca433a5b5ca21047629ba5b4c7570eb62e925b2cb6b16d212245b2530d8ce6235a985c5750f194c2605680ab04714c1e0c290a6a60308a41b44b138a222c4a853c5130392429a432c865103d))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0c00888051ab230fc6b79197182e1f0c3e790b3046e11646c18d471b6130fe5e18c7b002208dc4028d5908b2360c6d88c3f25d12f0e5e182370a5214bc66b8d6f188a305c66ec12324c1335e296852f10ad311611b88051ab211646c1846f178614bc5c48237100a356422c8d8308de14a42978b87100a356462285811786123c27c8cd718e716742e14bc3978631162bb8db09787185c11b88051ab211646c18bc3188a305c01882790f9e42cc85e8db0988b20146ac8237178611646c1852f232e35bc2378ac4978720146ac82370c2e11646c180491b6217442f6889b0eee20c45e18c17232e048c6b7808f08de01945238cd6978720146ac823708b2360c296852f0546335c8ae8d6f08de4b3416b8cea900b201460b857d0943128446048058afa00fc4028c7b24b9201611b81230a5e15f401f8529100a360c8688ceb1b62105c41490b324c642e2402c52f21e233746b74237846e4acc6ac4237846e305c4028c7b18ee11a4622803721a233ac6d8857722be0274294852f0fa61f3c3cf90b3018642e40869262900b33cc6ac88050af612f46da4805988a33cc6ac8805097e31ca402cbc3100a34f2679cc45006e15f492e4237988a08dc6c190d119d6421c6d84237887a01d46228117046e089c094846913a93376237923f104a1ddc4188a4719ae167403290fb259a0b9c6754bc78af62f1c9ac4bc3826604c45e14c7b80220abc15882a51a42305c05792b30a7635625e1cd051c4a365a5d7c62f094d28e6230804901cd1c1e2b882b10f8647446aa466d965204249ea465f8a2e0904383452783aa095410645198cda197c2b3420f84a2036410740838a4e020c28c48578b3610ca41dc1dd1471149e04185270a422e1a390c3cd26ad1a8642b848489470b5c467408389461a840418721095220ea390c44b09461c8228dc7250ace114c28640838946149429085231786020c5d7844b096a20ea251c4dd0a3628ec2514c4d870a1dc25d8c1df0dda0f021cbc39722692e3e2cd8cd496cf15fc3144a3983b200a249ac60725fd2166128910c90af08c426d450f8456143a421c47f09021cd4904483b8a0e142439a920c89ab4ac48af40839076148c2908b971076149c2908b870106210c42b908f08fe08ac26a850890af020c42187350952141a421c5250a422e4441dc4dd0a36020c28c92111269146626e85188e4b1b9437485668893181c84740838106137422487218a422dea10cc57b0e064d62041c5210a4a020c2248bae8107020c22491f50e4a0864390852516ce139c2748bb1107628e2224c5270a4a210c224844b1705210e22484dd0a42112c2938b868893112428d483b87024672350c5210a462e5a249c0ff09091126291852109ba2e5a221c59b0b89109e1738b28861b0be459440838886112430f80830a4e148418684b31b2a109c42b884b0921110e041844908861a82186c083061a1122221c56d0885112604184490ada358420788250eee215466e84271075112604185230a4211246268daf097e12cc63d8d9f03e62164213444981061124421885b171d112667984611b1611242494d2b909a20d2679c521094613745bd44498a4e148c05385db0891337e425883e996f1d9c3144c818c0e4eea628c067012130860918092971f109c2598d9e90e701149db485383e629d2427c89b212d1a860418d571ac20c3629385210c3e124442788730619110e22186a09077367c6ba84d50a36128c231844b0a311a8629385210c3e124228dc5230a4a2e3a28cc5270a4a2e0a251c52516ed128641787d51869124e16b8cf2888718fc20744278c5e148c29284a0861b148c290830c884b1f54455430d8dfe1462041c4931a56020c6de8425055e32da041c51b1ace020c6108045061a128c6404425861a320429385211b86187c2b5849110a61f546c38cb68107124c695851b1ace0c3464085270a42109c6de80830922185c65b86a1107616042124083892634ac04182ad196d020e4298795109220c42138dbd092634ac1868c81034600bc28d8d670a4e148c0418081022e002c6288443253e11846c746a18faa00bc15686ad1b8502ae05580b1211d109e293852119be124c69582b3061a32040d1851b1ace212442988310f2a020c6d284268927146c6b3830d1902124c61086a11b7a35e4424884f106236949f28c509b4b370c6d28d8f08c22b0c1588cb69b4b149c29185d1088135e63508dbd0a4e148466fc4910c3e370a350c5270a421a8441a884d0d8e124430b85c68d43146c6b385810a4a1b1c55585c519be166c86e8d78884b10942e1859b1af1128e2c084a28927124c424877727d2146c6b380450d413376293852519b9124e2938521092604348d04d45855e361a28dc30d190200f429185211b66104441588730a3607d46a244258a4e149421285870b85128e2918521094612cc9f58c508947370c2938523083a11842598d8f1b4a1744220908309454fae6d98da503e6128c42cc8590a354f96291852110e636cc0f9851a8947148c29281330945109e08b8c50827f04fc01444078eda436a186d3e50a4e149465b857d27d630842038d7900aa0c342134407996e4fac61093e719be01c4203826f0a4e148c290923f104a209c41888551096124c08b8c51008e4fb401480970162110c6c753ed8a461494095813f0946) (ReplayFast.packedGroup 6 0x3dec1518f2693f709c499482d88e1709cc138870a932b23fc49c894512ea243c03c82ff1342251449f899f127223fc00f8019133a1d344fd808b121e090c147826f1bee0dbc07e82730b66426c70c8995050233cc4a849fb92ea25124c9c37113f625424c2c26f26ad25d61398f5c927f09cc1c98984869f0e544ba434d875a0d341a790e681fb24fc17d80fc93231d8431449858ce20ce247ec925078e258247bc8f711ea0f1c47640fd930a03f449f8d8f132623f44c8848d11fd264e07e893f1b1e24044c9848b133923f6247848911f9261617c893e91f33e6c80a8283854a3d1207ec93f11f203f4141872d22f923e649f8d8f242225fc47c848d1309484613782710c121db417a920d844614e26cacd9526f63722904ce8b1d020a8c6e7517389ce059c1d14fab803e00640474e2d89ce17026c7c1090c260a0a38dc0e506291c3611090f68e17389c1d38e2c8d733eac7ab82a31c9d1a9e0ef9172878b1c3438d870a86ab1ccc3958d8f07810c8619083c481931d5406441a78d0605ec3d98803117e069c1aa86a7029a4902358c6b10d721d1a8fcc0b12359479e5d18a7d0a2a2e5a6aac7eb1aaa46a28e8c58f0ae20a942dc4c13807a04cc6098416a3830114047518d80820b62375c4050dce1bac9ed5187854636c257fc3cb15fd460e120823f047a274a8b9c27304e21bb41e25161847e08f447b515d848a4f34577515b8af2105a89ac76b04ba43da57bc75f2681236611488d88f930f640e48af68d9f1a441b546cd8d9e1b343e451218dc6433a887c68306ea1a9a85ac245269520de2b688371125429e2608210a14305f4577508787062c324bec317066d1016202897c9ca339449598e06a10703941084f8b879a242a7aec16d07220cda776d2291a05370e117874686cf1a441b3483d88de35ac41e92249b7b4d6c4504db583a60ef26b0c2670aee174492190ba9abf35846af4db38e9e429a6d8c0310aee316413c490d862e0d9c1b28733121936be2ba85ed216a23026d2c24506fa4d2a6cfc5932669365e1b0829c9b2b4de415893809b1f087c87b43fb9cda385c382935684a7094c1fd4d8b87261dc26c1c7530b663502204c31706711016202840908c535e61148221041935d6303847e9ae70c5c13a4d6f9dd63bbc2798eec9acf1a441b3916125dd29465288ad29acb093c9114d61879a295a6afd29114ad18fe31f84949ab33d0c959900489cb139466a4ad9a466293a528ca5124662b626abc317074535562d1869b19a935461c589fa9a9b12245624d3d8ebe4ed2280c50109892d4619a83a29527144c4364a718cde1612534ca71152629a41e68b5095270f1c5494b6da6d22db47ae856b1eb504061f38101017208e2697c3a71f15348601c8d178ade163c0f44a65874e29941634aeb86f22baa682c18b238133f68b9815299e71a6c92d4ceb84b24282672c01b002a023a655c85f094932663d6815298cf1a449184c3982f64b7c1aa41ff838e0f2c0ff4c258c0e10bc24243978ed60e5a60bc37323cd3016158915a97b3043418142898fee09a431881310f8e1dd414486888d2714b43494bd58c8e0cb25ddc80306a52bf63178133252907660ec84af0a112aa617690fa827f010c09f479787ba05ec3cb490d84520f02485c7510392145457448898d2a0dac1b6831b07451ff61e39187038e48aa3c6c755260d1bee373928e8bef1b8c890453d80a615bc3c6430f8aee0c3a26ac5570abe0cac9774443921a242c01443eb8b660ae21ebc1a9079f09148fc434b8ea21d5c5dd4137826e4f8a1a4c73b272a0daa18ac27105b10c462be857120090c3e01b84d48583155c2a885c0851f15742aa85c0850709c49e242758d220da20f6c31906c902fe2c0844281530744104409b9a5e02a464c829f07c60f9c04d8ce525b60b5c6a68d5f187217442bb915f25c200dc8c687d30de21c043cf8d6518f6031c63381e307960cd4199828f17aa345a04dc2bb01360e9c67e916300f5026e0548c9907c60f941878cfd254601ec6a8803701360cbc18a8c670fa61eb46b9409b87ca0f8c1878cfd254635442018c9900f600dc970829f04d22f641eb8d17054209d43e587d30fa21f943cf881305820b1c16f82dd0bb20c44141834b06921e0404d812b065a190c6b280bf03da087444483eb0df60f4205fc3d3017e0f3c37d824921cd0c4664c829f1a2e0a841f183e515510c3e64c829f061e0c4468b82a1068a09dc29e87fc86230c3c0548c9907ce0f84188889b062a00dc0188c3917a6301409183351abe0c0c6b285d30c2e475218acc2519310c4664c87f715fa14f42a490bb000a0c52187cc99053e1f2c3fb830f0bee345a187c3450622001418745f78f9617dc57ec7f70fca02a457e82c717a6003c19a8c17062917de2e98d5e81530a7c1f183e507ce02a42fb8c99195630e401b8cea99570b5c6554ceb8bee32641f183e71a5e0e9c67292db05ae35346af8c390ba215dc8af92e1231a1f4c1e592ac941b0a946d545f799320f8c1f283e119fa17dc951807b221e0c9c6a8803718ce18ac4638199141a44b2655d2eb1a5d31ee01a81f1018d31162bb8c59264d30fe2c785b6982f18c46b24bd5868a33f25e1c6bb230526be1228249135d20160c583e50e8e46a41b6838707722f5222cc5d30be108de11b8caa813b09ac04e8774846f)) (q (ReplayFast.packedGroup 6 0x1a9c01386f104ca430c47181f911cd0b768c2910305c90a1635380fd057e0c1c2ca8521004e1bc41ef827304ca0b7c14282dd1e6617ac1a6875d230a205c1d881c7075e238c4428fdf0d0e15dc86143b1a30a205c40380fd050a0a041d886d504e63ccc01386f104ca3f7c2bb88e5218517ae07e828105fa0bfc908434d81fa0a0449642dd81fa0a0416e82df0a420f7c1d5834d0eba158c17f892c8b2b0934125824112360bf447645638eba1d543ac89732482268a183c70b12a21a9c07e827304e2009c8ab8961057a158c3bd82bf11d21bc400f826504de006449c82811f063c647d48309060e15dc4a285951c26048c04588ff19b225c486183710bfa2f822cac57701fa0a0413282b1006242ec3e587cf0eea1f1c85980f300aa17f434585eb1a3a1fd42ca477b81fa09bc7468281127107e61378f1904e63e0c01386f104ca09c416c8fa9017a03742e9857703f223842f88131007642cc3bd470b8e16207601380fd05b609cc137855d23c21c5c1b692ef031619dc701470b803e00646a8836705fa0bfc045828f130a484449c44fd804e09cc27e46a78d4e0bfc353870b127224ec17e848f11dd1c2e3538271004e007c00c82fd0e1626744a28cd9127e022c40e899f051e16cc713470b8d4e09cc138802722ae0bf438587e992c6123c47a470b804e007c00c870b0fd2022a385c0fd0aaa09bc2ae8271213620747078df91c420a0415282a10e16387c2e0838d127e250240ec55504de15741388f130b8224fc4788079120d1fa666c8e188d4f1a9c4b447a58d9625b2353c6a70f4a0f1c48e47bf903a0fd23d2c2711e4e09cc7e2826f1ef603f416d85550aba1e9418186cb1266363c15082a51c423f247e581230b8243d4748869f1f9e00dc93c47a584e23c9c01386f10c2e0c047e685770bde22943ea827704e2007c00c8d8f011e3882353c27304e2009c8ab895889ff24fc2e044fd8cee0ce2221d185277e23fa0fdc4bd1c9d009e27e81fb004d0c5606c906d22aa44ec09441fb83f6097c00f8019123a036483684e9012204a20fdc90501fa0b6c18191f11239009e0fd8027062a24144b282710e360b644c783c909fd0c56482831512c9083e0ea820e804f13f448280271236241418ac27105b203944b64027931213f43a887bf103e1e9435387e9062a02f448e80e501b2263407e8027003e009400c8511049a262c47d81d501d6047403c8443109f093c9de47e992261c6c49947bf84e609bc1f983ef230a09141b789391326243a353c4fd04e20b6455f892501ca263227fc0e512b513f60fd890503c625944c484ff09fa071c4ab91fb12c113f648281fb03c625944c484ff09fa207c67789710d4e1d3c120851721fd1a9e13886a689fb1ef448281fb03c625944c484ff04e213f4353c6a712e113f63de827109fa2584353d1631b4513f627e8517130113fe48281fb03c6259427f87bf0d961a9a3dfc9330d9703f416d827121160b62353c55504de157413889fb05b2048c716935689ff24140f1896509fd158e138916289ff09bc92b8fab125e4d5c2aa855d09ce171227ec751038e09c48b18ae883f7241407e827304e21a9c1df83bd12ea1b2c39481c5043e074c0fd8977127a25544cd892906e208fc14084fd0ac61efc27f456390d621bc401882124921b6c1fa899713421d5c27189a689fb03f40fd893d12ea2554140827304e20ef40e989290d4e266c10f83bf0e5209bc3df8f1d09fa09c41d2826f0ac63dfa3dfc5130a7226822b1d12f0aee1f9442741fb84e609c41de81d3043e07141df872912ea241407e890b124224dc14081fb12360dc43df827304e20ef40e989150d4e1fa44918563004e09bc382899909e612c47db47e984e609bc1388f891efe3c747cb84fd0ba6029c38087e91f7a0cd476247bf8d4e248c29c89250a2221fc33a919083f703f4482827304e20ef40e9890b124225d449b82810d4e0f344b7851503f613f61378fba83f71a9c48283cd12de14544ba827304e20ef40e9893705b213f40fd916101ba25b227ec26f04e23dfa0fdc26f1e3a174c13882d9017a09cc13785771f121a9c482896f0a4609cc13883bd038a0efc36583a501fa265427e886f0f7e07ec3f4803b026203bc85d8797177d265631d9085164124de4a583cd122d248649683cd1225242e48280fd121624841408936921709cc13883bd03a625d4353894b129e242c48b4921920a248449bc27304e20ef40e986a7125a24dc489890ba2c6242a490c905074a1a9c1398271077a074c1378f7b038a03f44ca891b12461d441b883ef1036207c40b8803102a1fb492486371242266442291909333144426e8924932b09bc7d2827304e20ef410f83bf0e521a9c28b85150a722662482c2fd12090d9e139826f06cd25d6139826f04e20efc1de8733243d24168fa899505fe25d4482848f134925d691490e705fe47d44ca826f245624041259241051e26144ba87051cd9490649f894692eb1d3c1378df7128e0dbc49f8975070a268c4888953034e4b62915d22921ce47d44ca80fd04de123c9158df711e20e1449f897511e6240c4759231850216cc45e522b85fe15542ae85c1127e23c2914c2ff23ea2654908c8ef091e24ea873c2ff23ea265400f80190116426e4ba8e1991e2123c4a34367871a0d9a6a8c27304de35426c7c26f04e2) (ReplayFast.packedGroup 6 0x90c0b5812d15222a3c32e48bb802223ac45d82a5121230ec02c81f3029a13142108e2511d9242645d801111d6497a45dccb9193630ac02c814d11761314483ce25191d24164de89b90a2226ea481d1e7149e145c56848a991522a0a480d26d073523fe38185d491fb164c86148fb85fa49823bec27f0efa0aac5f946d78dae118a47bcbcf1a3d23d60dd86c70745229e52188a7044e08bc6f18cf511e922c64588c5691eb14a429588f391e22ee45d98515150d23c64788a890a222a12478c5130a2e2ed2453c5290a56229c58b48ef83ea34d2476c13119fd23ae2b68571197123a67128cfe91cf0dac1b6838706550ea65ed83a891534c8c536470d915227a41e489ea86ab0e141aa930106d21ca438648e58cde198427f48e38c6215cc38085d30cb622bc3f287f714c923860d18afc91b715e437f8be9223522f6467832c899b15fc35e84cc914f2c4c58a487f94c2145458e4879a7560db2437c0e5231521ae0378bf08ddb077c37692d290d31a2c105484588ba178438a483d849e2ac4104483b84fe45142ce939090730154874481d820e00a240cc6831775035606a90be8feb2ca424193d48fe7000400681548fe30bec96d47e9907210a23d2c55d0b3a166c03980288f3b1cec39686c88ef7099c95e44058b3e4f1a09fc405027d146620285188a37101428d4725880a1c92393c405107502a620280a883a310140e8471f880a4eb238dc40521511c6620293da8e1710149ba41ad880a06b236ec40514b11b2e202924c8d4f101491e415d880a0572346c40523791836202860c8d1710148ff4687880a21e22fec405142117ae20287188b2b10148894567880a1b722b1c40521011486202907e831f10140c74029880a00a227fc4050acd0f161e68819114e0f1227ec6ff0bdd110e50086ff0f3a1e8444788a507db196c2a488da876325fc9cc8980875f3b841528eb0875b3c4c9ae8df8875709141f643a9853e32b41548c9087173a2c1528e9a86cf08b46e143538aea20f21a8c3e91abd0d3e370870e8643075c190434d871235ca1a3c10718490c261c58cea860f15c46a242df849a26ba16ec0b1147107b60c681ec820b101416d80fd02090afe1ee9168818300d406042bd806e4a6a147c381236d0a1615892a884cb0e048e4421b8aee21a20b5c3dd02d507e611d8de0834f1d5c946411d81fe423a004c97b0e360022013c079023900961bd81a710f50026004827304e2009c8ab80fd04de086c13288f503f2240414280251f5623bc4c288f1189a24fc4798903050216cc6978f80804b09940fc8024850b099410d88f101fa099416d83030aaa157427f42658012097c8f980268437086c004802704c309848f9421b843607e601380090ec6157438a87170e6a2f0c31440f384b614e2012c0fd05b60c0a00cc76321e500261398271004e455c07e83df04de1a9c004801901e60bf40128961124a24e447f83a9074e08f414080eb128a32fc49f8cd9133e30e4487402581e60bf400c80090d4e09cc138802722ae03f41378025091e23d447783a7050223c47c6893f19b2187c48188bd11d500962ca852101e60bf4012801900121a9c1398271004e455c07e83df12c624041d483a701d6251c49f8cd9134630e448840f3804a1e9413882d904e609c40139157001223f401280f3078e258c0fc848f11ed07e61398271004e455c06e895a81e709cc138802722ae002447e802503f2249a012c01900121a9c1398271004e455c07e82ff060223dc01288fd01e6246448983a705020dc443f881b102e200c3f683530e46234a079c3c712b100961808271004e0b6417f861700320024353827322ae1bc407e802504de25c448d8957125a0e9c1408f8d1e2a17bc44d88a510621f5461a8f8514723e1c7c4851319890066079826500320bfc40e894a84cb03cc4a8897104ca251200cc0f30032254c4b9894704cb0e1427e401981e600241398271004e455c00c821b11ee1b2c1d7421b81fa0b6c5ec401985fa006424788f28033007c13780191aa20d9c045828f091e23bc6fb838511e107e6247891f01ba23da079c3e901e6207448b40f384e2009c004827322ae0fa41e3881d129100261398271004e455c38583070012252448b80f312961d740fc876105b202f487e85130e2a1b844a741f98d962532079c2fd05fe23cc247895280130c1c2ca86a704e609c401391570012246413280f312ae0bf417f87e881e709cc138802722ae03f40798281125503ce1398271004e455c07e918505ba207c4ad821b01d603cc07787bd03f109961398271004e455c48c83070d4e03f4137871f0bf217fc16f896312ba0bfc180895705b2110c05e9329103e1ef4422868d1f46112c4af40098d4e009c37880fd04e6099413782bf050a3e0c78c8309057a17f47d485770be2430c452800924e50af6139826f050a3e0c35383ad075603f415f83070b2a14841ef82bd069a0b943f98351043a1d542b1817b068e0bfc4848f91069e250a1a8c7f30fe208741a88726875f0bf44b6434d84de03f435380f71e32009c378802504e20b647d485770be2226c45288310faa4b3461a90bb1f463e7c0188a390246384a15ec27304de0a147c183090d4e0eb41d580fd057a0afc183852107be1d748c282dd103e205c07580f30f7a22143458fa904de3c642bb83070b2a))) (q (q (ReplayFast.packedGroup 6 0x301a0f5c1eb044e1cbc00690f71a321aec119873d19860dac9c441eb844e08bc10681eb0a3e315c2a28a5a8a3f1aec25a800d0afa484c92f882f0f5e147c63182a11986316a28fc00d0996421c68f92931a29132e5de8153026623ba145cca725e6315a0f5c677044e08bc0f5417f99ae352c0bf84c1096a1aec6358d6d007a04cc51e8cf719ae31ac01e911b1aed05fe66b8d4b001a346c6bd857902fe13146358e25215a3404412882b026218c43fb888f1c5242741bd865882ff15e466b88a7096e35b40bf84171056223c9ac87031a6505fe66b8039006630f460481b901ba024a0acccf7104500861808092801b003445380210a7601940e08bd108d50086006817f02b2229c3a087370e5e14a42978021097e0a2c314870f0baa036c930428b8e6e1cbc113822f041605ae38785d4804300340bf801102b200842b7816b18460a2c0a681e7098a38945fd428b801a05640bf8011004205ac611856f081e20ac44780a5096e2fcc6088219180505ae0bf80110ade103c41387791056223c078800d02b214a4296828b014a06ec277869f178a32e40b5812f0ca50a2e0a682778e6e1cbc113822f0e1e07ae10685d483cf103c415888f105e1ebc31888750cb6078c37885d4804305fc008800d04fe0084603805519360044158803101e214a4296827b23a61f4c34f879321a613ba0bfc00d02b2229c296852b0a5e1b1c2da8aab13f24f4c2c084c50962008c0bf415984fe1d1439b872f10762f0c9c8400d8a5214b400681590d7e016a0acc15917e6321c00685290a5a130425e84b50d7e13bc62b8c9b194e066401e813303ce00443be925083cf326c1fe8c8717e6014c13488a70a5614bc20888250eea4f4c04b817f88be118a0acc00d02b2004466b817f03ce130425e84b504ee31a46658d4b180e354c0cc803b02660a8c5fc87910f562ef20f3c159051600420c0c301238105fe0ac801105160564008817f033209da0bfc561001a056400886bd06de229c2be840d0022193c26084b502fe334c62d8c1303e630b49e986d682ff15f4207882f0f5e20943bb803f07fa099c294851f0a5643745238dfb17962fac608817f0266132c0f181e703d603d43c488bf0d5206022b0c1590022335c666828b04ee30240cc8dfa82ff2fac2b08c1082b3003425e800d02fe0a949a485290a5a003435f84ef033212d4320857102fe0a940ac8d528c8316ac351800c830306045cd44598e0a425c22c877e8c670bd418145d58a5214ac8f386410a26144454144c98d8e3342145c1c104ef14a429686c709dd003600684c904ee335c6bd4277899209dc006828b0baa335c25f8c6a888f111c0078bae8bab335c6a5428b8992003414586ff19ae35da145c28b0af6484c415888f081a132400685470baa16d426245d59c4a335c68045478af64d82264c28b04ee003426485470baa15ec2da8c69098a484c71286330c62317a3bfcd4f21a2339a319c57b17d117560068277190616d6294852d0d8e18ca2a3c5d5051609dc26485910afa229c01f8417104a0ffc13386ff19b631f42c984b71b4218bc235854708c516465e08d688993132425f8c7c89930ffc133872f0e6e1c3c2958577097e12cc6418c5b18e21bfc2c9862f173a31c42798c6f21a231742e990c2851709dc006836f1972321c6598c570ae605ac134828b0992328c2da84010f8e22bc2c8869f0a5214b445884ee899332e465986ff02d615cc2648e05193d132614582690efd09de00682771972321c659857304d21bfc14586f50992328c7028c9f0eff0ffc47e44c999721bd41348cb30b6a132237ac62f0c62241c65345b58b26335c64f44c988020a2c65c85730f8e22bc46f428b8ba2174c65190d1191509de13b85770af6371213bc00d04ee338401d85290a5a1b1c2778cd7033207046bd8c23054609e496187d284ef0034294852d04ee1b1c2778199118d09de01d827719a6336c7128cc10c6249d446f42778076053400685290a5a14ac13b84c509921b1c27782a313f206640e084b1180e04ac71442778076003413b86ff0516237c32e85490d3e171c30b85438bd249cc452428b807649d213bc4b31b41003645387410e6e1cbc0088ccf11d6003414582a504ee053401d870f099211843148543114e1184294852f1b2212cc9308da701b613cc320454380760a9413c87cb0fa21f3c42a888f2166150c2da85490c5e1bd4296852b1a1a2f3c6d045b591be3634259819d1b41150e01d82a504f21f4444785290a5a28343188199195e1962264c4c51c4a497c13c8d691ac633fc3e886ff0c621dfa13bc01111d6333c14582a504ee029492f84bf1a6109de05288ff097e09dc92f8d6884ef497c6b182770fa21f3c44790b30cb61524862428b999e04b4006416b8c5618bc2da8ca6825f1c0c64b412d9972004445387410e6e1cbc294852b0a5e1c3c3148cb324c21bfc30f80db0991003600888eb044e08bc45d800d185601640f9814d04161d04294852b0a5e29ec53e85110fce2644541400d8022089c11782a5001a314c02c81f3029a082c527400d80220a941b7800d0a8600ec5f6827925121f440cc888f096614a429692e31885003600882a501e214a42968227045e147c02c81f3006e0534105842104f20034098812f0f961f4c3e887d70f5a1e7c447828b051a054c06083df01d6) (ReplayFast.packedGroup 6 0x114c374850f090d0d5618b83548e83156c233473d8b02171239bc10505e91cbe036806904711c26115910520e2182c24246f5829219346a446d7806a07cc85546c390ea449c8ad46b18086191a0f5c3e707ca07ac14f46a98dc61c4a352c8f1021d1a8e05b82388d171a44925465f8da60f2c32f42f385e64b12344ca99161a0dd454e400d801a21aa202c00d08091a1600688688cb300343584653801a49da323c00d21d5040600681008c8b00346b24641801a426231ec00d253118e60068bd48c6b003440245eb801a2eb22eac00d261116e600686448b6b003431e4595801a2d022c8c00d2271158600693dc8a9700345ef4545801a32ea297c00d225514b600687088a5700343234529801a488a28fc00d0d1513d6006910689a3003446a44cb801a451224ec00d0bd511de00686c288b300342ca413b801a04ea207c00d0e8d08e600682388287003432281428627187c85c428b870213d2143cacb158a12242458acd0602270a13bc49d0d0a134211bc065234508ce04981b9068108be18093de844f457c01b929683df2c24581848909162c2c18089c883d72ccc1408ae482ff164c3e3416b8f9a1de497b415785ce0b620a8c03123a504be2bc9164825b27444d989e081e3468c17d9152815f187c23b40a58062014c151808080b31c0483b401180264862006c237001a07bc51e8058801b01640cc8529025e1cf4006872f00221b2431c401180b204bc05280af034600440789391055212f4096837b02a2465c0ab8c9b0076474a0abc12f002215bc6bf925f104e18d464f4151825e00446038a3717e504b6113822f041a003439e8233025e4e4413f836b00b20664294852d0a5613bc338866902fe2bc2057c059033214a4296812f014a004400681571a3235fc413877909de04bc006872f0e7a1a7c3649391192600340ab8d19025e00440788bc5054a2ffc940828680b304bc02c86a3025e01649c88011025a0a942b88d8725121f4c09587ad0a96132a02cc12f002204b42b8816b00b20abc057814d1b56131492f88e8815f04bc052812f002204b402c82af02d61cf4006872f0d9215c4294852b24be35a43528b0d02da05cc4f98a410a26291202cc16b025e0044096857103d6003468c8bff1a5a00fc909882f0faa016461b8151014a4b1c15280af037210520a8c12f002204b42b8800d02d63464909882f0f5e00fc0a68c1b098a389467c4059825e00440968571001a05ac68c9213105e1ebc0a8805882d704b4097800d04ee12fc052816b1a5a0a2c61b81510f561f44455428b825e1d0439785290a5e18a466e416b825e12fc0528011025a0c1c3e987ad02a6078c0b54277825e1cf4006872f0d9207ac0088bff18461a94586880f02da285a0b5c7370e5e05aa0a8c00d0a5a14ac0f9803502a2306c09988f719f104b613b812f002200346498c9b097a32e409686f5185601640f99075193222da13bc12f002215bc13b803d0626103c8b3828a862704bc3514277825e00442b784171056223c1459391098209da145c00d192604bc008872f0a521cf429586c919721a9437a8b9b174214448374287a32e346a13bc00d192604bc008856f082e209c3bc882f0f5e03c415485b90d4a32e425a828a83d704bc0f580a503de004400685290a5a13bc25f82771a3222c46648033056237ec417828713dd09de09781eb014a14a40f7852d09de05b425f84c104ed0a1e3ca8bf884ef04bc00882b3161a1a946b49349197107be097800d0e5e1cf426086c883d7089c1198075001a05340e1812f0a5208bc39e852b03d634f410687c483d7089c1198075001a070c407412f825e055e25f84bd04ed04be294815703d606e429684ef0d3e13040978d69096e354c3178c9b0af6196445990b31a6211646b141eb825e301c0ab84c11ad212dc6a9800d1a3207ac64d8031055a2f1a0f5c12f02ae13042c841e7822e4c6a0bfc87f0a2e144452f412f82ae04bc0dc88a72302024a097d2b302ae130465c92b302ae12dc2bc8ca717e62304415888f025e4d620acc7f7026d055e00681eb098a38940bf815903de055c6968cf90af2079a0abc1ef007a08cc006873d1c4a0da489481571a2233841a28287082e15f465c4287826214b42958825105e1fdc3d7831302aa18ac0cc93a30961055e712852d0a5615e4856882b111e055c09584b10ab218ac2a9828682af147c856882f0f5e00f40ab81f519f5147e85688250fee04c42a241ef8466003439e8e2506d244a46318c8318be316c2bc834503de484c62b41ef8c6214b4295882510561fdc44786890cb204ac34f89f9096105660bf8233001a07ac2628e25044e070c28f81591906317c2bc8631082e20ac44781ef0cb50566712800d02b234b467c863111b6349a0acce250a5214b42958159025604c42588bfb1a2218ac0d18579215a33f441581e3111e32f43e241598ac205643d3882502aa42b40d18c228ac32fec68881a31c5105663fb81590a8b18c42a2909c82b3308c0d181588a8b15e48568e2910560dec93f417f8466003439e81eb098a38941b48d1918d235a467f81310c6215840bf8c07034605543d688b711be358a0bfc131001a34640bf91291996164c02e83450d121fe43ec828d0542326a0f5c1eb0a8a1586634803b1935151601e803f18ad147e28f803d00662faa28fcc69005e)) (q (ReplayFast.packedGroup 6 0xaa47a94abb95760abc1508fa69777379c76082a31d650fbe3ab83ee976b05a40ad8028976712fc25e936c8e8f0a7c60082a319290a0e1418f9a8d971d1c05c86ca83b70f8c0ed4baf8aea4e942f64bada00e4acc7a24b6ba21638ca5a0c4ef0d3649f2597c6030c0a23943ce4b13a61a2c4a58ec27f0532132e14f84ca962746ac2fe4b03880235824cfc62921b62fd22dcc40f0b7214044cf4afd8e521cd431449a7934e28741bf8a3295ef15b448d4af193f60e82191c31f06460e623ecd1e70fb22a0c2898b9c922343ec00d891095d72b445658517149d2ba612f812895b3131c6574abb9f220a947fc41db8122076c48c4a91929a27ea547c7270a11241e1168906950f3d4472482b120652a165bd8b55170248cc53a4a65877205141964a6389822f4a530c3e50ac600a411c814506d91e46393879094bf0cfc8b5832c94b338ec528d00f05623d024b6c74f2239152e06d825122024cfc0c181290a9625b2522c0db1487060c85f419789ea065a4acc31712b1268656189a115c1290601e8e72940f281c5864a3d808a314251cd17d09dd1a5e34b85a8946f3e4c79d82a5200928b615482af1e35285e1508fc0940f0e0c1bf8a0687170e2c740426582fa0992508ca5115751e2618c8788941b1cac98749fb86d6355c1b649f388c243e23dbc7b71ad527be01f858f054a07a24f4c5630a420e8248dc2ab123526e6234841c91c300bc470463f8c7e446a4d9c461253d26be8a68136934f0e0c1be8b60934b176c053846f24d611124d1c05305464c2a4d0c2811659267e2f086ee933b0f9427f894d0a564bba4cdcb15021e2bea24ac46f0397489466f849481931b6c0e580c893332c2455f8af8932f0e8c49f49938532264c14b4995886610d44c9c54f25a11a263448b0d06fe2baa4c7c4bf068126360ca869b062e0db24c5c5990d39262638689f48b6b16d4295833e930b192c19c4981946a28744f68f8b145925fe4a6836892ef25348d74975848a4cba4b9c94d06d92546270869d0b6a25424b8c5e709fd1aae3a986aa92df15e42be8b6b1eed25b607c868c82c7058c01449698e66179c4a64965a54613124b1c44f211d1a2e3b5868a92c31cbc14b495f929a103a4aecab915a22b64565495b8ebe15824acc387235d255e09d851e92ab052c01446938d261a5c27f49538a2e2972123c247135525462dc84c4929f101421b494d8d321a5427f494b8a4208e24a4c5e1081d251e3b48538928b077c11c46b78d6e1b1420749438c961bba082c223046204140e149418012159c335493f967a13ba49ed29d112924ee335873315ed24e634886c8926f16946cb466b8cd64f22499c4df0fd524b6115892b84460832494c7330e521b22493d363074524968f78d2b0929065e0cb82389247163c7d049218cce0d0248fc88907412476017819e83d315bc0f4491b80a6163c97d4919836206f411c491783a208e248ac13d0051244e030924692231c94474490f87c60c742ea8028921700d43e947a783ea1c145314035806a1eb43cf91228c37186c3d349098d7a17141d183a10b32372a483c7390a1923fe2bd8d8691fb42cc27e48f7897e12cc76e48f18aee15ec78848ef8a92172c25384f108bd23b627392608eff1a0c3bf48b1876a0b62400c52b06510ae68d48c670b32171200fc801003631dc15c81270246007c27a88b127a611a495d845e91630ae418088ed10020ae4093801f09ea0f8c1f28581003a170c2ac832d1162080c25f833a91630ae40938801003e13d41f183e5003a16042e18559065a0f84476873122fa021c1cc84bf116123b640082b9024e007c27a873122fa19c4475c301101d007e25e84bf003d1b9628288e8803f08b42c08063003e1ccc2cc86410e79018e31292fe803f08b400f87290c4e19042e3401f8572048c400808700ca018c00e801f21e231dc2c0804522fa12cc26d84ef0d8e418c372822d081e006c23488e98bc2117a372c22d081e45f4372872521ca16ec19688b1867a203a15cc09303820ae243ac7050bdd0eee17f839a857322ec4008065008a16042e2859920c6024c0de84bd10ea189c2748c770b5601d41dd859107c20f9c39c870f10de0ae21ddc4bd117627e44008065008a16042e2859920c60eec04993d310ea189431384e90b560d9c458871710fd22c603a86f10dde0bfc0ea82fb11610eee04981bd100201940228581117617142cc906310ea189431384e900c601842d5807507c6191429685450b220bfc43f83bb05ea22c246ac4bd068122ee275809291631bc415c4883a73e0fd215cc883114e22c445982b9116f270c2458ac4916727342458b2e85730dc414082b89163271c2458ae2914f4ce44e84883a3722b2c4ed8b33170e2b945ae82810bfe0dc45f0487f93c22e342458ba290eb1fe4049486b8e4a1432434c5730dfe36f427e485b87760b5241dc6e103c11bae1f186eb081d208e317819c8a9b027c11344478ae6174420084f30c5e220c2a6884110b6111a228c4510a11203e5858b0309122c22402c3010b8d2006022809103021fe627585c68fb3145c2888a7a83b7076c3e2c1d700511e562c08935008a1d123c8c0b908b91e260c6814a8eff0a041bc88008efb088c8da474787ca062c11c410582b605a408242b985724e7436d474589264eea374cacd13862b2c2498d4c8a1f) (q (ReplayFast.packedGroup 6 0xa9c7474c2d816223a25b9c1171bf91a7650983791465101620784050d392dbe00d81e10e5d2d3e9779136968718bc8704a89806600f46f2465d9d36373c1558e8a8caf0504196453f8cba14fc32b416382ea058a539d37f1e8d29a636e811c94c306343674a5f8e5e468a26ad1a3003a13524f1c51513c50cae0a0832a928b233c8774667a11e4f7a2a6c6dd08fd14a65398b4307962dca281c5290a060a7c1f283e7134114a628183e307ce024c09182d925ba4cf40229177195e26e2281c093024e048409182f90a060e841d18529066219e42a68a3d008a4a843d482d9199611a22a6c503074614a433b83310742024c0918075216e11ac2a68cf317022dfc5138b5516ee24dc616454d81260c042e3812305b20e8c33b86790cce0cc417c8121021a4e6c5948c5718be31442a6893797022d541e68a748b6b29a42da8a4a90cf2d842d98b5e8d6333cc27745b5999a16cc5b045298a060e8c1d08093024e04848bb939b0a52010c197886714c233cc3958a388a53140c1d183a12476024c17c812322ee14a416c92db05aa154423492a08a53140c1d083a30126049c91d83010b8e0be4091810d22ee0b6496d92c5267a0474628854d18b642dc8f985290b6a1c145a78b6f078e2a222dad03f25663dca294d05b1eda3aa4187904e8a071afc04982f9024e048409193a322ee4e6c28183990d2216d402186b110ce158c2948a6106564b9c16c45b581260be409191770d8a321c36280930a060e6434882f9024e048409193a322ee0dbc49b85b5128a0b6496282d50bc61ada4a2c4e71762328a2dac35b14be25142da49378732024c17c8123274645dc64c8c630b6a453c048893706da08a406a4c8785b21c442f18c8694bf0d6c11c88b103c116d69d085ea8a07024c1c4812306de1b1427384df0a0612fc901817308d632f2281c093024e04849d1819705f2048c8bb85b514be0784281809300ce28f464784390a021012281c0930246297c9d1917719ae0be40908503008a10742a88c0305b1140e1808c5b0902140c2624cd781260be40918cd388d2334696d82d894bf22c419f45b599324e842da8a5e999f2c3c98892651331328e3ec8ca2806b07cc01a4ccd949629a42d98a6a8a9b153481b4ccb8012317c05d84930e7629822a6d02d1d4215347a94b4d969a0f245dc4cc185ae11aa0d6c1ad0c512bee2bd906094bb2bec52e83cd162d29ce5358a72997f1fc416c4cbd96aa0c0453a8b7b18b62c049198493136a2e0265dc2a126912a66392850a92d31cec4b44a058a9e45c24fbcb0d140a2c3454c837b13ed32e619592f90bd5294e01e9174926f24dc8d39395224a103a0a0c14114a532ce30285a8995f154416a4c6383aa42fa502c3831409282e505837d15f52a965868a9f0b662c2a551c5dd08b92526631923e8bbb17744a449bf937e2a942478aa2994f4ae422e4ca39612043c57c4c9fa72a124a64dc6dd0925146628c879c993309448b54c97a3a215c49674c93947a114256dca9f15b62be2647c8d119aa183c08e4a07940e27dc54e83811619322e240847f245e088c1189324990f1b8c16a4a0586f22812635c03f18d5257e1f2895e876b0ed4973832c99071a4435347418aae15442af87408d331a648d340858e0a07dc042465f95a22ad4565865f149d31f62ab85510b8531c68bb87a90e3531be7968ac2948300e45204c6b806e00ec73c4c5f98be4b6a634d30517624b6a633c1f10069318e8638a4698bf2ec472e4c5da5b6119a616c74b1859316e9a38b7a8fcf1f9c53e49ff879a2cfa1b8c37113fd0826112820898af1b742424c538e6a1212628cac316fe16cc5be497f862e25fa626c9a7270d310e18b83c1187b1ccc4fd4c3b848a4d4261cc94d0e3530de00b91488dd71d9c37543138ad60c4a0a8c2b102a130b61c091b291cf062c4734c2b82e645ca291c23f0a4502a600480a88d8700f436147958eae443a18fc6e7063d090612090c08a1f182c28744518f2a007a0eec1dd08a11aa63b286a8899b0cc42664a658c962992265c27f09951f8e2d2840e8a4b149490a47c986f21f8a291c5230f9130962e98dae8f1b0f743c646a7a5921a9a611cfc91ff6306e2e98bae9827233c5e74971801225c23f0d08d1e751efe3f087be86e3437c1b84a61a29e298256dc37d14111ffe56d87ff026d0da61b492c90ac525fe4bf826f06c92fee5508bdb15f51d563aa8b728e374b2438d4ab78b32166c277818f09b612ac3d24a53828a08e250fc37d0e1a294a18fc31f077d285695591df21790dc650f837114292ace5278ad1079a2ae2526c5171701292e5268a4a94a70df45fd8a1a949b2acc1e683c7156d292e5298a4b14992bfe18e83bc86470c8c1df41eb83d62b2a4b2c965067d2bce57f8af28e0f1c1c724455ba5b61bec2ad4c11878e2d2a4b8c5fd12e13026004871f0d7a433a603cab915ba0a045934c03816e0b525ffca5b15f20f345874707a0663d44383902497f70f1c4c446938d26103a5fcc9b309892fd63b0871497e718249c64bf189de2fb625b8ce297d705ec9004bdf847e0fd25edc37f16192f663b089910e6a1c525eac17d23612f466ff8bcba566390a5e2cbc5055a0a9c78c4bc59bfe0a847094bc18d760d025dfcbbf17823d4c1568e4a97830abc1598dfe977f3fe479c82b11c612aee55d8f391e32) (ReplayFast.packedGroup 6 0x35161518f9e9a6b0a8c711495f8af64a9c85d429ba0fa0a6c4af43b9822e2fba195c23907720caa699c56306d934c60f88ea89a5f0efc1de8d2d8e524cb2695c9e1174e12345c64d299eae4d248114d27822e3a0a432c86509a534967a89349203934865098079139930466088b629a3f1c345258d1d80f204b268dcf512566407268ac1d50a110c2e1858d149a333d7c72b82a31f61345614c896114ca132a685ce0d1eea0aac79147db8fb6367a67fd1330a0533f68d08cdf85fa335e0e0850287ab204c1ea4c13867e13146098964999f0e4c1ca85028e7f2c2c584848f13911a4e399873b0e7e1a4a666d22f20fa2aba5fbcf511d6607cc7414b738b6640f25b5c0bb076e0b5254dc16722850ace6e482b31d0d270618b89590e660efa41dc29909961b8c13f829f05320a5c4b084cb0036007441d484b855a0acc7b6483d953629241e38a9c83d7059c0f541778ba23162064c0c909d605da245c6250dd503260bb80c902ce00240bb80c903d707ac41e40c9909605dc06482ff271247848d441e994fa122c53b40c996d6270406481e896d703246fb4a6b84560ef2425c0c902ee0bfc6fb84e91095270653589c11513130438b4a6b819237dc53589c102ee0bfc0648a0d23523332535c0c905fe185c5598cfe938303245ec82ff138203240bb8a0d23524e224e0c0c902ee2ac417f82d71bee185c57e83c3149633f217ac9c105e928962b387109437148403949c182ca07aa434c94d2351212e55c8ab315d64dba064c17709d203223f0c7e118390bd60b2883c81930bd40648b008d47451c2f742f5819218940bb830102da1df43518340819311ac064862502ee0c0417a8167235a02ac9ef42f5860205dc31280c909c200243be81eb256a49bc17a46a39786166c17ac48527bd032606480e505ae0bfc17a84c10d450bd60bb80c901a6039416b82ff0c4a2ac43be82f50d471c5c5d786171436257217ac9f927a645e425a8bc308c602542cd848508bd03260bb82ff02da0d042bf82b9271205dc0b683410afe0ae416b82ff0b56185c06441eb81be033c2909142816702cc3514105820a0bd2068c0e101a214820bbc1eb09ce05dc17f8c4c8a3318a430186050a3105de0bb81eb05fe47c430b8cfd17b237dc55947e1938a2fda0bbc17709ce07aa0bbc17715861f840bb8a9e8fc30bfc62681eb02ee0bfc3b68539044608842358463016247c430b80e327621f8426084b7156621a23f0cbad05ae185c1a0833717861e9418e87e11496174c7e4417793820bfc5038b7302ee07ac8f88a0703d614c430b8e1b16d6482420988271052212c8598a250bde1bc452e8e3082ef07ac18086171c362dac8f8817705ae2a246888a6a96e70bfc4e08a070c2e11ac16b8a1a944b185c24c8079141127060f591f103d60bfc2988617138228948e58b7297fb4acc6fe4a2585fe185c16b93b11436342c66b49c1a76211ac17f861705ae27044868cd7143527064668a1a927f0074085814083d707ac6fb8a9f127e07ac3b38009165e18a2491c58d1245261680990190e06404247ec3b719bd17ae3b380090dd617aa0c9c193138107ae49f85bd0b761d9c18080090c4a1acc35d82fb03d60f946b386cf133a14ac118917b0bba315c23193de83d70bec17f893f0d76185c4c28aed144a0a7c04d8d2517fa34a42ba88c103d6301c41488fd021d289649f82ff130a1d9c359862500121bac2de85bb08b2103c3928cce930b24fc31280090d661bac4c282ff144a11ac1b84a25927e189418080090d661bac4c282fb1449261635d80bd130a0ce403d8640930b261460d49c58ba631624e0c107265526c64e089b1079a2712688c5d30ff5308e05a845c927f0bfc611893f1199308e68a8d111bee0bfc16b861715fa2fd455c8acb15a2043c6118705175934466888d1589de2cf417d8301144b11ac5124d118c2e0bfc2d584ef167a0b5c064ca1b15722b2c56780c91559229e4538b5c83d30c0430b81e9138506b600487610359343622a802883d334340f481171c66348470841e99b9e3a5c01981e91d15343671e81171d3507a62c78e9b03d23a5a685c8cd121a281a680c161040a00340144cff9ff238c47f88f910066345a257c4af184d33f679c8ff91fe227bc7c84cfb80f238ea67cd0cb077e0c741e18029045208ac0394cf7a00a38cc1588f3a99eb0bec594417798c205da675c6630ce613fa673c0df019e1c6a64cc5d501cd2dce5b58e1b241215d49598b730f6d31662bb8c5921751f8664c87e099af2f141c1c52907061c3260dc3391a160d020afc15f09392eae2ba8bab082d2ebe66b8a9e944b42c44d08e1080d701ac42b48699ff63fd47fb88691ff923264648278943729ac70d8c1b16d51f865d68baf0fc126267f893491e711c363868989144a0f1c50d4c2398463fc2535cf251ef20a8c70f452994d614a25b7c01d16dd33864e18ac5091a2b3266fc5e30ddd337612f938499b71db48d24433a7aa10ca66cc2590ede43da45bc8b71595335e5ed8af89997332c6e74ccd82da1a22665ce9b05623a0230ac40f0a8a185265ec1fd048132be24281072345326670d8baf16d5323e2c09152981f25341b54433967a10cc60785a306d52abe3098aae86f70dec4fe4b3786ee0e0c59b4c87822e270a557c10905e90dee556837b159d197632e8aaf0566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190437191da8e230c042e386c10d761c4269cd00325663d02635c12308d529066358a4099273bb46774c0380fa048c649846a978300c49294b7596fa27542468b749737005c00e808e821701840854b8b89ce13a41d04b318456353258ac3dd07b22c9a02fce6300be375a1b0c361053103de53b80f714a9136626c84ee954b05ec9a24a939b7e2e0a52cc581083928865848a5b15f22a4c583447b8b3e11ea4caca8116c22e6c7c58ba892df2d7c53f8b991f162e9a4a9c61f123524f626e89949243099c2c684469203064c27748fd805e2bda295c52b11fa103a474c269088d06165988a2b030a284a42dc34f11d21c3a34cc3650d3246ba385cbff22822bd2365c0531c611a4e510928286cf0abc1568e528197121c05cc0b901960d9a26dc6e3279102de05b83670bc6216a1d4c7150bc61b8c6014349949e2a042d98a7e864f15ac30f893d1ab90c7e4b7904284af09bc038802882531aec2e3411f97822962065c50508b902a600485672791022634984da810f190c193407d8196021c12b807d02ce022406c80a8819701f406c83a880fb04a4091831f02da04a406584eb0316095c1f285d5023e066408682fd00120574027834909821c5c5d78bff00f90d260dd831f8252032c12b909101ba2c02065c1290246032a03ece311fe23ff42bc807c83b7424c18f40d78e624812065c12901ae032c06e800903b61c2c0b68b0083b7076c17e812901ba24049d8893683b704a406e811f060213ac2e38d6683632c5c4a98b14825338440048129046203e407d815d02424562094ce11154a0bf418084eb02520224004808703b606c40dc84e909c2047c12b82f912420d0419b84b50cee2e2c6aa83490d9612142328c5a97171dcc2e38b8b065a353c0a287391a72142c3ec4aa5825206c427584e909c2384408f830105f20bf45528d55069212144754aa58d12171c5528d588253095c0944b97959637ec5d04a7d96ba2e1c5728a7d172e38145d14e1585423eb2708c1c10751239e2af88e697d315e45f443a9875213a412b87918602443462d43a9823e11aa16fd1951335061e0b38c0d0385047e0c38123030e048416f92a10a9e0c04510811f09c213a43c88cd50e860ea47074791830e4a842aa85510a9e0c04044808709c213a448c8cd50f22316a365c3190d95383e1808cd1821a1ba216fc187011210644dc808702420be400481db19a1062616f8aca830f383c12b811f038606240c380090d0d383e12b811f267e070e25f81c29c0b03dc291411f8382047c06c811f02ce290a57dc57b2635264e4308f730ae63dd2430c5710ada15ac7bb411f83760bf408f8301040612cc0e084eb09d212f412b819910c2037438b8aa514ba2bea430c301221a203a08fc1c1036613a425e825706020e1c9e782f91c0a383c06e82d7023e427c4c987171c2e0cfc2a988f32576218445e4e0f84ae07047028301279e0be41c384e9220244340c189611b2a4d5c70b81f70fcd38161c884e906de4ec44ae431f863e13fa6fdc5b3173d110e2b9844295f737ec81c46ad84f21ab457d47118e721c426bfc23902820ed2510c581144134e61f18d390b6a36a2510d36b08a10b7e5648513149d091e16f824693a70b7c510824313a53536118814b10393516872835d1761288616f8247144127ae01d8c58900335147a4424ba03e41047f18fd111c640fa123c24b048d0c96192880090e321c44f546a78e56353214ac2950d4d25560e889548f8b0ef462a87c48fc70a649c691250fc5344e1f28d7f0d12344a24ec1610939380e6f38ef105623aca68ecd1d0e1937ee7788f53118e40ba641c7350a192f064258e67055e381a5b5cbbf131102d605a8c56876b02dc1da49158712320a178c06905e11a5e30786968bcb17945b546e581721b92139c273122925463958950956f157455b4909872a2f023f4c57f12111b9e1ff87e886471b9c19146cb84ae1b2a488c26f1221243e139890e908b02c4422452587ba149215ec117057937e66ef81f703ea39d26f1c0e5216d37860b881610051377e76a8ff703e63a52194c0e300990c9e1948327028a44c234ac5590d2a4bba24ec27f053e1272349c72b0d25372e79c92b31fe1371612592869b8711fc240872d241936f611a8743211d0236489808c9b5f01948e0479184561e442404d2f89062ca46974dab903a1b748474da7936e29fc6d1c48d14ed0bc617882969b4315ec3dc4d419a820e6a6cbc76922d9364640e8484864b0f8c1924963805220744b14c3d862e30f41df4d01840e3402645d2db191524ae24287091255286e50d80289b1f00cc01e8ddc9b1b033c6bdc0df0051057e13f829f02bd2bd657a8af9078e296a6a0c94d10f134be240847f020e4d9a608c3311a5d27fe3a58d40915322a46088d7b13fd35fe1f083e306a135ee1d283cb115135de5af8ba7079a29fa6b9ce6f05463f026b6c2b1054a38726b4c4e70b8d359e6288d299ea62e36959901e95e70a946ef46b98d7234a252bcba7174612245c6435186a22bcc52b4d6593862b2c2478acc9ac7059c8414a6b8012112c62b8a6b22492076081881c9ac30e4c1814d5f9f3e0a8c7214d57951613ba6a9d06916f92fb65948bed26d935469598cac9a9f050431c4d4d8e5a16a243cc87907351a5e21686969a9738ac7c282a31e69352670a82a51ca5) (ReplayFast.packedGroup 6 0xc6e18d8694878f01f48e543618e661cac2658360862701f42748d5285a71d5c1bf919c858707d4087428594ea2d541e38b448437008c00a82d30e6d079e03e81b5035e32620e8c06502d70114047410b85622b0a057c57f25c9022e2e38aab019101fe017800785622f1a000cf3700fe3fb40458f8f054a163c0008e2f0f863fbc3e687791ba500067f78f37015e00dc749803b1da600fc7f28001005605ac004808b1f1e01fc7f6858f054a15c4687861f0b6e22443bb87d7000e0b6c0e891cf1fce11142148fe908da02c423082dd02161c24103895683a302bc79b803b03723b4a057c08b1f1e01fc7f6858f1e6e0a942b880af1fdd05ae0458f8f00fe3fb479b82a503a23f9c0b5827b0f9a1de46ae8fee82d705ac79b803702463a4a0e8c7991fca01f451e816b9e6e04340458f8f00fe3fb47178053050901fe0458f8f02d638bc79b82a300fe4d247f2407f897e01fa0b5c1a100ff01fc0b581d11c5e079c7f285810b3602fc03184df00d507460b5807f01aa074443993b70082119a0b5c07f1da6022c7c78f37043638bc06a887302d5086e769808b1f1e3cdc15181e71fca16045208e93022e3fbc2bb821703e63faa0f3c08b1f1e4f9c79b41d19da6022c7c78f3701aa31dc0b5cfe50afa48fc41787d502d646847ed407f81163e3c7f3805d1e6e3b4c01d8fef03ce38bc15181d11fca086c3e587d30eee1e4c416844500fe3fa408b8e9305864a7a10dcf371fde15dc18941e79da6086c7f781e71fb60cf618091a083cf3cdc2bb808b1f1e3f9c02e803b0542361c3e9882d164638bc22881e684371e6410d8fe4814b4354052421b8436080c19e8a9e8627361c769421b81163e3c79b82a308a238ba0e8c03b0afa105c41787d51b0d05ae1508d86811705ac16d82e71f8e022c7f682fb05ee3fbc1898e2f03a23a4c1018fe10ba63cdc2bb8fdb06720ab410d85f115420394505431382d6022c7f682fb05f244a42e3856501250b0e79b803108c2079e88d8fe483a305ac1738fc705b6445479b408b9e6e022c71782b1006205ac1738fc705b60bec17b87c30f963fbc3f285d305863f8430f8abd0792230a045cfef02d60bdc17c806505ce3f1c17682db04de3cdc68783131fb60abc20a808b03ce3a4c7f083390f8a20f4067824f03a2252a20acf3700824454749431382d60bdc66b41e7858a1f9444d831282d7079c7f6816b0c3e3fba0b5c1e71fda3cdc0b58e2f12ee2ca47f3416b83ce3fb479b8c031fb60abc3fd8571082a2ca47498fe702d6366a601c7fb03ce3fb479b8b291fce25dc67f8e2e92ef15c4158816b0f851fee79b81e71fda09bc0cc8b291fce0e3471791a724d2153c2ab81c112ed0e362b882b100aa2f020f3d1a300da167414c838d03ce171a3ccd2b31e6d079e11b8e2f0c2e167414c91a300da079c7498f371fde0e3401882d71f8e174c3fd873d1fc90e36363827483cf08dc71781e71fde167479b915f071a2f743e9882d0f3e3cdc2bb82371c5e00c459491a3003a004c13791171ad64ac47e38fe51fd2323c6048c5e871b3cdc8af87d3105a15dc19e84bf1ad63f920f3cf371fde15dc3cc91a3071a013c7ed82ad03cd1e667f782db05ce1e647e3438d817a0b645948fe7234600740098c031fde09bc1c683030c2e302462f8117092a3fa21c6c59d05320d84687838d07ee0fe452f80b70c4a171a604c6251b21300e03e86c714310246032808f811e01f4048478f822e445c3c793e0834303540d04953822e254a5c7c6c7017d2a764398450949303548d04a4188c2427a505ca49079a2a72065ca0b01ca036449591eb0196354a505d0a70e2d094e9d882530e2e19a4503499b8d22339c83986ce925712f438b4845925643e2319c2d70c6518d61d192270741015e02b84d18cd21c5a02bc0570b8d0826116820880af015c268448785f6468a02bc7610012039438b933320da478438a857f0a5a159c16c859b05f64b6c243805689a3266c26886070ec243cc00487170e2a08442bf8567108a166c496848689a31d8487980090e2e15fc06b91e126661c5429684d10ace166c4cd863501be211424381611039266e17d80568c6b0b649829079211d015e38b91e1266614b431a908301ca015c16c8c5f08d118d600487610e2a1c7c38b857f155618d417f899b141603245a88d790fd1282e87192590421266e38b84bd049e00243b087150e2e15fc2b3871f155618d406481bb0366452c108820d01be08ac0e787a48c6b4ec400f823705fe1d8418080cb18120e6c1d1933307ca093c0c581b72296042c11c91e10c69032e99980ca921b0c0455588c981260322065c9910ec20c0400491eb0e2e035c8f087150afe134438f85671556166c06480931ac6093c0b3820d0456032c9ef48c38aee2322388c58118e51b8e52084168c2b10cc671416f82de013228fc2450d020e0446142df973e043c5af40d5860203545c784df0b8d077e3388710832f177430a40d5824e0be411b82fd0dc60c042e386bb040631f403e917727464e6c6018a0b05aa353428f8127024201f427384df032e1b3c2b18229008603540d8899a832f0f8c0cb81d303be0b7a28fc3e306720d0448683b50a3d35361b8890d0e21282e09182d88e23282c55046e38602171c35d81210dc6235c24246e38602171c63e807d22ee048c17c93970e22)) (q (ReplayFast.packedGroup 6 0x2e045be80a191ae2642028c6c3025e08ec3fb90a3038e4274318813104da00f41fe80f50766174c3e380510f2e162415f405180a202843ba40f58d060f740bd813104da00f41fe880b101a202440188bf043a222c5eb920b01ea162430c85cd05c218024a8c2ab1a2d23c6819905d0e02416a477c8ef03ea07cc75048ef9a6240ca462c079145d226617f88a885a7092434182d28f2f1e5c462920a912f08fc23a489597d2456a324c649136d21463818f08909715cc32d9167082520fe033808e82ff0ffc0bf435f86be2582419c55108b90b962fc82e48fb70e2436747c1a1c60d02365ce311e723e443658ffd05462bea38ac5670e291e3e44788dc800b001485d478b80fa28e2195c73906551e1602291ce8dfb01a4554425386de094a371c1032795075e0eb8afe848f274c2988246876b05141da464b81aa024a30ac24d0a6227c403e8dc48c23153c53545e589d625422e7c9c11879169e0048cf88acb0d3462144d589aa44da2a0c0471a010a6e137829a8a770fa450f432b8c960caa035c59b00d514960048a248a37212c52844f78fb6291a090c54b024204fc83d8735237d125e225811c88af1da42b041fd848207f459f40b588ba02d422b444594762b22219c4dd179d0d1611d823d047e26aa19ecbc527150b166fc8ddf1d3207c476f428d970214445bc4271a3ea354a09fc28d00fa33fc8bb939b04e22cf4219861500ca04fc545936d11d509c618082fd16ae01f49c182a706fa091403a827110361ecc55281aa854f0c04456428d851a0bf4180807d27062d5c1be88ac851b01f418082fd16ae01d49c182451526467c3d9881b04e342d436d8b9e846f11a447941978c3e36c20c3cb5d091e2d7a063c37322b9016e70a8f5a805700ac307811d117500ae063860f211e08c4111822b08fe10c42cd85a7023a36f402d802a826f0d0439f411186822c02015c5570a9e157460785af2382119c2c8802b0086354c30b811102330bfc56b411196da044479d90051d2e3ffc29e9007256209ea088cb6d0dc620bc41487d52166159485e8f4511f209e202dc0c70c1e11fc216805a818f183c08e91d68177093c0c340018002225c77c40018176160409b82c50d821acc063828d1dca044405d813700023c042378f111e1612cc78391c3107e20cc2228270822302ec11b8df50b0204dc1538118800302ec11b8df50222118473e811700aa04dc63f93e10f1e1e2c76787770fae09c45238d9f0f8211b41a282db000217940cb42c5817604dc2e3428d817604dc1014181a1da146a088c0bb046e37d475e8181026e044402982718e223b220c0c0bb046e37d42c08137054604666398ec8822302ec11b8df5253e39f408b90d71d79031e9b58efc817706046fa80451e1e3c4430f80bb011e3c0409b80671226184477e40bb9e1e02ec73e8f110c3e04dc2308b7c81773c4405d8f011d7a00dc78785710c3e4ac450a827b021a0b1205dcf111e163c3c0c08df51d7a02ec15782a51dca14ec76440bb9e1e187c0c08df51d7a00dc02293271cb231143e587d30f9e3bf42e985cf0b9a1f5c42a879f10a242cc0338ecf0bde09c405d86fd005204ac2a4854109663c1c47784a5094e11b426385150a2213dc24b87eb018e044408c8ec90016149414642c5830237d475e8f0f054a36bc76441819e223c3c0c08e7d1d7a0ac43e182158f9a1de43c241819e1e060430f8f1083033c3c16b8f111d9e3af42e982b11b6104de09b8f11030237d41808617042a39f40168ebd11e209e43e987cf0f3e42cc6dc811703c617bc37882ff13623bd210ac985026e3c442e981811bea185c6d88ebc826f06046fa81371dca0ab475e4137842a3c3c0c08df5026e3b241518ebc842b06046fa82b11d79060675e82371e1e06040328ec900ce3bf410a804f0c2e3c441528571187e224444c88950eee1f5485988931b3642f42f6846d1cfa3c042e589f283030b1477e818104290b1618082c523823be2162c2c526923af2162c2371e1e3af41528cf51d91085675e8ef9046e3c3c2b88617042a0b1497b42159d7a08dc78782af067a3b9209bc13705f6085209bcf110b3a0a641ac8001068608dc6fa8ebd006215dc85d87cb0fa61fdc416813722363c1c2598ef8842b16749b88581042a171a4f1c07d1431261616b8ece912f4acc75e47858ae2187c8338c44858b0b1444b4237846e3af2162c82d247d08de06a91a11e2225b477c803f0afa105c41287e5130a3b2411b80650f0a0b6c76782c5163239f24c2ccbb1dc925b606a8a9c92af045c57b494b88721212461c6d10a2225b20c7c18f0111218628b89e28ff73f7c37f8fdc88b3478499984588e8f1d1c05e84bf01361fec26088610145151e380854690c30a7c39c83e30e620f8497e810d024603643878a4b1a86268c60047478ff60f8c1f092fd0246036406e82850e8d1fee2648617098202f425f809b014630d43e790b30ff636ec69f879923aa36da3fdc29f054a218414f858f25a9132614f827f07ca0f840d084bf099203223cccced1b6d1cde4c28ffd1fee1bfc7fd448b8d66122a29eca2d146d0c461888dfd1e863cec29e8f1686230c449a48e3309f23e4a365c6cb1f211a5669a8f7c8be30a9472c45b78c3e3d0a2b2d00d1f2a27bc79e44cb806e0a9464b42838c3e0a0a228c33709860ce220ac23b1a45) (ReplayFast.packedGroup 6 0x8d47788581053e0a942ce82bd16323bbc6f38aab1a5e1164273887f116e1bfc15680010d7a3b5215ec2351de2082477389b3053d0a9611a8ef104123b9c14f89b31dd6082477382351de23bbc779896d1bce3acc0188bbb0aee09e43e790b3212e1bfc112429f846a3bc41048ee71cee0a7c4b68de6853f3acc779915f0fa61e7c77991171d9a3acc44f800b0aee00dc9588eeb022e4c6c03a82091dce08d477885811d6600241568bbb1daa2aac38886b500c61bac3f842359d6608d46f387c30b5608d47018ef31d66187c2bb87cf0f9a42cc3bc90b91aba30fc7668ee9084e3b0211aceb304123b9c0c0829f046a3bcc1048ee71dde0a9473b84611dd6174415e80010dfe1c5c022818100120c9c77480670f0a12cc0e08d6f151e0d0458f42bd841212f477342a59d66082477381811de621cc6d78ee90be23b0214fc2a51b5e3b0211ac2091dce16ac779861f097a0004777822d8dfe03d2112c4bd0001083630f89ee84134acc75941819de60434180807d03023b9c2ba8eb3007e0bf417c82091bce08347748c05263a3bc41568bbb1daa167489b90f506b200044938ed10d3e49e2106c2091bce0be47598ef303023b9c0868b2913463b02104ceb303023b9c06a8cdf1de228fc76a419d8b024daa0c0ceb303023bc406a8de71de615dc180810d0e2213e476041818302379c022819d1de6187c1808acc833b01f417e87a90a063b041548ed483033bcc30f856b021a060473b82f9005a246c7608b291dd23014759418180ea3bcc30f85ab060203747018ad482a719c49a140d78c0e01ac6ba40c18096011c23540a383e61ebc3d087d50182054c03c88fe8137125c2259312810b251416c407b80120b5c07187c480b3021402c84bd097e0d0403d8059097e12f404287390e62089411683e1041a1c4c689407b810a01ec9428058810b035c04d808507c2028c66b8c1e8147370403d8dbb0f861f343bc829f054a163c6e94085813608d40c0807b010a028c1048c19006236dc3cc82790f9e42cc11a807b219236a2051c07b053e09a41f085030146066463a883f118e22ac6b88d990f960ffc2c98799254a1f1c3188d06810b0f8466b809b010a06745f18c1d006e0f8c1f3861f061e1f8496d8c0a836f0f3c577419d813600c414f8053054a08d41f383e104f24c6c3e6810d0ef247b461f4085813608d414f858f04d20af40ce8dad182a36043e184010ba21f2c04287c70c5e364a0cec2bd0e8e4b2c0ce8c1d25e2302a0cec2bd0e8e02140db8d9d18f2362431787c3257e067215ec0590e7208b40588a4108c2154465341b78dfe1d1c04292f11afa01fc636409b885606dc02c8cb100f632b414f858f196a09a465484b3257632942238ca10162026a0dbcc29196a01ec656829f17de32c401681b68303060403d87430e6218a211ac07b0ae24b02104c07b053e0a941518c18830306041f283e1171506de30f89568303016420d8059008a012411287911aa5035e25e805880f7035c1ee807a810b12cc02c407b80f6002406b80590b020a7c1f18743046a1cc4112822d07ce14e4104841d1aa64f7c00a8617090a423c2cd92db030211742e58085054606dc62582bd19e106de8c3829e810b082402c8581083a005411a8743044a1cc429c93df211e002411684850b36060422e85cb010a06dc6a9861701ae01ec8328c59183908261f383e301ae334a042c4bf00b101ee658807b010a06de4b68058810b08d43a18085211e035c1f383e325b630a45f78c89222e1e84452805919524c0c25e8cb4810b32c4930861700b2007c06b8c29077232a40428c9481af016439c8743046a1cc44d9807b120e423c0db80d7196232a46508c3309e6329425c8cb50e1e1bfc43f40d7836e016411a87431366423c00f807b253e0a7c1f183e1116e03941518c0101ae22a20dbc05901ba4a7a0b2c3450cca21c204dca4108c220ca03dc731044a14e202cc09b02ca01646ad8a6307ce0f8c05e82d925b6082403d8d50814706dc281407b80724acc65085d1093d01660b2809b053e016403d80a317a600fc3a38c471862312c62782d90b1e18c415d8b03185d016604d83e307ce458c96d805904134acc6584059813600e42bc8ca1192a32d42e8805882cb15e40b28c9107660f8c3a1823507ca0f9c1f0820907fa2bb403e84ed05b24b6c233866687fb05941d9829f04fe13242be83fd25e915f618088c8899308241f383e100fa24242648302841315e40b28c9107660f8c1f283e707c20b6462e8ad682cb15e464a83b307c60f941f383e10afa1b1c1d082d925b6119c1048165050915f61f283e10d8e0e6a2bcd2b3013510ae1f08cd6882715f401f82790fa620b420943fd87ce0f8406a830287bb035488043b3817a1d1c5e943af81ca11aa1abd2b714bd08261f0820905090b862ce8b4e857f048c06a8a3707160afc2b7803901aa043447c82830c7e1edc2368531027d0afe06a8f43256628da144c3af1d7d09b63ad8bde843b2ca464f41e58c9a10aa098ceb51dee3b0c52482a31bd104563cf8114825f15e45f240518c6200bc46d8d3b0ae618c40178895215a4d5437b86f3104a01444134099807a0ff431881311096104c7148a530dee1bcc412882b047607943fb888f213a428c93d817b238e1a0c405880d1012200c10e888b06ae02642e6828881eb))) (q (q (ReplayFast.packedGroup 6 0x5de00489e90b0217142cc80bf155625b443f927d033205dc38087031cd23dbc6d08fba82ef47f437f91f682ab1b1c4c740638b02018a08dc4bf0682170c4d981550d8e0dbc2d588050b8e02fc56789c31aea046c45b91f5266e2ae20aac581136605547b386c7155602fc7918f63134a0b5c797415582aa12fc00085c3005e26cc15184290fea06747da861702ed10a6151802f085241147d985d10e22185c62c4429854615dc2c080550d8e2aac7da846f1556171c2e28fbd0c2e161c2208835085105562e185811eee055480c865505463f0c3638aaa8cab055480c89b320a616045c7904b08de2b142edc93508fd05567bb84bf0002170c01781a30bb6055409984b320b1176e156802f0f5632322e1c4bf12da39c44d98e611cd60004706803b190a1c147274595893e07542ca451188ce29d2223c96d044a3a0479c81f11e8a16dc7a082110e0a2a0c5ec8a7e85132b6425242258bb63b5c2888e75051208944d98eda844b176c76b88f70bb63b5c1128edf0bb63b5c14485810a2239d4317929f1dc617442b986ff088e170c30b85e90b8a228434f8654888f0a242888e750bb63b5c2c3859d088e09a475f42899d623b84771856b0c3e144473a85db1dae1c3c2c180010e3e118476d8edf0ba21bfc2f4889d0ef20a2416b8ecb032e37940918dae85133b84771856b0c3e3afc1448c3e8e3f176c76b870f0b060d0438b8737162d1c3e2888e750bb63b5c84f85db1dae3ac47708ee30a2239d42308edb05ae3b2c0cb8de50bb63b5c2888e7508c2048c58c85af01260a2448984e9116d1446758870f1dc214446f28ee30bb63b5c02282351db217c40488ebe8e1f14446f285db12da3b5a288cee31d62045c05e915f0fa61e7c16280c48883174442688412166124422085110bd1111e2308edf088e3b6a37cc2ef2729176e9598eb0832f176c1588196834b194c0d246af8efa12fc064440f807200cc01f8dc8861f0be416e400b822e15dc6cd931b0fa6002c6c241538eba1d3c3aa40bb86de189c0a986f9119a0c3c59e840f0c9602ec064440f86021604464430f82a6189c1b7830f0df2233417d859d21f6006c9e98bc308120d0416a815f05b10c3e0a982ff140d054e312862700120dbc2dd85bd0d5e1bac0a982fb0e1e135431280090dd6189c2078a61061d1c3e1b782ff05f64bbc576415386de054a357c301012616f4313836f0e661a4435782ff05f62bb458e80c91bc61f0218ac25106291b2638f83fc894f1d5c1eb443f887e351a1f6cf9d202d0aa637f83ec84330aa479140058af618bc10c84f3115e22e442a87d5000a129a361c0f30d7b47d41d144d5853213544ce46b78ba627aa356c6c912521a4458e46ab8b1a396a342c3e5067d075e16b80e30e2e034c547802903ae4492341c00912c5199e37f8705204503460189352817700248f884ef01762a6c068909e8c332154411432d80760cb21eec3dd120917567448e7b1d5e41941968ea687bb21844f2851313cd0cb647f87d30f5a1f2c42a8bc7214a145485542b98d7627e42bf85d50cf612f4524890d096a2f0c27081bd19860ae42cc860506022e6c2608337065a493c31386190a5646341ee4665a24a0f222eac4bd149215fc35d890d037a2f0c2cc86050ec2048429683cf00ae0c045cd8ce503c20f7402085d48cb31fb4403922105c91836198866913c5135e10984ee862337dc188440589ae10120f4c1e9136d17f625e80c881fb00242fe409985b603f43064083810602621edc08307b5195e04188868ca7020c3c3464d81062232323c083110909ce13983688c8311dc14e463fa022187c807463d86b22c7231cc59b178518c60f9890b115518664c58a650535180651a837d16c5053e01d814f217517ae39186aa8bcb003498c45dd85ca440c13645d585f647722e6d1e10b521c5229ec27b0d5914be0158cd51ae911f6274822e871711f4297435f86be0e2a02dca370a7a016a2e5c5cb05420abc7df435f86be0a841578e8e8b973dcc1548f2086bf3a1c1548e7e80b301641af45b980b2195a0f3c05903cd14ae02c852a8b4b01646bf459580b21f8a2a0c0590a81101602c84048b2301645b7458f80b22a8a0a0c059028115f602c85dc8af301642dc454580b21792297c059123113d602c894e8993016435b449f80b2258223bc0590e5d050e02c8142801b0164006445980b21a12215c0590cb1103e02c86528803016432343fd80b219021f3c0590c790f9602c863887c701642ea43e180b216521eec0590b210f4e02c8b24879f01642a243c980b214ba1dcc05909e90d2602c84768277016409d429b80b2103a11cc0590471093602187a883a72a3414d40c7830a2df45aa8b2d018e289a090c0590ec21b842a2406780ce16ba06dcd6505fa2b445cb8ab91aca01f46269233069204840e9805904a201f44978ac3115a036c3c193a322ee1a12090cab9049a2b34568892f156a0f24561861f1186048456443b380b232e4011893e8167016405982d4874f091460b42958b4a0a521a2d1f1045d0c9e4338ab8845f08bc62d430f80b218942f542c7a3ee3d549a49020857b09548a591e31af60842152c059049e245a14fc25b212108d6022883e80070e9c2bb87050ba60f4c40888130fca1f44163800321750826303922f195d060602c80091de606041048ee71d66) (ReplayFast.packedGroup 6 0x27e3af834e80bb000425f805d00be08bc26e84e909ce47d41808093045e47c451390b114ea2dfc5aa8b771b8e099202fc05d097e12cc003860727b248bc242822b020e017c28790ed0a161ca486d822b0a161ccc04a80010446082c1188009000e31dc8d1871924fa1abc1b782ff1509017e003805d0c0e12146ba8c230aae15442f0805f07fa171202fc4bd00ba001c6ba8607090a308c2a892a1083a12cc000822b097e088c10593d90bc2433c479805f0aae040c118899f141a1d9c3b7927d0dfa1df47dc836f1421017604f805d1aa5027e17e805d000212cc003822f2642124c39d872d0e6a028c30584bf097a027c3ce8cd706de290c46b8a84814731dc52c8183002a142c2c7409f8e7601f4000800709de49f49c9933f22ee117202ec4dd09d2139c8fa809f00ba46ec5bf8a2716ee2d5449b868118a20a3a02ec00716ea48bc236809f09d247d40b284e709ba2df44ea91cb16fe25e45138b7716aa2b840a387530d02360c1ec847501d617e440d881710c622fc3f6864709a618b402e409f897e000410840858a1234b4283407f8e5214e2029c507184e0b72000c07f00a64684000407f897a12fc088405382460002017c3f90ee5000600384bf213e12cc2a88001005e34546138735108900be25f8001125a427c2a890ef000e1554240822f097e35e449684bd000e13a427382bd23ea01cc58089270681000625e8717213e15542a884b3097e12f494f8049000e000405890ef061e116c16e924f01fe01f417e809f090a08a4393873b0e5a01cc8be938d24fa4db434f835103621c1a000d09f0aaa12cc024800700022a3c28392b50e524c848be822e80030124029909f0ad212cc25f84bd253e001c04280011cc6028c73580f51c0d0006042807f005e00047818efb1d6e3bfc31784030b1a1f0c13385d6805f021416b80a7005e3f4c0cb904c80ff23c45c0402f8266100c0178085021601fc824410b8562099c02a90d9012e1e043e9827a814f00bc7b48f711eda3d947958f291ec2100c099862f0b1a029c135883881eb00ec31780f51cce397c3558b0281eb18bc46f84251171028e0008ddd1bde37b46f889211bd5027e84f8551000e02c422d8c53194d014e84f8569096612fc25e929f00a6078c38b809f022a415482c8f6b20ae399438182b115a1014e84f854f096612fc25e929f00a60be417e8717013e22a45598bff24760a64736409f814640ea029d09f0aaa12cc25f84bd253e012400392b501ce0b7404b8a8f0e2e014c042cb7914ea14545c04053a08e3dbc82a8f0920b639a41ff8055026600ec158877a800f12f407a84b3097e0b940298049213e15a42aa809f010a042c08a81e3000e0b7407a82e502160be45618b291cd9042e27b8052800f001c82f8001207607d408540078146001c116819f1d7607d47b7422d9be607d4734419f8c5e1c5c018819f0a7a2f1c3e5842910aa04cc1449288833f39b4158807120b62a3c47941158216001c051cf55206e393415880a2800f04547868ebb1be610a40188006822b04547b7891d1c150456099803b0842067c82d82b11cd1042e7388f7720c2000415881330841028e81a832d0301021649e8053213e153c26e8439020e006c07a85c305ca1fac7368551009212fc25984bd23ea028c07391bb22fa0b5c396811d010a22a45689035088240ea051c2550a4e14e4877822c813f03d425980531ed60b9482b84f70216399204ecb291c2d014e17284bf096603d425e8053013a416482b809f046a399204fcf6b05623dac2bd8ea7006e3c140f988ff08421f4c0078114813b02742e182e50fd603d47368ac2813b0b9425f8053096603d425e8235013e02747568ddb0562175204ec4bd01ea014c25f84c7046a0b9404f809d1be639c4099862f0c361b5a04ec0a3013a290c2ec40a38146042c78640a38c5e04cc0518caa813f41944c98ebb1eee067c7aa409d9d5e214c0004053896603d425e8eab1ede417c82a862f097e0b94784905b0266014c26384a510be1f543e183071cd233f480840538266100c7b7803704ce1fac2e18fbb1c2e39a402988ff0f96215404e8775214a3f5404f84f1260a414203fc40304ce18bc37381811c9240ac54390331a6e04cc3e185d100fe1f2c3e887c70dee1bcc42a888f0b12162c252865710c64a2426984fa8dcf237445c87d5223222ac6f7465580764bb2144d12d03320a222ecc11713a9170e950854f19a9164e30f8b7c845b1cb484740f5897a1c5c07a82e5170223c430f8b7d19ea08d41fd8ac281eb12f417280f50e2e2e0437f8705207103d617284bd0c3e03d411684bd0dfe1c1408582351c9d08b630f82e5097a08b407a87051ead08b630f822c89ef427c2a78cd509c2048c3c242e58b02166c52c85c50026137c9374215842a4c9a02ec753223e0b942ec805d0b2613dc37385b1241516fe72e823683af48bc645406380c6046e4d98581126a176c03584df017d018e0318009003e046c2c0909f136616fc1808627116e139c8e280bf0b8a2aac259822104460f3c03981d68b7f06742e384e719a223b2220c4290dfe0cb67aa832d206110a60c0870110a105de23f84df00d505562c08b71233616fa08dc4bf12da046c2c0909f1366012438b80d301ba00240aa85c7017e17142ed82ff131e27a419f8177238a2e2c11183190f49)) (q (ReplayFast.packedGroup 6 0x14ce4a6852b12e5149e1fb82628a3322cc599451381361f62287c301013a2a1c990850d96ae1f9c1e68a568a1322a49ab4145800e2dea09dc22b043e04ec0a2833e8a0f2aac89b8767063603f42b044fba622266227bc29700d20af226bc46b045d133e0b38009109e24b40e78a1a811b01140464147828e277a263c3310de912be3fc864a88ff118423f423b8ece14620fcc0df019e2452012c74b047600940fc44ad848a219423a44a98026006c148871a82970c640a544a596520822240c0090d6a1baa232c07d09d2116e6b28c81116d11662bb8f1e88ab2e941c08b5e85670acc15782ad1bb1114e1c0817b034e1e541d3923911fa2bba220c5d3175510be6b98d0a885b33bc33a9192827304e4503427184e203940b9842f02ce110421684ef11ea1b14223d0db045d10b606c80e5085e059c21684ee888330ac138c0d901ca0bfc138439da75e0e72217c4b7019e00240b384df02e61504671839e885b081c36285391aa510a63ce8cb6884b4f4c555938910d23132210cd6305fe0c4a20fc4bf067d10765d48b63167225d451a42698c0e1a0a019c03312a10166114805882ff09a40bf40b98afa02e204fc669013d034601f80d087db156430843d386aa173a1c5c3550ac90e0e39d854486e715bc33f43658b9623e21afc18b0d31076e00481da862b00243e241e7808e079a136ca07119a086618b836483b307c41af41b7889634ba0b8c3ed083a0abc10c41618706292a08ec3011175026e00492610896026c20c84628137112c0ec84ad1b56106c071846480bf4ec4003805f0896125c04d88430e6a183c254850d19aa03740c1405f8602001c298813f14ae145c3f381731489001e0db800700fa05c4370811505fa2d5402f837323962c0418a8b2c80bf001c1808531036e05c40b08a7505fa2d545be8115045e09b440d8863160226d433b8493083e04740a6805f093612a42678b7680bf017c262411d836e14c4117800702e2058408a830114ea0bf45aa8b01136a047422a84930cee2df4136881b0f6625ec8508b77095210bc02f816309890c564da895a82e305845268a7482c3001c4bd8531045e03fc0db81d5062a11540b884930e6a12bc06c816082e314c411781b7000e03fc18a897b02e10c568478735233105c612881d5001a08bc22a8de101b2318a0b0c25108b22162003c1b70a6208bc6a980070dc2181c90790cf08a60024675812107fd001e298822f1aa600240db85330a6a2e0428b8a75000e2ddc0b08171083e0bfc1b78b5507ea206c3d988630f762cb418a838716010c561b78a272162467a0b8c22f0012354c30384850dc6041c6f0892c82c308bc0048d53000e181c02e816102e20a3418a4171845e00246a9800700ba058430383150a9e0024003805d02c207543f58431019205c40ec838b186d05c60ea90ed02e2010410841719a1a36aa0b0c60702c205c440e8d9108920a3421884551bc10c564968484851b33543f580c8800f075430383470952312428487330e5211543508de1085a1c945b380070a0106de1468b790a6214cc2898a75036e354c117876100ae436a0dbc22f01fe045421081b704a70bf45aa41b780fa09440db83d320e21c2436f84d7085e0c520dbc07d04a605e40db814d1af110864bd908f09021cb439a859f0c1633ac389441d942e3dd220bc07d01960bf48aa8b510e2d103e21e80bd08d1100e9eb8a9e88030ee404743ff962626421e7c4e700bf017c1174353845e124c6a943498bbe178c1a4434f8ed224e2196c0d511750cae2078c9d1c0200b4742430f892604fa01cc0391b9e38fc16b8e1f1c6615d430b90b9114620b491f8dfc807303247198617017a33d471f8e3504120d4c71b803908d6425201cce1f0072344471f4307a3464d9c31442e58d221c6a162cd531aea4f7a15ecb29271a12120c7c33f1a81007e67e82bd11760af48eb82bd0126063c16282bd1b5e12f438b801f24c228348d4887f27121cda162c2bd031e1dc40498cd924c10af6091818f057a137446884e70ee201f425f801f008a45f439587a9058a111c7fd8ff91d2a3fcc2f88f90858b31c446642bd827e063e0c7841900b90aa61808c80831f12cc022841d055211342278009046a1d140c7873b0e5a181c15e84e922fa024a15ec96d008a023c032826b1aca1e2c66f869285530114147c913011d0a2609f926084f71184384426b99fa2aea116c4bf0301082e19583c883630ae4094419f8b3645ea0cbc2ad178a0dbc5df8bcb032e12f4727819f1ba2018c23087171c8e34bc7268e490dfe2c6c23793d51c89067e726857b22be1f443e7888f21660aa472441979c9a39241b784bd1c9e1c5c37f898f162d0566108915114e9051e9168ba482731b3c57641338c2a460c537411580fa289a088c4ed24c1042e016856b12a503c62a4895e815f1f6c0c881ed0d0e4cfa036c5f301e21674036829d0216139c057836323460be417d833b0e7d042e03691a305f6171a081c581155503c62bf806d0d7603c2057c59d00da468c17d80af0b3a01b414e83630686040c12681390be608c4110826f022a12fc18f8111096e042a08ac0471b1a0ce42004111881e327479d410b82163cec79f8f31135e105a085d0bb25661f2c7ec81592001040e2ce8d0481eb00fc6c7403b807a00ec89e40a78a060b12051d125079d) (q (ReplayFast.packedGroup 6 0xf7210bd0370c2e3d4c7258031138a3f2a0cbd0371c963d4c0cb8ea105ae3f2c30b80311389065e17f82fb1ea640dc2bb8afd0c2e392c01880bd022e0b6450a902d0fe222c40cb8ff9042e4d5c31e83590ece0bc41f383a0842f02f47a990370aee085a0cbd0371ea615dc05e8197042f104c91b8216818b031475080dd018a3a840008d28818b3d4c81b80bd021a10e40c0915f0fa61e7c47780c4887312fc694442585ae3f2a209cea11ea640dc25f8413203d10567a98f551d063d2c21f8f4c86e73d4c1b98f4887ff264402b912087b70f6c6b1802087b70f6c010816704210f6e1348295045d0d7e02b89f916a50a5602082a884fb0bfc0e342698602475a119c301046504de635809309d204da044c27d01121f442a4878e847b106407e421989ba2e4a05bc4e91461016602c80b7047107f60e3931683db31342748c4d00fa071c00b818713a1071e5d78c4d0c2e0024180938906de005c4b581c7084a15fc0f683ff16ba229c10c84a523521ccc867933103fa2d8a0f6c4e90a9e160418088a7245e0a3467a8b3c838f0c0400b8c4d27122ebc38e800906de28348d481c719b60a4c453848316aa113490384fe838f28344ac8b3f060227440c5836f15ba06b40758b630da607b454d88a914da08f40e383db10ee09042748b5c83db28348d489590602339458c91a70aae476a0b4c2090b8d005e9c4836f07fe313403e8009175e10541af85c90c0e2dfc00b8013003a0d1c08393bb1b2211243f5844d10d21064064401780fa17243038169002e008c5cd815b03da0c6414a877d215e252a0b4c07d0b92181c134816909c210e4242877d2382010423544398fd610e42d191a886bf0ffc626807d082a4e245d7836f06fe22dc56184e106be35543f580c9235202fc506435f84322ad43038009245e331c242822b020e2ed43be835f276221bc1828ad11926293a10cc18b12b249c410c8a0d08531fac1044415828e0dfc6b243ff89d2313211ec23d049229b21bbc0eb01da2b8a153c4dd17290a2600e84df087103362738289054e0334180800907fe21fa066c22f24c2295c3af866908c611ac066885a8513139c117837705120ec4930854b0fcd0dde273830103d2139c1d7822e854f139c153867103dd0a9e26f84e709d60ddc30b926105fa0a9c514861724c2078c3788b5719de48cc40f8b87172205f417c84d314fa2b9415d88cf082a2d1a153c61724c228a42148b5706fa0a9a214c61711f50dde27384eb0af60dbc2149383173e0904440882119de2d7c34588ad06ee2cd22bdc4eb09ce137c2bd85890a2e162c93082fd05bd162e273830105fe229a2c4c4e7173e2d74214839303dd15ee9a78cef2466206c5178b9f17221ecc180919f13b601e445b4575936e27444f0842d13b111662bd84588adf48bc27b456d93a2270c1be89ac83fb259c0fe8a6c81131c040444565854238722aec0450801150e1808d688a832b048f48ab288831c04220453d800e2afa296c07d0a064dda295c4c509be2f3a285c52b067d134e03e8301145e2d745728b9f170e1e6c85a44cf863e015c5b644cd80fa44fa240c461000104961858359271a14f4314812506050c2e1ac83f707f20c2a208c0e500010fbe1f7881b117e1e521f6c3b706710ace3b3848121b504861598cca816b1b1c17f91350ee202d409042b9a72e0ff20bfc0d1217504a69be8a72816b0e5c05a83931b164f4489a82ff02fe0ae461084b71aca015c38b82ff226a04a434f85131a7239441568f711eb22d0c7b442b9816a0e4c17f91351b16354a0d8d16f256638320bfc0b507260bfc89a8d8b025211ac6a940b58d8e0bf417f80b482530bfc36391f5097e0bf4090c057026d02d63b8873e802b006c00a808e814b00c4052408b8e820a12044c5770a85021617f850280ff08ac111807f0a1500ee01d8eb480af12f402b8cc1011212d426084bd0362015c35d857f0c722f0c2e3808b1556133404291f509d2471411087e8810b11ac23180b1010a038493384cf156d02169e985c7010a1664235846301620f241f6845f249e2262042c08515d63492044c057097a13040d886bb0afe1bc433b83af1786171c0458aab0b32165c30b81210ec20bfc29686c315ea0604163803b0d463d24721901d1f3e0a8c0c44085830247dc01d8bd110024acc20885751e4e3ccc78c8f4f1e9620942e9863b02fd015e35d8805010a2f0c35d93d30982084405a812921f212d468a808900ae2812044c57f1786157431c86bb27a613046bc84b5011219dc15c84ef23e2171a15cc5990c8a19942e34129978615742ac86390afe315c05ac4c1125902165e185970d76166431c80b5096a2814094854106de133404293d90d4213bc7ae8a84810b1aec9e98085212a43e416c408582520ae42608639010a056416284e92161021605a81290a82189c16b822f0d762f0c50284b51822021405140b58d76171c33b86bb178615749e985590c7215fc31381210a8202d42694541978616742a0455585fe472a05dc691226d01b62ce8d05017601b22a2c685073512c627084b08a830ae42fe44d38bb61b0c1174055895a467c02a84d2882f1c5c3348416804f03ac01344d38ea20f6494584d30a3e1a042b692f70b1a194444887790eee1f1c36688930bf61932279c42d23ca13cc42e453d86b20c2a29aca910741) (ReplayFast.packedGroup 6 0x58c28540afa6ae0dbc53a81f7271d02a60188301040500c604b80a900ae00c42a785570012019499f859d181e306c2cd931f06820b641678162815300c4054830100ca37dc566854f0aae002499f8c0f05fa060c92a84cd20d64ec455940a985b200c42ab854f00ca0be499f81830602043418685a1015e097c3748065267e060c17c80310a9e155c16c80af04be1684186849324aa2efc17e830101521432057c0b312fe127a054c06502420aec17c82fd127646ec07b830116ae1f9c26981f7021d00c6018806500120354057809705fa060c16c80c70152064c27f85e30215064e337898e8217002427f82d10bbe10ac60d40a9860201946fb8acd00fa133c53880a909fe1d041b840c785b200c4032800901aa02bc04b82f905fa060c02b8c1b07da0b4416784ff0346042c2c08341029a019403e83010012058c26b819307fa11ec23480c68347019416c82cf0682002499f931f02c5042e032830126ee0ae206ac03100ca0be417e933f03064954180810d061a1bf414c90fb15d20d3400d82d905e6075c8e685610cd61b04374850d177d00c604b806505f2060c004803105a213fc06a82990cf2102206ac2fd00ca4cfc03e830104da03542e38df681ab15a41808acd100a02a42c1898e8153035408593490b6d00c616c806505f20bf499f818324aa4b6c0188551016641e416a825f003643ec40280a91bee2cf41b5873b211e10ec707403180ca0be416c92db012e0bf40c192550602002427f85c10bbe02a4018830d0dfa2ba47078137177d00c61a183010b82019499f818324aa01f40868df706d62b3439581a5038a05840cb861f1c9a3d547d480310345071633b8524834b0c04566906b23c2292a054c06500fa0c0414c88cd1bee2b3409b906a812f019417c82fd0306495403e83010ab2154c37d809706360a6405488cd0b8237dc56682d920d604fe96d813788d20a12054c55900ca0be404b831b03061bec2a9855f24aa002433083390152102c54c806505f20bf499f807d05b202cc96d825f08d208dc1b883cf1a71025e03281830df6154c2af855905f20bf499f925500fa043400482d901664b6c16a825f10d611a404b801b21f6247c4a08237050a3a7c7a882272069048e9d382de8217019474b8e331f26042c80240d580ca401c80a8f9b1c7e0aac06a40f780fa313206ac065021a38fc5e68f9a814f01f417e91ca80cb03dc03e913319be077c06a8075060204fc0328acd13fa2ae43ad824507ea206c3d980a7074e2ab2053c1371586019603e80d503be337c89980f7027e01d418081a5038a029c13f806526ca048c6288b7f144e2d543ab82451105029e03e80d503be337c89980f7027e029c15f41c5834a01f406a81df19be44cc07b813f05f20c0493484e706f5069666f80a700fa03540ef913301ee04fc17c813724d20afa09bc0a705f2337c0ef8301034a1cec9ca9063008604da0d2c0f7014e337c0ef80d500fa0c040918137008609346388b3d0e561e2a09fcc4d069e44fa091c92908ad03de03e8cdf03be0354091879d061e480c07b913306822b6a091c0f700fa44cc62640f7814e337c09181df01aa03dc3ce830f084a049e2358ac281ef337c17c813f043a01f42778b3d0246029c06a830108d60dea053c07d19be049c0ef80d5046a157411480a7061e1cec3ce927c814f0174093807d0aba08a40e28cdf046a147489982f90246035418089470a72072c3a4872b09260dac46684bf09ba06141e38b15014e27f45188a331406284c51582830efd029e03a8245034a420c05380f6878f0c9c6038f9883bf048c1ee841300fa44cc0ef83c687bb0f742098ac300fa289c899807506022df45aa8da5048a206c3d9919f09be2dda212c30d057d104e25e846a87bb12f4235807d2266193c1808ac3144e2df45bf8c3b16a90dee4d08c511f3107961bd8b370d39072e093872d0a71068e3d88d08805b12fc0c0802d1d0600042308f4d1ea23d5400f8dff097a3d5c2b981a3032e16042598f4f03ca1714081858711d23c620d1c02d1d0600047a884bf030212f47ab8f550dfe15cc2308f4d0ba2187c2f484b3113618647a7402d9eaa068c0cb80bd003e37fc0858f1903963d3401682d88397068c0cb801f1bfe042c78c861f017a349c24a8f4b27aa11b40e541a380ae3d5c25f8181017a007c6ff8f551a4e3d441088bf70e2e1bfc4de830100fa27d410181a31e71079602b8f570d3e1b1c4708f38805b0b9c74192db1a4e00b42138f4a805b187c2b585ab005a01d48888bbf03ca3974236892483cb3d449278bb1098e07947ab8443030109e613c81970ad633246128825105e20a43bb87d521661f0c79384271e9647bc2369095217a3d3213cc40d17a1085e13891f8818b33f406241979ea6031400f8b8c818b40dc7258197042e4d5c1ee84811ea615dc10b93571c9600c413c87cb1062031456683dd1f4e40b4209848d259a1092209c4f91ea50f767a9800b1d41085e7a98e4b00620f740c082171d42045c819857714021e7c95742179ea6065c2bb8e4b00620b5c7e590bb0f961f944188217259a120481643dd897e065a10bc481205a22d423782db1652409a0cbcf530aee392c250901e818b3d4c81b857715fa392c0188197042e0bec81b8617018a0b5c7508117142a40b43f88c5f219a2ec48198bf5080e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4205bc543016e2b0c0328ae901f203ec0748183267e4ddc8dd80b704be01f408684dd22fa232c21a872b0d4e0dac188892f030a12cc20c868d1532031a05bc065060235a46fb40af9bee015c0578e410aca3832057d37f0251024e0328092807f02ec17040359bfe2f2c01f80571c9e02bc25f818111561f4c01a8e48815f393401f80571c9e00042bb84611c92391c37f80af212d00fe0cb803f016e393430f82d71ba239248af87cf216613f40fd40b79c9a390c0cb820d1c26187c01f82d708d609e201fc1971c4202dc721803f1c9a187c68840b79c9a38840cb861f016e130435b8180816f065c710861f1c9e15c42e985ed015f22943ea88ab0459022e1fb808a81370b6402cc2e706c20c0c1c283f707f20bc49c68058806b00d46e8407f8e2e015c5ec4077a7a605a422f405f83160f6c54d405588c630b423540259d4615ac74182d90f720e3474684271d39006604d8a7f00aa2e7c4c1898700322d2403f8cbd174d0066585809b14fe01dc02a8b9f06aa2cd40578ba700320e4c1c88ba5004a28c200cc07705ee2b9c17e89dd01d62c2c1aa8b35015e2e9c05b801900aa026c9d390f70ed62b345d283791fee017c0498cfb146102de1ef80191732026c53f8055173e01dc12e825913ba28c4075817b1b6502be33b86a88137026c5be40a980ca152a04dd08302e62c2a03bc07700aa354c00c807f013602f4072896e813701fc04d90b71615026e00c8b99174e2d7c53f842d087a11a203fd3b1161501de00c805516be01dc03e8a31159a0df4091407780ca0154004854b04a203643c8405f94fe2e9c1e58b4916160d5459a8055173e00645cc80a9174a13843c68b9280ab017c5d3876322fa27742738ba500aa29fc8fa8b5f00be13a40fe8897103622fc43187b3102e28c411f8019173207245b483d909ba2e4c0be851f095a467c13b928b0ca601dc076883680bf47d45af805500fe02da02ac00900aa2774032854b16f901562738ba523ea2d7c2748a3103fa47ac5d38983130e08641228475103622fc43187b31042467c03c805480332df402f801901362e9a00cc01900bd026e274809b015e2d7c03f8a30815f47d402f409b80be0394674405f80be026c5cf405f93ba0bf45af80af174e46ec02f40c58896320c24b40af93ba01f4518820f00fd017e5cf86e105fa2d7c109801705be017c585409b821a026c5f340a9872e35da03fc2450ea21bc41f48d7707e6207c43e8a7f015e29fc03f8f8b07d21bc44b782450ea235dc1f98817100e206c45f880310c61ecc4108983130e13745c984e7174a11541328055248a01e424d8453249e1ffc6818b4880ff09143a886f107d235dc1f9881f102a29fc05e807f1732464c21e846916f901fe06280bd048a1d4437883e91aee0fcc5be80a9171201fc4ee811701aa139c5d240d58de20fa46bb8265043101fe2788531102e1fb440f88471036218c086806515d2337409a849901d201fc5738ba51092126c2ff8c410c6e1ddc4189245198a437423c40c5848a1d4437883e91aee0fcc40f887d14fe02be1208b9e815302a412287510de20fa46bb83f3103e1ef453f896f14762e7c28b81ff23122d22054c46d048a1d4437883e91aee0fcc40f881514fe02a45cf8491147621245cc88312326489427940a9848a1d4437883e91aee0fcc40f887d048229fa04bcb2915162fb2045c385093d00c6032818324aa01f418082fd05f2025c018836f05b2022c18680a9015e153c2a886fd053243ec5ee8ae906b2006c16a86350dda0f0439a848518be16fc235851116ca346c1e686a5177102be186800919360b641809089061a0bf463980af08d60d4c14291d9126d02be0328301032e066c2358592815300c403282f901160c3416c82bb06de025c17e818324aa0c0400480a92762326c0578a5716ae1f9c91984d2815f097c5d9849e8153022c01882d900ca0be417e818324aa153c2a885810dfa0a6487d8ae906b2006c16a9207244e1bb46348ac311e6143a045c03105b2025c03282f905fa060c92a80a9015e035406280ff1b2a4d5c045810b083229d40fb8e16821701949ab83010012156c4a08a690a19022e16c8065030649540048a7109fe0b4404540ff8d8e0352062c0d505b20024062834909fe160409340c586022b3406a869f01fe031430f8f551f52132c75140ff85fa01940c1925500122b0416884ff14e2106456140d585b2019417c82fd267e060c92a807d06020e841c592db100a03545668acf026e019408680c50c3e16c47268f5509f23ea206ac065030601f499f83a10716495409b9356815f0b6403282f905fa4cfc0c1925500fa0354057935709ce0e841c5813e81ab097c03e83010d8e0e84160838b016502be0328ae901f614b499f818324aa01f4086843709ce0e841c592db015e46ec52580c5082a39346029028815f0c04566861f032e46ec52540a980620b6404b806505f20bf499f807d0012153c2ab80a9015e097c05984e70a69031e55c8a4f15a2148c56440af815e2b0c18080af159a161c2ab854f05b2019417c82fd267e060c92a807d0012035429a80c70d3e031430f8e4d02a23d52057c2d900ca0be417e933f030649546ca9357015e031c06ad2db08d1031e2ab854f00fa0c040048535059e1afc26d850d0d8a1afc347854f01fe1b742428431092e) (ReplayFast.packedGroup 6 0x1c425b807f034212fc02b8299165243ec1a18bf106b2006c09b91f508c601dc278924f0072072c68d806d0136408c9598f5681371fec37f87ff206101b651a805595a201e406e4039915200d2008c071034212fc064859d00221acc2de8039008e01b417d84e7007e1294239822f0a0e04fc02a406d808e1674103820500da19041f1847704e500e600881a1097e0324273893308d608241174011834212fc03880570c2e004423581a30aaa0cac71f8e411c66026c71d4011834212fc0648071093a00e400884868073068425f80c90b3a0bfc24e807f00e2015c17d82990812049c0e581610071049e6268dca820347142774071834212fc0dd81af036a03242ce81271a5e08242528109051a01c483e81010d3642bc116820a824f049c25f84e909ad049e0b6816703ce034c0d084bf03760324274812700e208240f7424985de043203ec24900f903d61c282f7052d03469998264807703d4068803a81371bfc351400b8016026a02cc00b00b1085e005821685bf002c2ba41e9801607a216ec00b27850446005811085a3002c43f418f801615b2004c009031d0b3e0048954828f002c0a342c58016144a160c00b080508ee004823a857f002c28c42b9801214ca046c00b01190aae0058526854b002c22d428b8012286a141c00b058909e600585c88267002c09940538016014a13bc0090d9109be0048d8c84db002426a4265801217320f5c00903d5098e00482a484bf002c1d941658016059212ec00b114d094e004871484a300244b9424d80161922123c009091509060058d60847f002c6434237801618ca116c009176908a60048d32844f002c5cd421d8016091a10cc0091661084e0058d1c841f0024547420d80161cfa0ffc00b1aa507f60048d9083f7002c6d341df801634aa0ebc0091039074e0058d20839b002c6b241cb8016347a0e4c00905e907160048cea834b00242a641a3801642c20cec00b165504b6005812c8337002c6704193801626fa0c4c0091871060e004896882f700245974169801227a20b1c0090dd5057600488e482a3002c8d6414b8016460a0a2c00b05b904fe00487248273002c9dd413780164ad209ac00b18c104a60059260824f00240ae41238012159a090c0090ac50456004852081cf002c073410d80160c0a085c00b04c503fe00589ca81f7002c4e44029801200a207cc00b139d03de00484fe81db002c4e840dd8016278206dc00b1385036600589ac818b002c4e640b78016275a054c00b138d025600589da80fb002c4dd4065801626da018c035032e0ac4016400b80160c0400c400b812a00c400582fd00ca01f427380dd15d24cfc0c1846b07420e8c00480fb01f212fc259841b029600a204ac03100160dbc03e82530eb6025430f8a2709ce42d45bf881b117e13749458b76813f128c45440958062094c273800b16fe0dbc03e8a27216a206c45f8245012a17ac311409589ce0c04628403180160bf41b7807d060202549c18b57048a1d6c9a5881f10fa00c424480a914ae105c53b80b7170626a41458b85013e2a5205bc3010152295c00584df2762278a054c30100160bf45ab83b1045e0dbc054923314ed025605b8031812a00c458440b785fa02dc57c8065012a060c42c80b70016278c06d807d05fa0e64004933f06de1b6c40b880701b229d40628a830ebe463c53d866908d6136c46b84690832299c249844d03a607341828972818b019442c800b06de060c37880c50fb2043a06cc00b06de019404a818310b202dc4f180db2466036206dc00b05fa2ffc3858af50c1a136a06ccb0f00160dbc17e806510b2060c580918f144102de04a8030814f106c1944095812a002c17e836f01ba02da04ac0dd16f5002e17e80a70016037404a80bb96f602de003938e812b2d5408a837d1585002e05380650012002c12880a90f21002e05b83010032002c2e380bb0c7e01940c1933f01b20c042e380a700ca01f48f0927d09660c3404a8df7031103660539181028902ee00583010b8e0194053803117fe2efc06d8196801702dc03280a7021a02ec18680d900622ffc365833d006a3ce474a864f1572293c5688aeb00160f1206cc0bb01b203a69d88a9e81b319a426f8065061a0c046fb8c7d033a49bc2cd80d9013e11ac00d845d277102ee05380bb0cd2036424993b111d5036639a93c881ab44dc35640bb814e02dc05d82f90602036489b84f714ae033406a8671131d0366032803117fe0cf454f40bb816e019417c933f0d2202ec69e80570e2d02ee13a83050d9e02ec1a68b0f01ab01f45ff80a713e20c0400c874d15f20fd440f887d1612029c180886d048214f43ec81b70fcd02ee13f807d014e27c41808019115203545aa8b5d14da2d8c59f8b57036e1d6405d8b5b10ee26a206ac27f0602029c00c875b07ea207c40b887d100e03541808b4b14ae07345c081b71739035618080a7003202ec5a3824114cd02ee40386d31a06196452a40b780fa00c456d40a789ce0c042e38019014e01f417e8c4d20d6036406e91bb126d029e17c82fd014e139c13f826f00ca0c0457480e901ee006405b8ac315722a5c2ee80a9149d02de0188b0100620be4053825f00ca060c1ab82fd237609bc0548bff177d029e032807d016e0bf405380dd267e00c409c40a789ce029a05bc543016e019408680dd0002)) (q (ReplayFast.packedGroup 6 0x1db420386290c0a027c01384370026006c03782ff0066138c1f0403387420e8c44482290662161407e4027801a027c00e876d0c5217d407f8cdb05ae47c457e836f00fe0bfc07180271152169c5ff402785fe185c0288035032e009c491803306e625dc80d409f803a1db431485f501fe336c16b91f115fa0dbc03f861704fe04941df82ff115200d40cb809f004f036c54b8be11571007600e80ff15fa003401e82ff05f6009c02983a1012e13ba029c76707122c72013c3a30ece436c066401d81fe2bf401e801d050e181c86d8cb70ede0e841d184ef240e065434b888901ee113416b81b4803b03fc01e807f003a181c86d80ab196e1dbc1d083a309de0d1c679898d26ae0c6445480e100510076072807f05a207a417f872104b9003620884bf097a03fc00082ff007a0074006876d0c52012406b80d30242249c48f823c803b139c006c00101a60bfc06b804905ae2bf40a280ff007a01fc013801d02d606840068053097606e41c4835100622a7a0dcc4b9124e1424143400d803a0aac0908afd141a16440f0800d196606e448f841912e106e634f838906a200c448187068343012406b800101a6048417f82d715fa283407f803d06460efc1ac89fb047a32da0b5c1d70891009e00082ff01ae00f407f816b0c0e11fc65b8027074505ae0008afd01ae012416b80d300520c8417f807f050e0456454803081af2bf407f803d00fe0bfc17d83a10ece436c58e84e7050e0fec16840818fe6020201ec4e901fe0bfc03f805f007a0dbc4ae403d8c2e00f416b8035032e027e1588f55005b00b47938c251e9100f603f80ff05fe017c4548afd00fa00f41c3839506de02f48dc809f05f60b5c4ca87d9077e0c1429b810f10f62c9c6038818813700d41588196807b03fc02f82ff00fe2ffc07f82ff01ae06ec08a8181153e065c01a935705622f247aa8f57013600f479940d781fe0bfc03f8767071e13b465b90db17e6017c5ff80d6822b03fc0dd80ff097a00ec02f82ff00fe2ffc54f861705ae00d40cb82b11eaa3d246888f2681ff03fc0b5805700221acc0dc81150682058c2de876705f6068208ac16b022a015c064811b00c607ba0dcc62502d708ec07f411589ce03fe13e80ff000a185c5d68115063e1cdc2f788a3114a20b43ea88c12012446479d4115898203fc16b811500ae2dac07f82d7022a015c00282ff00fe05ac0dc80e5034506e603f82ff000a0b5c07f811500ae05ac1128ab3049a07d428d416b82d613a4559809f0fb2146a08ac03b0c2e2eb408a8f471e763c942208f38822b185c959900901123fc207fc481022a001403f84bf097a1cdc1a080fe822b012403f800109d2034c08a81c3044611240b8c2d1097a1cda0b5ca9b019e037c08a40ff941e03fc03c8aa6829f14f41f88bb681cf02c4073412f821a0b9c07282d88123024c002400f83e231ec007814e80430014010803900ae192c2578ff122120bfc1ed871717fd00e6002802100724014803861f003100e68028f3b04d2401c01c805b054a010410a8e9680732c6474b8039163211aa01cc6f90c521dbc0488043044a0f6c1348a7503e64e3a010c00503ce00840b8896d00723d0c02e84611d36403c31884bf044900e6022896d0c3e08d404981d102d606e40de83b9044a04bc00c826907b60aa4152803903d105c625e896d202e187c25e804512da00640e8826902e20a92010c09309d200840228205851e04a2010c4bd12da09a401080a109c214bc39b82d083cf00144b68045012607441b28464800b08147208bfd1c6638fc0f38e371c7600d46fe8655044a001425d8e38840b38fc0f38e371c7600d410282250caa37f2102cbfd098638ca0f3c1e7044a2ff425f8e3283cf38ec5fe8e331c7e00d438281e71c7a015c38b820508c2018c58b4205806a38fc38b8e3b029a08441a087a683cf00d471d8bfd1c6638fc30f805d08c2373c43a88a50faa11c46fe41d98ee2075617f81fe839f0ac47d641b58c16179a0d8d1c50b8d06be02e80c880a309ac9ab403d807a014200bc3e9002d05be06f816e8353181c159412f84f6051201ec03d025d06862ce826c810715cc0414187880a0a6a0c1c34d07a505d602f820282e713a402f81cc8297358c02f831282671c0468c40d7a6ae0a1a02fc16709d204cc108884f125a052c02f838f01ae420c06f822f05f6181c0e78a0d03fa112459488e720e1035e0ea807f27a627e437783c90d3607bc06b908320e1052e0a586c70ece059c2749083088d052e17d82ff073604cc42781cf02ce084403f892d09d2420c117829515860af41af8e1707f6001c5dc413382ce093c90e40a782ea029a03ec14b0c2a01f4099416185260432096cccd0251049e0c380ec820341f42b7409b805a3d2203bc37507dd01c69b6913680bf0e1c02f403983b22aea013ca0d0c0e02ac024802902420c6467a836c80130cfc00483bb10f211340c1401185fe004425f81a1004e0cac0388057063e23d419784b702e611ac0d18a75006a394414281f7074a37346e48b211ba9009e17f801105f600e41388071096e01fc05e86c727a60dbc0d084bf029a015c47a83a102ca0cbc1a18cf30202087c110838b04a201dc01a870d0a5204b452581a9094e1ed472881b10f461c0c0138ade80ef072c0368d1b049a1ae428a809a80730044363859d04e2) (ReplayFast.packedGroup 6 0xffc1128bff1ff63a547fe80831fad00a630380130192001405f82c10d5e1212009c2ff002632dc014801b050e00f400d801302f6181430184d1199e1cd4304805302ba00a473682d100a20106380803f9a1635b4217403d805200ce00d81ee8027189401482770d660ff40b1801300361b1c004832d019216f425f85bb027e1acc02b8767000e00cc4a1857d08d100ce19d81ee80270ff42de85bb00521d9c01982fb00120c1c4888013137100ce2dd85bd07fa04fc35981630d8e09dc019894305f600fa019c6b30ece001c004857d08cd00a63b390db0d8e00243b3800721b60cb42de85bb0c0e09dc1fe8247027e00a423380c9089a08240808943033e09d2014c4b30ece001c86d805700120cb42de85bb0c0e09dc00883fd048e04fc27584690836137c226844f0852250c1728219090a0a241f2833b15da009e16080048037139c3b6801b21b6007405f93d8803b001c004846a803713a426e91f509ce313400d885701264f4c2d5800723e201fc3b6800908d611a402b801102061cf4259841908364714302821f0442088c039801d03ba493c01488a9007a062439b841c803b166421e8c4d01264f4c22f80a305be086c57889fb06ee00140c28117004e031a00dc4e7000e47c403f876d00122bf466d862923ea13a426e846b08d2024c2598419238a10f400e80fd0442006c90d8307123e2224466800505be061408981170cba031a013c0791301007657e876d133e48d48e24007803a13a401982ff16aa0dbc5bd8007021d007617f804d004e29d402081a323d609543b68a27003a00cc1b7800916aa09141a583f507ae206c0a687b322d606ac0bc862919b64c9416c404d89ce010617f81a3003a00cc020804d07450106019804116aa140c0138a75003a2bf40d692d700ba2d3401a405d803a06b401980410712140c5aa8a2706de00240a983d7029a0562020c03316aa08740138a75144e0dbc00483a109a201043ae83d7029a0842020cb3b17d62ee2013c027006601041c482ff17160074026c767088d01060d1803306de0bfc5aa81e3004e010451383ab02fa137c588404189a22972013c2ff0346078c01983a319ae00740d6893700690076008804100ba13a40138009008247c4288801d0012068c8a840418022017400e86250066009c004804d050608bc035844902d608ac270817709560bfc01ec3a10f120e8a019c01d05fe00cc013803d1a5e11f2013c01d008206bc67a80630412009a031c05d004e436c0208027003a032467a84070c0e00243b3876f0ec2121411581c7000a068c8c58a848083009c020836f05fe101c05d4041804e002402081a9197d010602e8627004e018c020805f05fe01f45aa93d300ae16ac1b78607002201c433e8a2300de053c1c38a5c80e30a6c05c83e70a02308a037c0110b320e0a031c4e900830bfc36383a3004e002416c87f1260a06a437683a0807b00740d74033834631bc0024027a12a003200eccfd023a09a41ed801d008600cc08c81d916aa2fec01e853d004d00f64be828480670f6c53a8cfd04d20074021822500660bfc5aa403396f60b0c29e4027976e0dfc569401d811e09a41178607107e0184242400d85b200260048269001a00740048027046607ba013c009003a0bfc1ed825d00fe0b4402082a51632015c55d83cd03d1007614a8008801b00240e08085001303fc00680570d8e002408d806305fe0e8c27481ee80130bfc004800d01fe1b1c0088057003a08bc01984e907460e8419f8317050a009a019c009068a00760728009001a03fc36393d30022015c00e81bf07460e84231833f0162117c1ae85010791007600e8009001a004407f86c700ae00cc1d183a1067e0d6c18b831906ba0f8c11c81e107921414231403381fe06cc1f183e7001a189431380570d8e27e417d80e309d207bc19f8387027601c453281870515007600680ff0d8e088c0d8822b001a002411185e50c4e189400880ff0d8e015c03f822f05a209e400e82ff09de0e8c1d0833f062e1a6c671857908c500763a585ab06de0bfc0ba807d04ba0fd440d88bf03de069c1c382be8013003431280ff0d8e004402b80ab006600f417f81bf00de08ac16b8107021200741ab854f01c600240148149098901be07f803d037e003401986270c4a004402b844920f613840a18bf8803b03fc01e81bf03660bfc0068175033200cc02b807f04560b5c37e810701c600744548bff121e0ef200ec31f0c2e00d400e82c6807b00f407f800d0d8e13bc1a380330c4a02ac0088057098a4cec0718028807b003431380f3006628ec006801101fe015c01e833f0866131201ec6c70d7900ce019800d01fe1b1c008805705fe0e8c1d08927067e48ec18c8027050a47c4480826e8067003431380ff00fe05d409a813705ae0bec18382ff02ea015c0198ac303320c7c30b8a5d006a00748fb40338d8e27e40088057067e0e1c45e84b1098900b60768b6316c22d644ff8a1c803b00743dc802c803b3dec6128f9e801b003403f80ff007a007401991f123ea24dc0134033888e2b0c1178b810ece1dbc91783a1074613bc04b83fa804f068c01a401d99ea0bfc07f800d141a00f403f801d088e2b0c117876726ae0e841d184ef09b20db44c68347063209bc454401d95fa1db420384f523e204da006c0ff15fa2834006803d003a))) (q (q (ReplayFast.packedGroup 6 0x3ae476382a31be1028657280a1015102ce8d3855701662c6416c40cd80fe0042065c4bf0046015c01c40c9879a003402a403d807a4d5a063c5b3033903062358014817f05b400b40bb83aa0ebc25f908280870dbc1c88387005a043c021809517422b2c1698b3281730d9c67b40b18746029c0af8926815713a400a4085831a06441378c0c805b00b40424041a22a3f42016c00d1572137427484e7008200b2053c1570021023e3388016811b0ce400b4073866e005a01cc341002f00e4039801700be02345ed837d007213b4504408d8072139c1f4808f011a0e8a047c03909d20b04048408d89d200e200bc0fb00724f045808a3b160e005c039d1f515f1005e00680551602005c52d8f8b081e10b200bcd97161a13a43ad83d9001a28245808073002e015498a8a3b1036205c58388bf0da2023c30e86470d020232047cb0d2516023626e8b0480d702d4009405d950229e428f89ec80930f2c0cb402b896a0b3a004c3c30b71000604784bd0002118400484bf09ce008c02e80a680130004024846100d6023c27484bf0002023c495808d08c212f4015804909ce002449383fb0049023625e808d097e029e1a08072811b0004230804900d500ae67e84bf068201cc6e1808d00561392047c0490002118400d806b89060042024c00108c201248fa801b125603940478031023634bc0358e1680ab028c5d1805509d228d202ac0550332029c0518ba300aa0dbc3b8405580aa028c8fa8ba280ab015406e824301462e8c00c8b630eb62f5415340a78c022b42051c0dd0143123c00c409f8c3e006204ece090c3e382a003c007025d023e0038204810f001c1244085800e049a041c00702c101fe003812c8017001c0054059800e016200cc007003101ce00382dc80e3001c088406f800e051a035c0070589018e00384ae80bf001c566402f800e00ba02ec00702a9014e0038b6880a3001c120404d800e08da021c007172d010600383268073001c1064033800e07ea018c0070399009e00385b4804b001c0cd4023800e080a00ec007279d006e00381288027001c2e34011800e0432004c00703bd000e003800301c600340ff4003800e00342688717276219cc02b801300060e8c1cf82f70eca17dc1fb825300121ac412f869709dd00261cf83a305ee2ca46ab4003800e004c00687170cc619cc9d8933305ae1344001810d0736062c00882ed02c20a4400481c504c6039c22681288023001c08682d7155e203a001ca8900261c5c02b867327624784999801105ae1bc417b876507ee0c2421082531076021c2d484bd153e00ec04e8e6d075a4d5c2e990770262352c001935e8027003438b93330022004c9d984c1000e1df427082370fd612140944015800e07fa009c0070022032c006871700ae4ec400980ad0162034c8bf9195023e064a009c0110196003438b93b123c20b5c2688013002a021c6ab8b290cda095c17b810b028100561b489f7004d004e38b864f276202bc54f4011800e13440478b1900ce171c03080070e2e19cc99980d10eca08da001c1f50005003638b805723b24ec48f584e909a2098449583a3140e024c0068af5177d003641e89888013048c2f380f6800f001c006801100ae0d0400a400785fe007400680150036004c9d88007004605c2003c01b001a007420680130072001c00a93b1004a1f6400484691d3210f408b82de804b002485b40138026071a011c007242e436a006c013001a0bfc1d0805f0332007400a800905f60b640188023035a22a400f8035032e00cc01240238026003417f83a1002a4f4c02b816d0c4e189416a80230a8900ce009800d05fe0e8402f801d002a06b408a403180620bec00a800905b2004c00682ff074206ec19f83b7063a00ca01ec0411cd900ce0068009002a0b6400982ff074206cc0df85a5076a33f400e800708d24ae472e80a703ad00c625e801c8053231404a400d802a001c0048029062e00c420c841b001a1fc44dc4031800e002465f8466805300541c38013003613bc6798cf50036004c00a838709de06540038009168211aa00ac0130036005401e80310066436c506876f132e46a40e0803d0066181c4c890db0ede006c00980150062265c0148bff032e06640049357006a009611f80248053059c0144031807a0054009800700122834021804d014211ac234805121b61dbc0188bff0422059c83993a8806300c454f405180120bec62f82d8809b010c01e8015002601fc50286fd0066181c86d84850ede1fac85784e1073900c60e88030808700f400980430c862f6400380090cf6160c235404399ea00f4003801b03de436c3b781b71a5e113430380a1002a0d8c004922f090a088c16c8043016645ac5ff84fa808704f40038607018207f201ec03d19ea001c0048013007a02fc23386270c4a005400d82d905fe0bec96d83ff008603241b783a31a8a05d46514043807a166c04984e119a900f602b87170c4e004c00e873d0c0a160408189f927a6005400d81ef000e00240d28485089608c415c82d8805300241084015802a004c1dd801b03de04040148df7153d00a600983bb002a436c3b786890c0e264408083db02722ffc0228abb1311005600983bb003600249e9805703de181c08082ff05b21a2457c82fb0c4e0aec1ec802900ea00541ed82270272008416a83250086) (ReplayFast.packedGroup 6 0x54418a8003015a4acc125802705ee022a017c0590016007c6a580450a8e3462012d373002100760028ac2801f1a540228d4b009a238c68c40058016003c00e8073011a015c2618b6d0042002c0468073002e038c06982d7003e017c0ad822d009e00141cb86610cde004404c810504ae48bc012400580be066400f8bc1000a00bc0f6401d801e039416b80bd00160dbc00b801d006e13441ca838900a20e4c0b2802d0002006495980552696207c3de803300ae0cfc0a68035079a093401d4035803e00d4810824d0cce0802019c02d00ee018c1e6808705da41f424280328077002c00f8e2b1caa388c4718e56806f003c16b8017003a004c959803707f20bdc1c2800100c6022c58e8b29271a08ac24286e508c500de95982d7003a004c03b80e5001600b40088037074200ec031829100f6000c454403b88c2120c01980c9003500de008802d0032004c1c3800100c641f491780cd001a01541e68da300c9007602f8387072200446668024801f002c0078017011a114402b8021003e002c2288c9d011a015c5b690bb0fa620b43e587d705b2017c0e4801d09a20e5c00882db02ae0b245258035032e01046648f9e803b0074017c7710061007600f805f0392002c046805708a200440f682c915822daa007c01f05b2005c02c92b3001e0074268839500aa017c0268063008a015c099401da566016415d801300c6017c1c88011059200ba007c2d9002e016400f80cb001e13441ca805507f6017a007c0cb05b2005c02c82bb0016007c00e82f705920b2c166802d005e01dc6ca8e6d0aee457c3e9879f001e0e8467980370c9e0cd42c1805b04a207c4042805c806f032c005801f067e00f40258055144608a2007c0cb0332003c02d833502ce1c5c454402f805a006400f826700be24c4567817315822ad40cc8a4f006a065c3fe86d90daa02942b885ad0da6430c7d4401d8196016400c82bb06de007c05080110bf20e441c2805f00ee3654736803722be1f4c3e7879f216600ec17187ef0fbe200c01f802f00be01dc0508019003e007401e804907d60154140800d166500fe02f82a3033a074c91c811701b100be19a8c6700b5007600f8e6d007e00f407890c48017005c00e8001003a032c00f802f07d201ac197833100160e44832845900be42ec03b805b007a36543e881f107a900be00e80cb003e0044035832f0662029c16c845920ca0ba416490bb0fa61f443d68793111e026c0cc8387029600bc006825b015216e43158081007e00f432d40819496020401a402f802201ac16c82c901360e1c00f833102960e540cc832f20ca0074065845921761f4c3d682eb014e1c5c198832f003a032c017854502562ef4054c18100b6292a04dc01f00d60cbc198801d0196029c02f803f00b636543188e1680d7007425f806a80e305b402f406b91aa0072020c0350846065a01dc0eb01de030a00ec017003a008c020401d8082015c884801d0082015c035801309a244fc39b8054803b0c5c020801d0076007c0358013005a1344038809b055a072c6e5409b806a14ec002407180261a4425481f901a20b6200ec04100e2007402f40718082015c03840418082005a03bc01f0135016e00f805a80830104197833100ee02a405984e12566018c02c8c128167010403b80a900760bdc19783a1066200ec4b28c650a5502a60208359013f4acc031407780760bdc03ac05f070e2e2c0184041802e008403a8041066600ec00f805f156207ac17b864f005a2ab42a0867100ee2b3a03ac02100e9022633b88a880eb0c5c0208333003e017c0f5829f0c9e19dc32f4071a212017a031c0630546073a031c01f1a9100ee01d801680b702a41588af2808b007c02d403b808a0cc4197801107d20e14185839100be01ac01d405b9caa0a8c7d7404d803e357a01dc01f063e05fc3e88813111e00ec9ab8e6d007a00fc1e883a525464acc044853f26b22dca022c017002201140358333008344240204045808a007c01c80110ee2193c0268ab104b2127c0578030809b015c0204045802200e402b801f0612010602f8021a56602e400fc02109d2007c02f40218062007e03a8cfd003e4acc010401f803e024c27581ec803f011404980170722007c026807525660084157805b24d2018c16d82e7207e0104752405b85ee0e4412c90f70e561ca4980818b0165011604980170722007c031805a803f074403882f7008a024c03882590802032c00f840d009a01d416c809f00aa33f40108365055e0a8425e87011f81027e3b283a880e308d40498011245e02ea026ccfd012601340358b1901aa01c2026cb1901260354026801319fa01c61b2809f018901360088b190b5e0184026861300e2024a06ac06316320dbc000805ba566016a062c0750042019c0318f992016252423680bb89d2006a051c76b0ce237dc34580d480930064050805f0092123c06c92310022123c00b83550189012600880172762017c2d980a3091e1a7c298801301f202ec024806480bf017c8fa803080bf00c4273805f1586378c54f405f9586293c074805500622b3c4fe802d00be4c5440d88bf07021d6c06b928b09ba2b1a06bc05f13fa00b41228031159e4c5440f88150c3e00b41e6802509e61112068c2e71335025617b80a080f3024c5178095159601e41be8004814302848fa80108153)) (q (ReplayFast.packedGroup 4 0x441d0802101121c5c0014021862e0b2446c8182803b004400b8059003a0e245c5807e803b005c00f802104fe00b41b7934d004a0e2426880192696206c3ef801c804b003c02987be804300440ab80df019e09c400f83a1004a02c40b483590055007e0a58017070e004401082d7003d008600b802126ae0e5400c8011005a0b646ca82c91152003438b804300fa193c0fb93511501008600b83870022016400fc4e900fd0076000802d06de0ad4126806d24662e2c014400f8002006415a80c7056d002e1c8805e800b16cc03740038002084c0138e088003000c000800b00ae0232001c017000a01c400180050002130c01040058002002c03940038002002c0464001803a005c00080030d8e00ca001c00b0d7e0cfc268838907260014053808702be011c10b8151099204dc25b820f18aa449414e4001803a000c00f82d70002003a00fc017003e0b6401980cb00ae327418f90bb0fa2223c959802f009900ce04f84bd002e002c20f40038026005c02c82d900020014005801f000609c40b78db5067e19dc0558033019e09c4005802502d200aa001c01d00ee005c02c82d9000200140058137000603d405583a101060a1433c81da801f027c02b800b003e4acc007403385ee0fdc1fc83850b29000e002813705ae005c005833f008e) (q (ReplayFast.packedGroup 3 0x1400482d7097a0302004c25921ee1cb401c80730c860b6400485af00ce0184242801a8013096487b872915621df41848008800b000c01c805709d207b400280008007008c001401185b6028c00b400f85b6025c00b400180023d0a006c0011e71002e0008f44800b00c400280188007000400b8cfd00060e4c00583850722006417b80a1001a39b404e861f0c4206743e481d2801b0e4c00c82f7014217e4005838507220dbc13f907d01ea4e3400780690fba12143f6863711a602da001c00300ea005a001c003003a005c0068de30029003600683fb00a9000e00e80030d7e134401e80548007005c00e9357003e) (ReplayFast.packedGroup 2 0x500be024c0018007002637dc00089a703ca1dc404a800f09dd000600c801300be02440638000800f001402f80930006001c04a80b50021001e27384d100aa00b4002805f0126000c03c80090122002c0068701079a068c05780070499002600c848f031d001605f80030072023c001803909d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31540 : (runProg 6 (evenMask 217) (s31540,get4 s31540 0) p31540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108 h110 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7646,(R u1 Z3 1)⟩,⟨Z696,(R Z4935 u84 84),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5986 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2829,(R Z6754 u82 82),Z2829,Z2829⟩⟩,⟨⟨(R Z165 u36 36),Z3764,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z922,(R (R Z5155 u36 36) u100 100),Z922,Z922⟩,⟨(R Z2025 u104 104),Z6167,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),(R Z6905 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4038,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R (R Z5542 u26 26) u36 36) u38 38) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2338,Z6416,Z2338,Z2338⟩,⟨Z3195,Z7151,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4574 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1413,(R (R (R Z5760 u36 36) u38 38) u100 100),Z1413,Z1413⟩,⟨(R u113 Z2570 113),(R Z6614 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z7304,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R (R Z7695 u94 94) u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z743 79),Z5008,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,Z6027,Z1782,Z1782⟩,⟨(R u40 Z2873 40),(R Z6782 u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u1 Z206 1),Z3814,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z972,(R (R (R Z5226 u26 26) u38 38) u84 84),Z972,Z972⟩,⟨(R Z2104 u42 42),(R Z6202 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3073,(R Z6989 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u88 Z385 88),Z4166,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1273,Z5587,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6480 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z577,Z4718,Z577,Z577⟩,⟨(R Z1445 u84 84),(R (R Z5784 u36 36) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2633 113),(R Z6668 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,(R Z7344 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,Z7767,(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z5049,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),Z6078,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),Z6828,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3861,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1044 u22 22),(R Z5267 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6244,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3114 108),(R Z7057 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4370 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5660,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2514 49),(R Z6524 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R Z7234 u82 82) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4773 u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1496 u94 94),Z5829,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2695 u84 84),(R Z6710 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3460,Z7396,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7852 u118 118),(R u65 Z115 65)⟩,⟨(R u79 Z794 79),(R Z5111 u26 26),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1957,Z6122,Z1957,Z1957⟩,⟨Z2995,Z6862,Z2995,Z2995⟩⟩,⟨⟨Z291,Z3895,Z291,Z291⟩,⟨Z1148,(R (R (R Z5464 u36 36) u38 38) u100 100),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6292,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3153 127),Z7115,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4498,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1376,(R (R Z5715 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u113 Z2536 113),(R Z6563 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z7261 u82 82) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z669,(R (R Z4867 u36 36) u100 100),Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5942,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),Z6733,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3512,(R Z7587 u94 94),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z7651,(R u1 Z7 1)⟩,⟨(R Z718 u94 94),(R (R (R Z4969 u26 26) u36 36) u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5996,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),(R Z6761 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z178,Z3771,Z178,Z178⟩,⟨Z937,(R Z5164 u38 38),Z937,Z937⟩,⟨(R u40 Z2038 40),(R Z6174 u82 82),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3035 63),(R (R Z6915 u82 82) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4078,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1248,(R (R (R Z5547 u26 26) u36 36) u100 100),Z1248,Z1248⟩,⟨(R Z2343 u110 110),Z6440,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3201,(R (R Z7168 u110 110) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4586 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1424,(R (R Z5765 u36 36) u100 100),Z1424,Z1424⟩,⟨(R u49 Z2595 49),(R Z6622 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3345,(R Z7328 u110 110),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R (R Z7703 u94 94) u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z747 79),(R (R Z5013 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z6034 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6791 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z218,Z3823,Z218,Z218⟩,⟨Z979,(R Z5235 u84 84),Z979,Z979⟩,⟨(R u106 Z2110 106),(R (R Z6218 u82 82) u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3095 u44 44),(R Z7031 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z401 u104 104),Z4186,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1285,(R Z5599 u38 38),Z1285,Z1285⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6490,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7194 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4733,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1455,(R (R Z5788 u36 36) u100 100),Z1455,Z1455⟩,⟨Z2645,(R Z6690 u110 110),Z2645,Z2645⟩,⟨Z3415,(R (R Z7351 u94 94) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R Z7793 u110 110),(R u65 Z68 65)⟩,⟨(R u15 Z766 15),(R (R Z5059 u26 26) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,Z6092,Z1897,Z1897⟩,⟨(R u113 Z2955 113),(R (R Z6835 u94 94) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3868,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1051 86),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2203,Z6254,Z2203,Z2203⟩,⟨Z3119,Z7067,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z452 65),Z4422,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,(R (R Z5669 u36 36) u100 100),Z1349,Z1349⟩,⟨(R u49 Z2518 49),Z6534,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R (R Z7238 u82 82) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4816 u26 26) u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z5870,Z1504,Z1504⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6714 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3467,(R Z7423 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5135,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6132,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u106 Z3003 106),(R (R Z6879 u110 110) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z300,Z3959,Z300,Z300⟩,⟨(R u88 Z1158 88),(R Z5509 u26 26),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6316,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3164 127),(R Z7119 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z499,(R (R Z4514 u36 36) u100 100),Z499,Z499⟩,⟨Z1390,(R Z5721 u38 38),Z1390,Z1390⟩,⟨Z2541,Z6568,Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R (R Z7279 u82 82) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z682,Z4909,Z682,Z682⟩,⟨Z1606,Z5959,Z1606,Z1606⟩,⟨(R Z2774 u38 38),Z6738,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3522,Z7611,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3598,(R (R Z7683 u110 110) u118 118),(R u1 Z18 1)⟩,⟨(R (R Z722 u94 94) u110 110),Z4980,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6008,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2850 127),Z6767,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3793,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z960,Z5179,Z960,Z960⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z6186 u82 82),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u127 Z3051 127),(R Z6935 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4110,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1257 u26 26),(R (R Z5553 u26 26) u38 38),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2351,Z6448,Z2351,Z2351⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7172 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4634,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1432,(R (R Z5775 u36 36) u100 100),Z1432,Z1432⟩,⟨(R u49 Z2606 49),Z6628,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3355,(R Z7332 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R (R Z7721 u94 94) u118 118),(R u1 Z38 1)⟩,⟨(R u79 Z751 79),(R (R Z5018 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1810,Z6050,Z1810,Z1810⟩,⟨(R u49 Z2921 49),(R Z6818 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z986,(R Z5245 u84 84),Z986,Z986⟩,⟨Z2135,(R (R Z6226 u82 82) u118 118),Z2135,Z2135⟩,⟨(R u108 Z3100 108),(R Z7041 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1318,(R (R Z5611 u36 36) u100 100),Z1318,Z1318⟩,⟨Z2454,(R Z6496 u94 94),Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z7215 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4751 u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1470,(R Z5805 u38 38),Z1470,Z1470⟩,⟨Z2658,(R (R Z6696 u110 110) u118 118),Z2658,Z2658⟩,⟨Z3432,Z7361,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R (R Z7813 u110 110) u118 118),(R u1 Z89 1)⟩,⟨(R u79 Z786 79),(R (R Z5064 u38 38) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1906,Z6099,Z1906,Z1906⟩,⟨Z2966,(R Z6844 u110 110),Z2966,Z2966⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨(R u86 Z1058 86),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2212 u44 44),Z6270,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7096 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4454,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1357,Z5706,Z1357,Z1357⟩,⟨(R u113 Z2526 113),Z6546,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4849 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5882,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2706 49),(R Z6720 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z7450,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5145,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1980 40),Z6148,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u106 Z3007 106),(R Z6883 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3994 u26 26),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1167,(R Z5520 u26 26),Z1167,Z1167⟩,⟨Z2295,(R Z6342 u118 118),Z2295,Z2295⟩,⟨Z3177,(R Z7125 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z503 106),Z4538,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1399,Z5751,Z1399,Z1399⟩,⟨(R u49 Z2545 49),Z6590,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),(R (R Z7289 u82 82) u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z688,Z4917,Z688,Z688⟩,⟨Z1629,(R Z5963 u82 82),Z1629,Z1629⟩,⟨(R (R Z2778 u22 22) u38 38),Z6745,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3540,(R Z7633 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7687 u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z730 15),Z4991,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1755 106),Z6018,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2860,Z6776,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z965 u84 84),(R (R Z5222 u26 26) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z6194 u82 82),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u127 Z3062 127),(R Z6978 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u40 Z368 40),Z4142,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1264,(R Z5562 u26 26),Z1264,Z1264⟩,⟨(R (R Z2369 u38 38) u42 42),Z6456,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R Z7177 u82 82) u94 94),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z565,Z4694,Z565,Z565⟩,⟨(R Z1441 u84 84),(R (R Z5780 u36 36) u100 100),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2622 113),Z6662,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,Z7340,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7731 u94 94),(R u1 Z42 1)⟩,⟨(R u79 Z757 79),(R Z5023 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1815 u100 100),Z6062,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2930 49),Z6823,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3849,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z995 u24 24),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2170 106),(R Z6232 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3109 108),(R Z7050 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4238 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5616 u36 36) u100 100),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6518 u94 94) u110 110),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3256 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4763,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1492,(R Z5813 u38 38),Z1492,Z1492⟩,⟨(R Z2671 u36 36),(R Z6704 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3439,(R Z7392 u110 110),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3701,(R Z7842 u118 118),(R u1 Z101 1)⟩,⟨(R u79 Z790 79),(R Z5104 u26 26),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1919,Z6106,Z1919,Z1919⟩,⟨(R (R Z2989 u26 26) u42 42),Z6848,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u86 Z287 86),Z3883,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R Z5284 u38 38) u84 84),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨(R u108 Z2224 108),Z6284,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3139 63),Z7109,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4474 u36 36) u100 100),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1369,(R (R Z5711 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u113 Z2531 113),(R Z6556 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R (R Z7253 u82 82) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4863 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5915,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2718 49),Z6728,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3500,Z7568,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,⟨(R Z887 u22 22),(R (R Z5151 u36 36) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2003,(R Z6162 u118 118),Z2003,Z2003⟩,⟨(R u106 Z3011 106),Z6891,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4010 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5532 u26 26) u36 36) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2303,Z6404,Z2303,Z2303⟩,⟨Z3189,Z7136,Z3189,Z3189⟩⟩,⟨⟨Z512,(R (R (R Z4553 u36 36) u38 38) u100 100),Z512,Z512⟩,⟨Z1403,(R (R (R Z5756 u36 36) u38 38) u100 100),Z1403,Z1403⟩,⟨(R u49 Z2549 49),Z6599,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,Z7295,Z3320,Z3320⟩⟩,⟨⟨Z692,(R Z4924 u84 84),Z692,Z692⟩,⟨(R u88 Z1650 88),Z5978,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2815 63),(R Z6749 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3555,(R Z7640 u94 94),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z7648 u110 110),(R u1 Z4 1)⟩,⟨Z697,(R (R Z4956 u36 36) u100 100),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5988 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6755 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z166 u36 36),Z3765,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z934,(R (R Z5156 u36 36) u100 100),Z934,Z934⟩,⟨(R Z2027 u104 104),Z6168,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4042,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5543 u26 26) u36 36) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2339,Z6420,Z2339,Z2339⟩,⟨Z3196,(R Z7159 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4577 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1414,(R (R Z5762 u36 36) u100 100),Z1414,Z1414⟩,⟨(R u113 Z2575 113),(R Z6616 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z7321 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7696 u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z5010,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,Z6028,Z1785,Z1785⟩,⟨(R Z2881 u24 24),Z6783,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z207 1),Z3816,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z973,(R (R Z5231 u26 26) u84 84),Z973,Z973⟩,⟨(R Z2105 u42 42),(R Z6204 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3082,(R (R Z6990 u94 94) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u88 Z391 88),Z4170,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1274,(R Z5589 u38 38),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6482,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7187 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,Z4722,Z579,Z579⟩,⟨(R Z1446 u84 84),(R (R Z5785 u36 36) u100 100),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2634 113),Z6670,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R Z7345 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R Z7768 u118 118),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z5050,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),Z6080,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2947 113),(R Z6829 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3863,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1045 u22 22),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2182 106),Z6248,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3115,Z7058,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z447 65),(R Z4378 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,⟨(R u49 Z2515 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z7235 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z612,(R (R (R Z4774 u36 36) u84 84) u100 100),Z612,Z612⟩,⟨(R Z1497 u94 94),Z5853,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6711 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3463,(R Z7397 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z810,(R Z5114 u26 26),Z810,Z810⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6124,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u106 Z2997 106),(R Z6870 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u86 Z292 86),Z3903,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1153 u24 24),(R (R Z5465 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2274 108),Z6302,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3154 127),(R Z7116 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4502,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1381,(R (R Z5716 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u113 Z2538 113),(R Z6564 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),(R Z7264 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z671,Z4894,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5954,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),Z6735,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3515,Z7594,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3593,Z7657,(R u1 Z8 1)⟩,⟨(R Z719 u110 110),(R (R Z4970 u26 26) u38 38),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5998,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),(R (R Z6762 u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3773,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z940,Z5166,Z940,Z940⟩,⟨(R u40 Z2039 40),(R Z6176 u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3036 63),Z6920,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z349,(R Z4086 u38 38),Z349,Z349⟩,⟨Z1251,(R (R (R Z5548 u26 26) u36 36) u100 100),Z1251,Z1251⟩,⟨(R Z2344 u110 110),(R Z6442 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3202,(R Z7169 u110 110),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z544 79),(R Z4602 u38 38),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1426,(R (R Z5766 u36 36) u100 100),Z1426,Z1426⟩,⟨(R u49 Z2596 49),(R Z6623 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,Z7329,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R (R Z7708 u94 94) u110 110),Z35⟩,⟨(R u79 Z748 79),(R (R Z5015 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z6036 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,Z6808,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z980,(R Z5236 u84 84),Z980,Z980⟩,⟨(R u106 Z2113 106),(R (R Z6220 u82 82) u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3096 u44 44),(R (R Z7032 u110 110) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z406,(R Z4206 u84 84),Z406,Z406⟩,⟨Z1286,Z5606,Z1286,Z1286⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6491,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4740,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1464,(R Z5791 u38 38),Z1464,Z1464⟩,⟨Z2647,(R Z6692 u110 110),Z2647,Z2647⟩,⟨Z3417,(R Z7352 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7796 u118 118),(R u65 Z70 65)⟩,⟨(R u15 Z767 15),(R Z5061 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1899,(R Z6094 u118 118),Z1899,Z1899⟩,⟨(R u113 Z2956 113),(R Z6836 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3874,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1052 86),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2204,Z6256,Z2204,Z2204⟩,⟨Z3124,Z7070,Z3124,Z3124⟩⟩,⟨⟨Z455,Z4426,Z455,Z455⟩,⟨Z1350,(R (R Z5671 u36 36) u100 100),Z1350,Z1350⟩,⟨(R u49 Z2520 49),Z6536,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3265 63),(R (R Z7239 u82 82) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4825 u26 26),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,Z5874,Z1510,Z1510⟩,⟨Z2700,Z6715,Z2700,Z2700⟩,⟨Z3488,(R Z7441 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5136,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6136,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3004,(R Z6880 u110 110),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z308 15),Z3974,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1159 88),(R Z5510 u26 26),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6336 u110 110),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3165 127),(R Z7120 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4515 u36 36) u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1392,(R Z5722 u38 38),Z1392,Z1392⟩,⟨(R u49 Z2542 49),Z6572,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R (R Z7281 u82 82) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z684,Z4910,Z684,Z684⟩,⟨Z1619,Z5960,Z1619,Z1619⟩,⟨(R Z2775 u22 22),Z6739,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3524,(R Z7629 u110 110),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R Z7684 u110 110),(R u65 Z19 65)⟩,⟨(R (R Z723 u94 94) u110 110),(R (R Z4981 u36 36) u100 100),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6013 u110 110),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),(R Z6768 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3794,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z961,Z5191,Z961,Z961⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z6188 u82 82),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u127 Z3056 127),Z6970,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4122 u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1259 u26 26),(R (R Z5554 u26 26) u38 38),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2352,(R Z6450 u94 94),Z2352,Z2352⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7173 u82 82),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z556 79),Z4638,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1433,(R (R Z5776 u36 36) u100 100),Z1433,Z1433⟩,⟨(R u49 Z2610 49),(R Z6658 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z7333,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R (R Z7727 u94 94) u110 110),(R u1 Z39 1)⟩,⟨(R u79 Z753 79),(R (R Z5019 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),Z6052,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2926 49),Z6819,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3845,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z990,(R Z5247 u84 84),Z990,Z990⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6228 u82 82) u118 118),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3105 108),(R (R Z7042 u82 82) u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4218 u38 38) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1324,(R (R Z5613 u36 36) u100 100),Z1324,Z1324⟩,⟨(R u40 Z2468 40),(R Z6500 u94 94),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3253 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4756,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1471,(R Z5807 u38 38),Z1471,Z1471⟩,⟨Z2665,(R Z6699 u110 110),Z2665,Z2665⟩,⟨Z3434,Z7369,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R Z7817 u118 118),(R u1 Z91 1)⟩,⟨(R u79 Z787 79),(R Z5072 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,Z6100,Z1911,Z1911⟩,⟨(R Z2986 u42 42),Z6845,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u86 Z283 86),Z3880,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1063,(R (R Z5281 u38 38) u84 84),Z1063,Z1063⟩,⟨(R Z2214 u44 44),Z6272,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),Z7106,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4458,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1363,Z5707,Z1363,Z1363⟩,⟨(R u113 Z2527 113),Z6548,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4855,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5887 u82 82),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2707 49),Z6721,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R Z7475 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3746,Z139,Z139⟩,⟨(R u113 (R u65 Z857 65) 113),Z5146,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1983 40),(R Z6156 u110 110),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u106 Z3008 106),(R Z6884 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z317 15),Z3998,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1168,(R Z5521 u26 26),Z1168,Z1168⟩,⟨Z2300,(R Z6343 u118 118),Z2300,Z2300⟩,⟨Z3182,(R (R Z7126 u94 94) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z504 106),Z4542,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1400,Z5752,Z1400,Z1400⟩,⟨(R u49 Z2546 49),Z6592,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3316,(R (R Z7290 u82 82) u118 118),Z3316,Z3316⟩⟩,⟨⟨Z689,Z4919,Z689,Z689⟩,⟨(R Z1630 u24 24),(R Z5964 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6746 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3542,(R Z7634 u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7688 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z732 15),Z5001,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1756 106),Z6020,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u40 Z2862 40),(R Z6777 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z199 1),Z3810,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z966 u84 84),(R (R Z5223 u26 26) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,(R Z6196 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z6979,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u40 Z371 40),Z4146,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1265,(R Z5565 u26 26),Z1265,Z1265⟩,⟨(R (R Z2370 u38 38) u42 42),Z6460,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R Z7178 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z567,Z4706,Z567,Z567⟩,⟨(R Z1442 u84 84),(R (R Z5781 u36 36) u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2623 113),Z6664,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R Z7341 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R (R Z7732 u94 94) u118 118),(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R Z5024 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,Z6064,Z1817,Z1817⟩,⟨(R u49 Z2932 49),(R Z6825 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1023,(R (R Z5259 u38 38) u84 84),Z1023,Z1023⟩,⟨(R u106 Z2171 106),Z6236,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u108 Z3111 108),(R (R Z7051 u82 82) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4242 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1337 u94 94),(R Z5621 u38 38),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2509 49),(R (R Z6519 u94 94) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z7228 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4764,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1493,(R Z5816 u38 38),Z1493,Z1493⟩,⟨Z2678,Z6706,Z2678,Z2678⟩,⟨Z3452,(R (R Z7393 u110 110) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3703,(R (R Z7849 u110 110) u118 118),(R u1 Z103 1)⟩,⟨(R u79 Z791 79),(R (R (R Z5105 u26 26) u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1920,Z6108,Z1920,Z1920⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6852 u110 110),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z288,Z3884,Z288,Z288⟩,⟨Z1129,(R Z5419 u26 26),Z1129,Z1129⟩,⟨Z2241,(R Z6288 u118 118),Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7110,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z488,(R Z4478 u38 38),Z488,Z488⟩,⟨Z1370,(R (R Z5712 u36 36) u100 100),Z1370,Z1370⟩,⟨(R u113 Z2532 113),Z6558,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R Z7254 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4864 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5918,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6729 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,Z7577,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z162,Z3760,Z162,Z162⟩,⟨(R Z888 u26 26),(R (R Z5152 u36 36) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2015,(R Z6163 u118 118),Z2015,Z2015⟩,⟨Z3013,(R Z6899 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z331 79),(R Z4014 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5533 u26 26) u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2304,(R Z6408 u94 94),Z2304,Z2304⟩,⟨Z3190,(R Z7141 u110 110),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4554 u36 36) u38 38) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R (R (R Z5757 u36 36) u38 38) u100 100),Z1404,Z1404⟩,⟨(R u49 Z2550 49),Z6600,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,(R Z7296 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z693,(R Z4926 u84 84),Z693,Z693⟩,⟨(R Z1655 u94 94),Z5980,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2820 63),(R Z6751 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3557,(R (R Z7641 u94 94) u118 118),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,Z7649,(R u1 Z5 1)⟩,⟨Z702,(R Z4966 u26 26),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2837 127),(R Z6756 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z167 u36 36),Z3767,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z935,(R Z5160 u38 38),Z935,Z935⟩,⟨(R Z2028 u104 104),(R Z6170 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3030 63),(R Z6907 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4046,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,(R (R (R Z5545 u26 26) u36 36) u100 100),Z1235,Z1235⟩,⟨Z2341,(R Z6436 u110 110),Z2341,Z2341⟩,⟨Z3197,(R Z7161 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4578 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1421,(R (R Z5763 u36 36) u100 100),Z1421,Z1421⟩,⟨(R (R Z2593 u82 82) u118 118),Z6618,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3327,Z7322,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R (R Z7701 u94 94) u110 110),(R u65 Z29 65)⟩,⟨(R u79 Z745 79),Z5011,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),Z6030,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u88 Z2892 88),(R Z6789 u110 110),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z212 1),Z3817,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z974,(R (R Z5232 u26 26) u84 84),Z974,Z974⟩,⟨(R Z2107 u42 42),(R Z6210 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3086,Z6998,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z393 88),Z4174,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1282,Z5597,Z1282,Z1282⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6486 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7190 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4726,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,(R (R Z5786 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2635 113),Z6671,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R (R Z7349 u94 94) u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,Z7775,(R u65 Z65 65)⟩,⟨(R u15 Z764 15),Z5052,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),(R Z6088 u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6830 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3864,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1046 u22 22),(R (R (R Z5269 u36 36) u84 84) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6250 u94 94),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u108 Z3116 108),(R Z7064 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4406 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R (R Z5663 u36 36) u38 38) u100 100),Z1343,Z1343⟩,⟨(R u49 Z2516 49),(R Z6531 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3262 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z618,(R Z4783 u84 84),Z618,Z618⟩,⟨Z1499,Z5863,Z1499,Z1499⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6712 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3464,(R Z7412 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z811,Z5115,Z811,Z811⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6128 u94 94),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2998,(R Z6872 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u86 Z293 86),(R Z3907 u84 84),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1154 u24 24),(R (R Z5469 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2275 108),Z6310,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3162 127),Z7117,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z497,Z4510,Z497,Z497⟩,⟨Z1388,(R Z5717 u38 38),Z1388,Z1388⟩,⟨(R u113 Z2539 113),Z6566,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3294 127),(R (R Z7268 u82 82) u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z676,Z4897,Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5957,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),Z6736,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3517,Z7596,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z7664,(R u1 Z9 1)⟩,⟨(R (R Z720 u94 94) u110 110),(R Z4977 u26 26),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R u127 Z2847 127),(R Z6763 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z189 u100 100),Z3774,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z941,Z5167,Z941,Z941⟩,⟨(R u40 Z2040 40),(R Z6182 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3037 63),(R Z6921 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,(R Z4088 u38 38),Z353,Z353⟩,⟨Z1254,(R (R (R Z5549 u26 26) u36 36) u100 100),Z1254,Z1254⟩,⟨(R Z2345 u110 110),(R Z6444 u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3203,(R Z7170 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),(R Z4606 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1427,(R (R Z5767 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u49 Z2597 49),(R Z6624 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R Z7330 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7709 u94 94),(R u1 Z36 1)⟩,⟨(R u79 Z749 79),(R (R Z5016 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z6040,Z1808,Z1808⟩,⟨(R u49 Z2917 49),Z6815,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3832,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z984,(R (R (R Z5237 u36 36) u84 84) u100 100),Z984,Z984⟩,⟨(R u106 Z2115 106),(R Z6222 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3097 u44 44),(R Z7034 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4210 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,(R (R (R Z5608 u36 36) u38 38) u100 100),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6492,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7199 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4741 u36 36) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1465,(R Z5792 u38 38),Z1465,Z1465⟩,⟨Z2652,(R (R Z6694 u110 110) u118 118),Z2652,Z2652⟩,⟨Z3418,Z7359,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3691,(R Z7804 u110 110),(R Z87 u82 82)⟩,⟨(R u15 Z768 15),(R Z5062 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1900,(R Z6095 u118 118),Z1900,Z1900⟩,⟨(R u113 Z2958 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨(R u86 Z1053 86),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2210 u44 44),Z6260,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3125 63),(R Z7071 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z459,(R Z4434 u38 38),Z459,Z459⟩,⟨Z1355,(R Z5676 u38 38),Z1355,Z1355⟩,⟨(R u49 Z2524 49),Z6538,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4828 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,Z5875,Z1516,Z1516⟩,⟨(R u49 Z2701 49),Z6718,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3489,(R (R Z7442 u94 94) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5138 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z6138,Z1977,Z1977⟩,⟨(R u106 Z3005 106),(R Z6881 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z309 15),Z3978,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1161 88),(R (R (R Z5511 u26 26) u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2287 108),Z6338,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3166 127),(R Z7122 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4518 u38 38),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1393,(R Z5723 u38 38),Z1393,Z1393⟩,⟨(R u49 Z2543 49),Z6580,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z685,(R (R Z4911 u36 36) u100 100),Z685,Z685⟩,⟨(R Z1627 u24 24),(R Z5961 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6740,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3536,Z7631,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7685 u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z726 15),(R Z4982 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6014 u110 110),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2855,Z6769,Z2855,Z2855⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3795,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z963,Z5192,Z963,Z963⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z6190 u82 82) u94 94),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3057 127),(R Z6971 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z364,(R Z4134 u26 26),Z364,Z364⟩,⟨(R Z1260 u26 26),(R (R Z5555 u26 26) u38 38),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2358,(R Z6452 u94 94),Z2358,Z2358⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z7175 u82 82),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4678,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1436,(R (R Z5778 u36 36) u100 100),Z1436,Z1436⟩,⟨Z2619,(R Z6659 u110 110),Z2619,Z2619⟩,⟨Z3359,Z7335,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R (R (R Z7728 u94 94) u110 110) u118 118),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),(R (R Z5020 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),Z6054,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2927 49),Z6820,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z991 u24 24),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6230 u82 82),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3106,(R Z7043 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z424 1),(R Z4231 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1330,(R (R Z5614 u36 36) u100 100),Z1330,Z1330⟩,⟨(R u40 Z2469 40),(R Z6512 u94 94),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3254 127),(R Z7217 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4757,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1490,(R Z5810 u38 38),Z1490,Z1490⟩,⟨(R Z2668 u36 36),(R Z6700 u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3436,Z7376,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R (R Z7838 u110 110) u118 118),(R u1 Z92 1)⟩,⟨(R u79 Z788 79),(R (R Z5092 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,(R Z6102 u82 82),Z1912,Z1912⟩,⟨(R Z2987 u26 26),(R Z6846 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,⟨Z1075,(R (R Z5282 u38 38) u84 84),Z1075,Z1075⟩,⟨(R u108 Z2217 108),(R Z6278 u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3137 63),(R Z7107 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4466,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1364,(R (R (R Z5708 u36 36) u38 38) u100 100),Z1364,Z1364⟩,⟨(R u113 Z2529 113),(R Z6554 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7246 u82 82) u94 94) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5890,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2712 49),Z6725,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3496,(R (R Z7484 u110 110) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5148 u36 36) u38 38) u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u40 Z1984 40),Z6158,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3009,Z6889,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z318 15),Z4002,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1181,(R (R (R Z5522 u26 26) u36 36) u100 100),Z1181,Z1181⟩,⟨Z2301,Z6346,Z2301,Z2301⟩,⟨Z3183,(R Z7127 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u106 Z505 106),Z4546,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1401,(R (R (R Z5753 u36 36) u38 38) u100 100),Z1401,Z1401⟩,⟨(R u49 Z2547 49),(R Z6595 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z7291 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z690,Z4920,Z690,Z690⟩,⟨(R Z1631 u24 24),Z5968,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2806,Z6747,Z2806,Z2806⟩,⟨Z3543,(R Z7637 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R (R Z7693 u94 94) u110 110),(R u65 Z25 65)⟩,⟨(R u15 Z741 15),(R (R Z5002 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u100 100),(R Z6022 u118 118),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u40 Z2865 40),Z6778,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z967 u84 84),(R (R Z5224 u26 26) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2095,(R Z6198 u82 82),Z2095,Z2095⟩,⟨Z3068,(R Z6983 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4150 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1267,(R Z5577 u26 26),Z1267,Z1267⟩,⟨(R (R Z2374 u38 38) u42 42),Z6464,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z7184 u82 82) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z568,Z4710,Z568,Z568⟩,⟨Z1443,(R (R Z5782 u36 36) u100 100),Z1443,Z1443⟩,⟨(R u113 Z2624 113),(R Z6666 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,Z7342,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7756,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),(R Z5028 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u113 Z2940 113),Z6826,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1037,(R Z5265 u84 84),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6242,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3112,(R Z7052 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z440 65),(R Z4250 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1338 u82 82),(R Z5623 u38 38),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2510 49),(R (R Z6520 u94 94) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z7230 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4767,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1494 u94 94),Z5824,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2684,Z6707,Z2684,Z2684⟩,⟨Z3456,(R Z7394 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R Z7850 u110 110),(R u1 Z104 1)⟩,⟨(R u79 Z792 79),(R (R Z5106 u26 26) u38 38),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1922,Z6112,Z1922,Z1922⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6854 u118 118),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u86 Z289 86),Z3885,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1141,(R (R Z5454 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6290,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3151 127),Z7112,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4482,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1371,(R (R Z5713 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u113 Z2533 113),Z6560,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4865 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5922,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6731 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3508,(R (R Z7584 u94 94) u110 110),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3762,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5153 u36 36) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2016,(R Z6164 u118 118),Z2016,Z2016⟩,⟨Z3018,Z6900,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),Z4018,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5540 u26 26),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2318,Z6410,Z2318,Z2318⟩,⟨Z3191,Z7144,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4556 u36 36) u38 38) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,(R (R (R Z5758 u36 36) u38 38) u100 100),Z1411,Z1411⟩,⟨(R u49 Z2551 49),Z6606,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3322,Z7297,Z3322,Z3322⟩⟩,⟨⟨Z694,(R (R (R Z4927 u36 36) u84 84) u100 100),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5982,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),(R Z6752 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3559,(R Z7642 u94 94),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R Z7650 u118 118),(R u1 Z6 1)⟩,⟨Z708,(R Z4968 u26 26),Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5992,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2840 127),(R (R Z6760 u82 82) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z172,Z3769,Z172,Z172⟩,⟨Z936,(R Z5161 u38 38),Z936,Z936⟩,⟨Z2029,(R Z6172 u82 82),Z2029,Z2029⟩,⟨(R u63 Z3031 63),(R Z6914 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4066 u26 26),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1247,(R (R (R Z5546 u26 26) u36 36) u100 100),Z1247,Z1247⟩,⟨(R Z2342 u110 110),Z6438,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3200,Z7162,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4579 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1423,(R (R Z5764 u36 36) u100 100),Z1423,Z1423⟩,⟨Z2594,Z6620,Z2594,Z2594⟩,⟨Z3342,Z7324,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7702 u94 94),(R u65 Z31 65)⟩,⟨(R u79 Z746 79),(R (R (R Z5012 u36 36) u38 38) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),Z6032,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u88 Z2903 88),Z6790,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z213 1),Z3820,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z978,(R (R Z5234 u26 26) u84 84),Z978,Z978⟩,⟨(R Z2108 u42 42),(R Z6212 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3094 u44 44),(R Z7025 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u88 Z396 88),Z4178,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1283,(R (R Z5598 u36 36) u100 100),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6488 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4730,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1452,(R (R Z5787 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2636 113),Z6672,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3412,(R Z7350 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R (R Z7792 u110 110) u118 118),(R u65 Z66 65)⟩,⟨(R u15 Z765 15),Z5053,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),Z6090,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6831 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3866,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1048 u22 22),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R Z6252 u94 94),Z2189,Z2189⟩,⟨(R u108 Z3117 108),Z7065,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4410 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R (R Z5668 u36 36) u100 100),Z1344,Z1344⟩,⟨(R u49 Z2517 49),(R Z6532 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3263 127),(R Z7237 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4803 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z5867,Z1503,Z1503⟩,⟨(R (R Z2698 u84 84) u100 100),Z6713,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3465,Z7422,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5128 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6130,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z3001 106),(R Z6878 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z295,(R Z3939 u38 38),Z295,Z295⟩,⟨(R u88 Z1156 88),(R (R Z5470 u36 36) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6312,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3163 127),(R Z7118 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4513 u36 36) u100 100),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1389,(R Z5719 u38 38),Z1389,Z1389⟩,⟨(R u113 Z2540 113),Z6567,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z7271 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z678,Z4900,Z678,Z678⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5958,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2750 u118 118),(R Z6737 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3521,Z7604,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7682 u110 110),(R u1 Z12 1)⟩,⟨(R (R Z721 u94 94) u110 110),(R Z4978 u26 26),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6006,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2849 127),Z6764,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3792,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z943,Z5178,Z943,Z943⟩,⟨(R u40 Z2050 40),(R Z6184 u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3049 127),Z6929,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z354,Z4106,Z354,Z354⟩,⟨(R Z1256 u26 26),(R (R (R Z5550 u26 26) u36 36) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2347,Z6446,Z2347,Z2347⟩,⟨(R (R Z3224 u110 110) u118 118),Z7171,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4618 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,(R (R Z5774 u36 36) u100 100),Z1430,Z1430⟩,⟨(R u49 Z2598 49),Z6627,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3353,Z7331,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z7720 u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z750 79),(R (R Z5017 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z6042,Z1809,Z1809⟩,⟨(R u49 Z2920 49),Z6817,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z985,(R (R Z5238 u38 38) u84 84),Z985,Z985⟩,⟨(R u106 Z2116 106),(R Z6224 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3099,(R Z7036 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1317,(R (R Z5609 u36 36) u100 100),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6494 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7201 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4747,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1467,(R Z5803 u38 38),Z1467,Z1467⟩,⟨Z2656,(R (R Z6695 u110 110) u118 118),Z2656,Z2656⟩,⟨Z3420,(R Z7360 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3692,(R Z7812 u110 110),Z88⟩,⟨(R u79 Z785 79),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1901,Z6098,Z1901,Z1901⟩,⟨Z2965,(R Z6838 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z281 86),Z3876,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1057 86),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2211 u44 44),Z6264,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3126 63),Z7081,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4450,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1356,(R Z5679 u38 38),Z1356,Z1356⟩,⟨(R u113 Z2525 113),Z6540,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R (R Z7242 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4839 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5879,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2705 49),Z6719,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,(R Z7443 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5144,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1978 40),Z6140,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3006,Z6882,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z314 15),(R Z3982 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u88 Z1162 88),(R Z5519 u26 26),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6340,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3175,(R (R Z7124 u94 94) u110 110),Z3175,Z3175⟩⟩,⟨⟨Z502,Z4534,Z502,Z502⟩,⟨Z1394,(R Z5724 u38 38),Z1394,Z1394⟩,⟨(R u49 Z2544 49),(R Z6588 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z686,Z4916,Z686,Z686⟩,⟨(R Z1628 u24 24),(R Z5962 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6744 u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3539,(R Z7632 u118 118),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7686,(R u65 Z21 65)⟩,⟨(R u15 Z727 15),Z4989,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6016 u110 110),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2859,(R Z6775 u110 110),Z2859,Z2859⟩⟩,⟨⟨Z194,Z3799,Z194,Z194⟩,⟨(R Z964 u84 84),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z6192 u82 82) u94 94),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u127 Z3061 127),Z6972,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4138,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1262,(R (R Z5558 u26 26) u38 38),Z1262,Z1262⟩,⟨Z2364,Z6454,Z2364,Z2364⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z7176 u82 82),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z562,Z4690,Z562,Z562⟩,⟨Z1439,(R (R Z5779 u36 36) u100 100),Z1439,Z1439⟩,⟨(R u113 Z2621 113),(R Z6660 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3366,(R Z7339 u110 110),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R (R Z7730 u94 94) u118 118),(R u1 Z41 1)⟩,⟨(R u79 Z755 79),(R Z5021 u38 38),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),Z6056,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2929 49),Z6821,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z992 u24 24),(R Z5257 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6231 u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u108 Z3107 108),(R (R Z7049 u82 82) u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4234 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5615 u36 36) u100 100),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2477 u44 44),(R (R Z6517 u94 94) u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),(R Z7226 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z605,(R (R Z4758 u36 36) u100 100),Z605,Z605⟩,⟨Z1491,(R Z5812 u38 38),Z1491,Z1491⟩,⟨(R Z2670 u36 36),(R Z6702 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3437,(R Z7386 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3699,(R Z7840 u118 118),(R u1 Z100 1)⟩,⟨(R u79 Z789 79),(R Z5103 u26 26),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1918,(R Z6104 u82 82),Z1918,Z1918⟩,⟨(R (R Z2988 u26 26) u42 42),Z6847,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u86 Z285 86),Z3882,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5283 u38 38) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u108 Z2223 108),(R Z6280 u110 110),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3138 63),Z7108,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4470,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1366,(R (R Z5709 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u113 Z2530 113),(R Z6555 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4860 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,Z5914,Z1553,Z1553⟩,⟨(R u49 Z2717 49),(R Z6727 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,(R Z7567 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3758,Z146,Z146⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5149 u36 36) u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1989,Z6160,Z1989,Z1989⟩,⟨(R u106 Z3010 106),(R Z6890 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4006,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5531 u26 26),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2302,Z6402,Z2302,Z2302⟩,⟨Z3188,Z7134,Z3188,Z3188⟩⟩,⟨⟨Z506,Z4550,Z506,Z506⟩,⟨Z1402,(R (R (R Z5755 u36 36) u38 38) u100 100),Z1402,Z1402⟩,⟨(R u49 Z2548 49),(R Z6596 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R (R Z7292 u82 82) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z691,(R (R Z4923 u26 26) u84 84),Z691,Z691⟩,⟨(R u88 Z1649 88),Z5970,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2814 63),(R Z6748 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,(R (R Z7639 u94 94) u110 110),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7694 u94 94),(R u65 Z26 65)⟩,⟨(R u79 Z742 79),(R Z5003 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z6026,Z1765,Z1765⟩,⟨(R u40 Z2871 40),Z6781,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z969,(R (R (R (R Z5225 u26 26) u36 36) u84 84) u100 100),Z969,Z969⟩,⟨Z2096,(R Z6200 u82 82),Z2096,Z2096⟩,⟨Z3071,(R (R Z6988 u94 94) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z382 88),(R Z4154 u38 38),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1268,(R Z5580 u26 26),Z1268,Z1268⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z7185 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z576,Z4714,Z576,Z576⟩,⟨(R Z1444 u84 84),(R (R Z5783 u36 36) u100 100),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2632 113),(R Z6667 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R Z7343 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z7766 u118 118),(R u1 Z45 1)⟩,⟨(R u15 Z761 15),Z5047,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,Z6070,Z1885,Z1885⟩,⟨(R u113 Z2943 113),(R Z6827 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3860,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1038,(R Z5266 u84 84),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6243,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3113 108),Z7056,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4330 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5653 u36 36) u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2511 49),(R Z6522 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z7232 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4770 u26 26) u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1495 u94 94),Z5828,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2694 u100 100),Z6708,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3458,(R Z7395 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z113,Z3706,(R (R Z7851 u110 110) u118 118),Z113⟩,⟨(R u79 Z793 79),(R Z5110 u26 26),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,Z6120,Z1923,Z1923⟩,⟨(R u106 Z2994 106),(R Z6859 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u86 Z290 86),Z3886,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1142,Z5463,Z1142,Z1142⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6291,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3152 127),(R Z7114 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z491,Z4494,Z491,Z491⟩,⟨Z1375,(R (R Z5714 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u113 Z2534 113),(R Z6562 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z7256 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4866 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5930,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),Z6732,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3510,(R (R Z7586 u94 94) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3763,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z917,(R (R Z5154 u36 36) u100 100),Z917,Z917⟩,⟨(R Z2024 u104 104),Z6166,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3023 63),(R Z6901 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4034,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5541 u26 26),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2319,Z6412,Z2319,Z2319⟩,⟨Z3194,(R Z7148 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4558 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1412,(R (R (R Z5759 u36 36) u38 38) u100 100),Z1412,Z1412⟩,⟨(R u113 Z2569 113),Z6608,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z7303 u110 110),Z3324,Z3324⟩⟩,⟨⟨Z695,(R (R Z4928 u38 38) u84 84),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5984,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z6753 u82 82) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3560,Z7644,Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31540 ok31540)
