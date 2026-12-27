import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s28264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 981870486714122268) (lf 100617059377319) (lf 100617059377319)) (node (lf 14161584277) (lf 936830092729516052) (lf 14161584277) (lf 14161584277)) (node (lf 68727597867123) (lf 129754720993288) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033271307) (lf 927848737299611694) (lf 5033271307) (lf 5033271307)) (node (lf 7583703081) (lf 1008901980485648430) (lf 7583703081) (lf 7583703081)) (node (lf 139103322218653) (lf 122607492284464) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 936849887495585812) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 6862891436130552741904) (lf 1204243) (lf 1204243)) (node (lf 1024029) (lf 13825065032) (lf 1024029) (lf 1024029)) (node (lf 7449944167) (lf 909834889686761540) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 936846584397054000) (lf 3285391) (lf 3285391))) (node (node (lf 1946378261) (lf 783718697226534936) (lf 1946378261) (lf 1946378261)) (node (lf 8634058124478159274122) (lf 122609103093768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 1099000919389798492) (lf 16175177963) (lf 16175177963)) (node (lf 3293509) (lf 1044956072177893468) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 107212047581200) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 9298239962830412316700) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134471) (lf 105014500917286) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 1062977062656868360) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 138551552344116) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133053122240658) (lf 8855446057362144362542) (lf 133053122240658) (lf 133053122240658)) (node (lf 12986944728738600452128) (lf 120952655151152) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445872513900345131228) (lf 8707908119275567382548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7748434236364146507923) (lf 9297915697060171284496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 138552290541646) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1098986069003329604) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522833) (lf 1044942872669356080) (lf 3522833) (lf 3522833))) (node (node (lf 990878240020267148) (lf 589848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8191291231262545068174) (lf 134155384815624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194287) (lf 936825693675814920) (lf 16175194287) (lf 16175194287)) (node (lf 3211601) (lf 8560235113882099269700) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 13086654488) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 1134999473396023336) (lf 12550791339) (lf 12550791339)) (node (lf 121510733439179) (lf 1044940128051331110) (lf 121510733439179) (lf 121510733439179)) (node (lf 1693419988264583272) (lf 1098955282677366796) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5301739535) (lf 123158389325896) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 131948912115764) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 1004418177570586674) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 8707664934791293583398) (lf 2105535) (lf 2105535))) (node (node (lf 5838659603) (lf 1080943082922737680) (lf 5838659603) (lf 5838659603)) (node (lf 118211393151111) (lf 8265123242996786741326) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835899561) (lf 945866978798223434) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227943) (lf 1062964968028782640) (lf 3227943) (lf 3227943))) (node (node (lf 1826967) (lf 6420223628153316507676) (lf 1826967) (lf 1826967)) (node (lf 12396644407632502259728) (lf 1004413776973873164) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111225344864161882050265136) (lf 909818389160312840) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3277149))) (node (node (node (lf 40133852209159) (lf 1008913529384468508) (lf 40133852209159) (lf 40133852209159)) (node (lf 11142328842871013457934) (lf 837765192095268910) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 53332555816989) (lf 882798991828877354) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018041) (lf 9003056020057410568204) (lf 17249018041) (lf 17249018041))) (node (node (lf 26939175854089) (lf 1080987068958376032) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816351084699) (lf 1135030259721961524) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 114362028589136) (lf 7852597349) (lf 7852597349)) (node (lf 1056889) (lf 936842186350526506) (lf 1056889) (lf 1056889))) (node (node (lf 6107144219) (lf 119856431841296) (lf 6107144219) (lf 6107144219)) (node (lf 57729259970569) (lf 122606955347976) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 1062963868517261392) (lf 16846266603) (lf 16846266603)) (node (lf 3326259) (lf 891820490707484740) (lf 3326259) (lf 3326259))) (node (node (lf 15100813457) (lf 10469408796) (lf 15100813457) (lf 15100813457)) (node (lf 12470404365078690807826) (lf 860280997248581652) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153054011597586640) (lf 111055640854536) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3309929)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 117658213859356) (lf 127005875314855) (lf 127005875314855)) (node (lf 1810581) (lf 1004423673115541524) (lf 1810581) (lf 1810581)) (node (lf 13724918087124272316468) (lf 990899676335603720) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9597722763) (lf 1116999921649516590) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 113261375242286) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 107764957872176) (lf 794719) (lf 794719)) (node (lf 70926889558109) (lf 8117450179329202356244) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5570207763) (lf 8264843985735028801552) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 16107044936) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 945863686705791044) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 1098976173398310960) (lf 3178761) (lf 3178761))) (node (node (lf 51129237020685) (lf 837765192095219736) (lf 51129237020685) (lf 51129237020685)) (node (lf 43435743043599) (lf 122609640030216) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517101) (lf 1099005865245966440) (lf 16980517101) (lf 16980517101)) (node (lf 3227975) (lf 1099008063799459948) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 107212047810576) (lf 872488965) (lf 872488965)) (node (lf 1333122667527872550) (lf 783718698971414568) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 9076798001593970114710) (lf 105015709843494) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206980094170578948) (lf 1080971125167358006) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7852171315) (lf 9298276001523035996206) (lf 7852171315) (lf 7852171315)) (node (lf 15101305041) (lf 129755190755376) (lf 15101305041) (lf 15101305041)) (node (lf 1139548161054703836) (lf 8560054953404329705510) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10182836931263069331474) (lf 783705504831881232) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11953940559313576148996) (lf 136353804124246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 945864779774967878) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 945864778902454320) (lf 3326229) (lf 3326229))) (node (node (lf 778263) (lf 14362001432) (lf 778263) (lf 778263)) (node (lf 1712209) (lf 1004393985764278284) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 81367081844744) (lf 16040911023) (lf 16040911023)) (node (lf 3342673) (lf 9003074065242245660740) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764803079) (lf 113262784528408) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 1008898681950765096) (lf 15772115115) (lf 15772115115)) (node (lf 138003542139035) (lf 1062940778773078054) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130805) (lf 936849886958714892) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956875) (lf 15033983072) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 15033172020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 1044957721042681906) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 936849888703545382) (lf 2056383) (lf 2056383))) (node (node (lf 12282159239) (lf 9297978747454954586128) (lf 12282159239) (lf 12282159239)) (node (lf 963883583311200390) (lf 9298276037806919712880) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 1044946177043005514) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424553) (lf 1062977062656868400) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 8855193845887406506012) (lf 1318945) (lf 1318945)) (node (lf 123709085573265) (lf 1004423672578670604) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107241) (lf 1062940778772611080) (lf 132507192107241) (lf 132507192107241)) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 107213658587176) (lf 22541666230281) (lf 22541666230281)) (node (lf 855780147877691534) (lf 1080959575597154350) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567305453124927516) (lf 945860936517435434) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8389615731) (lf 9002776801278559600660) (lf 8389615731) (lf 8389615731))) (node (node (lf 44533509398541) (lf 1135039060579942512) (lf 44533509398541) (lf 44533509398541)) (node (lf 1126004372998078634) (lf 12214403126) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 120959098355804) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 9002812842170206535722) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 138548129792016) (lf 10537361555) (lf 10537361555)) (node (lf 58829979607051) (lf 105015306240008) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943787) (lf 1044957723190165586) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 1062957276547874884) (lf 3522871) (lf 3522871))) (node (node (lf 417827) (lf 1008892084880834588) (lf 417827) (lf 417827)) (node (lf 14698602707) (lf 81370236190740) (lf 14698602707) (lf 14698602707)) (node (lf 7718199347) (lf 127550328537096) (lf 7718199347) (lf 7718199347)) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 127005338427527) (lf 136349911810076) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443482309) (lf 1062930883168428052) (lf 16443482309) (lf 16443482309)) (node (lf 16712114419) (lf 936857579513495560) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476787339) (lf 4832264227) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 136351119769646) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843423) (lf 122608834625584) (lf 1843423) (lf 1843423)) (node (lf 8389501021) (lf 8560181044298291658772) (lf 8389501021) (lf 8389501021))) (node (node (lf 10403094675) (lf 6420223621556246741008) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 1080981565829988424) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1004423676336767044) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 114361557975088) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 1080959575597105176) (lf 121506572230797) (lf 121506572230797)) (node (lf 131405666967755) (lf 127556167467016) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 1099008059235991647) (lf 7584211023) (lf 7584211023)) (node (lf 3244363) (lf 8560181070686570725444) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 927848735286345744) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 8264925063722461151272) (lf 128105521160359) (lf 128105521160359)) (node (lf 2040033) (lf 1004410480183771174) (lf 2040033) (lf 2040033)) (node (lf 16577880247) (lf 828753600296828940) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 1080971125435793466) (lf 10537246859) (lf 10537246859)) (node (lf 1396180759362289702) (lf 12482723892) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9445746397716005126304) (lf 134148203995184) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1056863) (lf 891803990382477350) (lf 1056863) (lf 1056863))) (node (node (lf 10537312403) (lf 8855220860888101011472) (lf 10537312403) (lf 10537312403)) (node (lf 47834058006599) (lf 138553095848026) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820840) (lf 1044943978019749958) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490073) (lf 936859778536783920) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 16643981336) (lf 1319055) (lf 1319055)) (node (lf 62128917192783) (lf 122604942131212) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 990873288056143880) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 9003056051943247773766) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 138551552344088) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422538) (lf 123156577386536) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 138003407790235) (lf 1099000915765919782) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130745) (lf 7305793435686459179020) (lf 16712130745) (lf 16712130745))) (node (node (lf 11745222795) (lf 1008919579315667022) (lf 11745222795) (lf 11745222795)) (node (lf 136351858475176) (lf 1008919572671742004) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990887) (lf 107764958822468) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 8560226090190170095654) (lf 1958111) (lf 1958111))) (node (node (lf 13745439023113) (lf 8855274904083629555728) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453701) (lf 105013292728328) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 1062972121162809418) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 1098979476094484530) (lf 3309867) (lf 3309867))) (node (node (lf 2214797329) (lf 95667980976156) (lf 2214797329) (lf 2214797329)) (node (lf 123159329751184) (lf 1062926485121916940) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507057856721) (lf 882798990016725000) (lf 132507057856721) (lf 132507057856721)) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 1008913530189774888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8781505959233624260750) (lf 9150404811357684154414) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101305051) (lf 1044940128319766570) (lf 15101305051) (lf 15101305051)) (node (lf 16980599027) (lf 909808493555744788) (lf 16980599027) (lf 16980599027))) (node (node (lf 82209907429036952849072136) (lf 783705503086870544) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 483381) (lf 12482838586) (lf 483381) (lf 483381)) (node (lf 1908965) (lf 129755191378028) (lf 1908965) (lf 1908965)) (node (lf 17249018081) (lf 990893084500525098) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627475) (lf 8855446040869469945872) (lf 12550627475) (lf 12550627475)) (node (lf 12175328519691862294538) (lf 107764957872136) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224444023324234301610) (lf 1099000918718709842) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 990900782021443654) (lf 3473729) (lf 3473729))) (node (node (lf 15302197380) (lf 8264961085922410414108) (lf 15302197380) (lf 15302197380)) (node (lf 133605092909203) (lf 122607895740436) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 1062947375842476040) (lf 16443662515) (lf 16443662515)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 9298086840443081441308) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1761367) (lf 1099000914557960212) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 1044949469739221000) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 117660831105076) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 8855401021365870575662) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843297) (lf 115461539381296) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 8560226080294565445652) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161207443) (lf 92368640737296) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 117661569302606) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1062957277017636932) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 134152767569968) (lf 3326221) (lf 3326221))) (node (node (lf 720662262378037388) (lf 131948911951896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 131405532717255) (lf 129749620613128) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 76969035268104) (lf 7449731119) (lf 7449731119)) (node (lf 3440975) (lf 7748569367438147846212) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221601413) (lf 1116999919636250640) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 11274715176) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51133398278171) (lf 945847187588923430) (lf 51133398278171) (lf 51133398278171)) (node (lf 2039929) (lf 936825693676109836) (lf 2039929) (lf 2039929))) (node (node (lf 10537246853) (lf 1597512) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957911) (lf 1135009369000722484) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 882810542271004722) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 1044926379994775590) (lf 2105595) (lf 2105595))) (node (node (lf 1677910035) (lf 837748699420852240) (lf 1677910035) (lf 1677910035)) (node (lf 98531217785703672605851654) (lf 136355548954736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 1062972120894373958) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 990906273405468720) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 1008923970718318616) (lf 1269903) (lf 1269903)) (node (lf 53331750363153) (lf 882810539720867852) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695729) (lf 765703198936973320) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490135) (lf 8707908158857985982556) (lf 3490135) (lf 3490135)))) (node (node (node (lf 891803995751956615) (lf 878304192388087836) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1941645) (lf 8855401018067335692328) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029609626) (lf 860285396771553322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114409) (lf 8560181039900245147660) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892968591) (lf 1080981571400237142) (lf 13892968591) (lf 13892968591)) (node (lf 16644513960) (lf 1080981565829988404) (lf 16644513960) (lf 16644513960)) (node (lf 1990851) (lf 108863999959110) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 9003056034351061729318) (lf 8658067553) (lf 8658067553))) (node (node (lf 1261025489527685128) (lf 1080943082922901520) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 44535120453641) (lf 91265840758792) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960523) (lf 990906273606893648) (lf 7449960523) (lf 7449960523)) (node (lf 3506479) (lf 9003001997752602951730) (lf 3506479) (lf 3506479))) (node (node (lf 6509830161) (lf 9150368772665060474908) (lf 6509830161) (lf 6509830161)) (node (lf 131956429430928) (lf 1099000914021089292) (lf 131956429430928) (lf 131956429430928)) (node (lf 1153054011731837160) (lf 97859890708488) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3309923))) (node (node (node (lf 1138699) (lf 878301994572759086) (lf 1138699) (lf 1138699)) (node (lf 3288719377) (lf 8855274920576303972398) (lf 3288719377) (lf 3288719377)) (node (lf 14832853149) (lf 1098983323848310826) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 1062930883168043028) (lf 16846315739) (lf 16846315739))) (node (node (lf 114358941237388) (lf 1134986279256260624) (lf 114358941237388) (lf 114358941237388)) (node (lf 8389091381) (lf 136351925076026) (lf 8389091381) (lf 8389091381)) (node (lf 16443547845) (lf 134152767570015) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 8560181056392919564330) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 783712100156669976) (lf 14698373275) (lf 14698373275)) (node (lf 1053962173398212802) (lf 108858027065352) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1639378441600868458) (lf 1062970465587028060) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178821) (lf 936859785516154954) (lf 3178821) (lf 3178821))) (node (node (lf 88858040197222780681601030) (lf 8264979100320919928860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 2007251) (lf 891794096455729172) (lf 2007251) (lf 2007251)) (node (lf 16846315699) (lf 111063023042568) (lf 16846315699) (lf 16846315699)) (lf 3506545))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 1008892084880998428) (lf 96218610196615) (lf 96218610196615)) (node (lf 16443400341) (lf 1004417076045676564) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867109) (lf 134152767569928) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2885804043) (lf 963877534318641198) (lf 2885804043) (lf 2885804043)) (node (lf 62125695639569) (lf 1080959575597318190) (lf 62125695639569) (lf 62125695639569)) (node (lf 16980353181) (lf 12819300400) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 990893083024130068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1543675923) (lf 702640711539064848) (lf 1543675923) (lf 1543675923)) (node (lf 8389042205) (lf 14362001480) (lf 8389042205) (lf 8389042205)) (node (lf 7986815079) (lf 909834883244310596) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 990889780730806320) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 11274616856) (lf 51129237069845) (lf 51129237069845)) (node (lf 1695823) (lf 114355585286152) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 1062977068226936936) (lf 16980484331) (lf 16980484331)) (node (lf 3342661) (lf 1062970470687408220) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 878287698908119056) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 783718697629237288) (lf 57727649128487) (lf 57727649128487)) (node (lf 16577650899) (lf 122606686961702) (lf 16577650899) (lf 16577650899)) (node (lf 8121147447) (lf 1099005860212703240) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 107214598111286) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133053390676114) (lf 9298167915131978907694) (lf 133053390676114) (lf 133053390676114)) (node (lf 12987084341976450695200) (lf 122610311200816) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975724) (lf 9003056024455457079316) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1220629) (lf 783705503489703952) (lf 1220629) (lf 1220629)) (node (lf 1459221259681833026) (lf 119861129461846) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 62129454227497) (lf 1099000917779185732) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178773) (lf 1062957271447273520) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489035404) (lf 123151745351704) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8781650092566125297806) (lf 666609717040283660) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 990868890009567240) (lf 16040943823) (lf 16040943823)) (node (lf 3244369) (lf 8560280149878373056580) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1006706695) (lf 107214597963800) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 100066832859176) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139091) (lf 1044926379995160614) (lf 138003542139091) (lf 138003542139091)) (node (lf 1693423836756623464) (lf 9002812825677532119052) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5301723147) (lf 131954482479176) (lf 5301723147) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 138546787188788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876579) (lf 990896933328093234) (lf 876579) (lf 876579)) (node (lf 2056439) (lf 9002812839971183280166) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 1134986279256490000) (lf 5838921751) (lf 5838921751)) (node (lf 127007486173319) (lf 8265123247394833252438) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803241) (lf 1004418179181199434) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309863) (lf 1044956066809086000) (lf 3309863) (lf 3309863))) (node (node (lf 1564815) (lf 756690504137375772) (lf 1564815) (lf 1564815)) (node (lf 12396716473473078771728) (lf 945832893937762316) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991998988336) (lf 945847186716147720) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3293533))) (node (node (node (lf 13745036271621) (lf 1080971123422527516) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328842871013425166) (lf 95662343880750) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 68725718605853) (lf 1004410480452206634) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712016057) (lf 747678905225494548) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143082815497) (lf 1117015865977405536) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001260109995) (lf 1135039055815114804) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 114361558098000) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 990885382684278826) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644171) (lf 123154966773776) (lf 3959644171) (lf 3959644171)) (node (lf 57729796874249) (lf 12818186248) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 990907373118521426) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 936856486981271620) (lf 3359031) (lf 3359031))) (node (node (lf 123156108116112) (lf 927827290380206108) (lf 123156108116112) (lf 123156108116112)) (node (lf 12470512451469747699730) (lf 765693306889125908) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1990771) (lf 114354578391048) (lf 1990771) (lf 1990771)) (lf 3178861)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 127004935774343) (lf 119857237147676) (lf 127004935774343) (lf 127004935774343)) (node (lf 2007237) (lf 1044940126843371540) (lf 2007237) (lf 2007237)) (node (lf 13724936101522781798452) (lf 1044942872669356040) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10403029131) (lf 1135014320159031342) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 117659421818926) (lf 32439284441139) (lf 32439284441139)) (node (lf 778331) (lf 107758515421232) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 8560172037099036901396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422773267) (lf 8855139796094808195088) (lf 3422773267) (lf 3422773267)) (node (lf 1056817) (lf 16643981384) (lf 1056817) (lf 1056817)) (node (lf 16040927463) (lf 945863680263340100) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 107764488110128) (lf 3211529) (lf 3211529))) (node (node (lf 6241361941) (lf 95662343831576) (lf 6241361941) (lf 6241361941)) (node (lf 100949364644900102929465358) (lf 120959097602056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 1099005860212703327) (lf 16980484325) (lf 16980484325)) (node (lf 3293511) (lf 7674737355146901635140) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 878301992559493136) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331929608) (lf 95668786282536) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1843415) (lf 122607895887910) (lf 1843415) (lf 1843415)) (node (lf 16712130775) (lf 8559955859918876213260) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206980094371930116) (lf 1135014320695902262) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 64324987412501) (lf 1008906378532012084) (lf 64324987412501) (lf 64324987412501)) (node (lf 17248821469) (lf 129749620613168) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609204256988) (lf 801731996492890150) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10182836929063844724740) (lf 95667175669776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1459221259480481796) (lf 138552827412566) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129453998121) (lf 1004418178912763974) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375385) (lf 990900775847247920) (lf 3375385) (lf 3375385))) (node (node (lf 10551960966120767406094) (lf 14630469656) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 53331750412361) (lf 860280996711710732) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040714415) (lf 101165002031112) (lf 16040714415) (lf 16040714415)) (node (lf 3162451) (lf 8560226107782356140102) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764917767) (lf 117660831105048) (lf 4764917767) (lf 4764917767)) (node (lf 15771984011) (lf 113260972589096) (lf 15771984011) (lf 15771984011)) (node (lf 138003407855819) (lf 1062972118746890278) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 990893082487259148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 16107044916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1062954527366152242) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 1044936279760633894) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 837748700360425488) (lf 14429642887) (lf 14429642887)) (node (lf 1035941177349128326) (lf 134153237332063) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 1044946171204460618) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162411) (lf 1099005860212703280) (lf 3162411) (lf 3162411))) (node (node (lf 2214830105) (lf 783712100559470620) (lf 2214830105) (lf 2214830105)) (node (lf 132505178595473) (lf 1044940126306500620) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 1098969576328445960) (lf 132507192107217) (lf 132507192107217)) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 11274838056) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176664260774) (lf 1135002771930906670) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12839492374438441861148) (lf 1004418177033715754) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615723) (lf 801722100888240148) (lf 8389615723) (lf 8389615723))) (node (node (lf 44533509398537) (lf 1135043458626453624) (lf 44533509398537) (lf 44533509398537)) (node (lf 1126004372998078618) (lf 117659958689846) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906709733) (lf 122610311954524) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 882806693443436586) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 8043744265628499492880) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519692063694914) (lf 122607492284424) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 1062964968028889170) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 1098986073566904388) (lf 3350935) (lf 3350935))) (node (node (lf 1384581) (lf 1080949679992504348) (lf 1384581) (lf 1384581)) (node (lf 16309215443) (lf 122605479002132) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 129749620228104) (lf 16577896691) (lf 16577896691)) (lf 3309933)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 127005875298439) (lf 138548935098396) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443482261) (lf 1062972117538930708) (lf 16443482261) (lf 16443482261)) (node (lf 16980549875) (lf 1044943972181000200) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624270987) (lf 13086818356) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 138550143057966) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827035) (lf 111057050353712) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 9002902902068126203924) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013707411) (lf 756683905725431824) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 1008926169741606984) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1044942878508122180) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 120958627840048) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 1116988373152940056) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912858300559) (lf 127550328922120) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 1099008066416705644) (lf 7584210991) (lf 7584210991)) (node (lf 3260747) (lf 8707755023276515573828) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630683653) (lf 963877532305375248) (lf 4630683653) (lf 4630683653)) (node (lf 15637881001) (lf 8855220874082240544808) (lf 15637881001) (lf 15637881001)) (node (lf 16644833494) (lf 1004411579695415334) (lf 16644833494) (lf 16644833494)) (node (lf 16577781975) (lf 8560036924712169029644) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 1135014320964337722) (lf 86321394720901) (lf 86321394720901)) (node (lf 1396180759362289686) (lf 963872580610506804) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 843877) (lf 134155384815664) (lf 843877) (lf 843877)) (node (lf 974959) (lf 936839987327270950) (lf 974959) (lf 974959))) (node (node (lf 10537312389) (lf 9150368766067990708240) (lf 10537312389) (lf 10537312389)) (node (lf 47834057990151) (lf 131956428636256) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807456308923179341512744) (lf 1044943972181205062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522841) (lf 1044946171204288560) (lf 3522841) (lf 3522841))) (node (node (lf 1564833) (lf 16912449560) (lf 1564833) (lf 1564833)) (node (lf 53331750412305) (lf 1004400582834143244) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913457) (lf 1044916484389896200) (lf 62129856913457) (lf 62129856913457)) (node (lf 3293523) (lf 8560235120479169036368) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208417415) (lf 756690501989851164) (lf 11208417415) (lf 11208417415)) (node (lf 1400973) (lf 131952670539816) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029675210) (lf 105014769352746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 7674728317161321299980) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706443) (lf 1080977173353726030) (lf 13892706443) (lf 13892706443)) (node (lf 16644513974) (lf 1080977167783411764) (lf 16644513974) (lf 16644513974)) (node (lf 1892547) (lf 107764488331332) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 8707800042780114944038) (lf 1958079) (lf 1958079))) (node (node (lf 18143619751945) (lf 9297996761853464100880) (lf 18143619751945) (lf 18143619751945)) (node (lf 57729259987013) (lf 81370235961352) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 1099000918181838922) (lf 7449976939) (lf 7449976939)) (node (lf 3326251) (lf 9002893911361545863218) (lf 3326251) (lf 3326251))) (node (node (lf 270361) (lf 7895990175650529263644) (lf 270361) (lf 270361)) (node (lf 131955422773392) (lf 1062972117002059788) (lf 131955422773392) (lf 131955422773392)) (node (lf 141303419347153) (lf 891806189405683720) (lf 141303419347153) (lf 141303419347153)) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 1080971124227833896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719401) (lf 9297978763947629002798) (lf 3288719401) (lf 3288719401)) (node (lf 139103322218715) (lf 1062954526829281322) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 936830091722620948) (lf 16980599019) (lf 16980599019))) (node (node (lf 114908697059469) (lf 79168327057424) (lf 114908697059469) (lf 114908697059469)) (node (lf 483357) (lf 1135009369000837178) (lf 483357) (lf 483357)) (node (lf 16443613413) (lf 129754720993375) (lf 16443613413) (lf 16443613413)) (node (lf 17248952545) (lf 7305793452179133595690) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111123) (lf 9150666003643397701648) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385788735498) (lf 107758515421192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1044956072647655516) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 1044943977549987910) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 9297978754052024352796) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 882810540257738772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 1098976173398310920) (lf 16577880275) (lf 16577880275)) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999046) (lf 8265105201110486532124) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12618104422856248672326) (lf 860280998456541222) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549861) (lf 1062963868517138440) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 119859854393396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 9150548926545760272430) (lf 133603213598867) (lf 133603213598867)) (node (lf 70925010313297) (lf 115455096930352) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719069) (lf 8707800032884510294036) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013756563) (lf 8264898028930557345808) (lf 12013756563) (lf 12013756563)) (node (lf 1630403) (lf 119860592590926) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1062957271447494724) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 891820483057057840) (lf 3375377) (lf 3375377))) (node (node (lf 8117288054694580748428) (lf 138546787024920) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 113813078204559) (lf 129757338238984) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 101164465094664) (lf 16175194347) (lf 16175194347)) (node (lf 3457359) (lf 8560226106682844512324) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1220741) (lf 1135014318145765392) (lf 1220741) (lf 1220741)) (node (lf 10994736881380318601250) (lf 981877083783725096) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 67626206978123) (lf 1004418176765280294) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440393833) (lf 990868890009862156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 702640716170477700) (lf 113262784528456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669491) (lf 589876) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 1004410480989077554) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 1062940778772693030) (lf 2105591) (lf 2105591))) (node (node (lf 3691192343) (lf 79169669464080) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821732469624815622) (lf 138554572243056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 1098987168514957382) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 1044949469739221040) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 1117015860944044056) (lf 1564827) (lf 1564827)) (node (lf 62127843385361) (lf 882782499154460684) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722499121) (lf 91262686642184) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539287) (lf 9003074085033454960744) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13745036271623) (lf 107212853280796) (lf 13745036271623) (lf 13745036271623)) (node (lf 15839084684) (lf 8855446054063609479208) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956382669815962) (lf 1004400584847409194) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 8560226075896518934540) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7600842263877932630150) (lf 1135024766928781398) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 1135024762163740724) (lf 1531963) (lf 1531963)) (node (lf 1089999768121016514) (lf 122608835559494) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1056893) (lf 101166478655530) (lf 1056893) (lf 1056893))) (node (node (lf 1261025489527668744) (lf 1134986279256653840) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 57729259986953) (lf 122606686879752) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266891) (lf 1004423677142073424) (lf 8255266891) (lf 8255266891)) (node (lf 3244337) (lf 8707908135768241799218) (lf 3244337) (lf 3244337))) (node (node (lf 794657) (lf 9297942725255005323292) (lf 794657) (lf 794657)) (node (lf 1728595) (lf 860278798225293332) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 12348424200) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3342691))) (node (node (node (lf 1006739467) (lf 878304193596047406) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 9297996778346138517550) (lf 7583703087) (lf 7583703087)) (node (lf 139103053766813) (lf 1098971775352168490) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 1098959680723877908) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155233932) (lf 6420169578360718196752) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8389091357) (lf 138550948364346) (lf 8389091357) (lf 8389091357)) (node (lf 2007269) (lf 134155385372788) (lf 2007269) (lf 2007269)) (node (lf 3195139) (lf 8560226092389193351210) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 85765396856856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 981897982089117834) (lf 122608834625544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1639378441399517284) (lf 1062972122370768988) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195205) (lf 1044949475108126800) (lf 3195205) (lf 3195205))) (node (node (lf 88859811084653856798556166) (lf 8855274910680699322396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728661) (lf 1004411578487455764) (lf 1728661) (lf 1728661)) (node (lf 16309182643) (lf 114361557975048) (lf 16309182643) (lf 16309182643)) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 1080949679992668188) (lf 127005338443943) (lf 127005338443943)) (node (lf 1810629) (lf 1004418175557320724) (lf 1810629) (lf 1810629)) (node (lf 68727597867061) (lf 891820483057057800) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2885902347) (lf 1008913530592428078) (lf 2885902347) (lf 2885902347)) (node (lf 7583703057) (lf 1116988373153153070) (lf 7583703057) (lf 7583703057)) (node (lf 1135030266232520860) (lf 12348809264) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 1098979474081218580) (lf 2072701) (lf 2072701))) (node (node (lf 1812111379) (lf 85771570872336) (lf 1812111379) (lf 1812111379)) (node (lf 1564859) (lf 14630469704) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1004413780731969604) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 1044932977064558640) (lf 3326211) (lf 3326211))) (node (node (lf 51129505521677) (lf 1080956277062172696) (lf 51129505521677) (lf 51129505521677)) (node (lf 44535523139655) (lf 122609505796104) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091621) (lf 1062977062656868447) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 1098999267706437724) (lf 3162439) (lf 3162439)))) (node (node (node (lf 873778601320824964) (lf 878294295977984016) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57727112241161) (lf 6715398561528040243240) (lf 57727112241161) (lf 57727112241161)) (node (lf 16577650887) (lf 860285396503117862) (lf 16577650887) (lf 16577650887)) (node (lf 7986667575) (lf 666609713886167052) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206973497100812292) (lf 13087719478) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1089973376620322962) (lf 9150666020136072118318) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 106390194929471084095471648) (lf 127556167467056) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606975708) (lf 9003074038853966594068) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 29139004497941) (lf 6715398548333900709904) (lf 29139004497941) (lf 29139004497941)) (node (lf 1459205866317692932) (lf 123159664394326) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66527500738633) (lf 1004413780866187334) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277077) (lf 1098986069003108400) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 138546787188760) (lf 778273) (lf 778273)) (node (lf 8781650092566125265038) (lf 1004384090159480844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 1044912086343319560) (lf 16040943791) (lf 16040943791)) (node (lf 3260753) (lf 8707908145663846449220) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1543577607) (lf 13086818328) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 102265856147496) (lf 15772016811) (lf 15772016811)) (node (lf 138003542139083) (lf 1044957720237375526) (lf 138003542139083) (lf 138003542139083)) (node (lf 1693423836756607080) (lf 882806691430170636) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5301723143) (lf 13826023502) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 14362001460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 1004423675128807474) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 882806693175001126) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 100065222246416) (lf 12282159251) (lf 12282159251)) (node (lf 127008023044231) (lf 9150566962934502342742) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621465828) (lf 990902975072010314) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326247) (lf 1062970465587003440) (lf 3326247) (lf 3326247))) (node (node (lf 1826959) (lf 92369446043676) (lf 1826959) (lf 1826959)) (node (lf 101553901350691461298454544) (lf 1004418175020449804) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111225898279995991730552880) (lf 990883183660941320) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342685))) (node (node (node (lf 40133315338245) (lf 1135014318951071772) (lf 40133315338245) (lf 40133315338245)) (node (lf 11142328842320922066958) (lf 11677368366) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 68725987057693) (lf 1004411579963850794) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 8560036929110215540756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 26939175837705) (lf 1135030264486920288) (lf 26939175837705) (lf 26939175837705)) (node (lf 138001260109979) (lf 102266795671606) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 115461540216914) (lf 7852630117) (lf 7852630117)) (node (lf 1056881) (lf 1044928579018031146) (lf 1056881) (lf 1056881))) (node (node (lf 6107127819) (lf 131951059927056) (lf 6107127819) (lf 6107127819)) (node (lf 58829979639883) (lf 6375735304) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 1004423677276291154) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 990899682509815876) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 963856087936040988) (lf 319523) (lf 319523)) (node (lf 12470512453668770955282) (lf 1004396185324437524) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679251) (lf 115454224236552) (lf 7852679251) (lf 7852679251)) (lf 3195245)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 100617059360903) (lf 123155772080156) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613973) (lf 1044916484390510612) (lf 1613973) (lf 1613973)) (node (lf 13724936103172250566708) (lf 1062957271447273480) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11476770955) (lf 107214597963828) (lf 11476770955) (lf 11476770955)) (node (lf 63225610002451) (lf 123156980039726) (lf 63225610002451) (lf 63225610002451)) (node (lf 778327) (lf 122608700391472) (lf 778327) (lf 778327)) (node (lf 8389566573) (lf 8707745989688981749780) (lf 8389566573) (lf 8389566573))) (node (node (lf 5570453523) (lf 9150287701274697891856) (lf 5570453523) (lf 5570453523)) (node (lf 175930450772000) (lf 16912449608) (lf 175930450772000) (lf 175930450772000)) (node (lf 16577798375) (lf 1004418178778546244) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 108863999754288) (lf 3293449) (lf 3293449))) (node (node (lf 6241361933) (lf 11677319192) (lf 6241361933) (lf 6241361933)) (node (lf 100949364644900102929432590) (lf 120952655151112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 1099005867393450088) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342663) (lf 7748524331441874059332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 878304191582781456) (lf 4630585349) (lf 4630585349)) (node (lf 12416524455) (lf 7600842277067709333544) (lf 12416524455) (lf 12416524455)) (node (lf 2040023) (lf 882810541465698342) (lf 2040023) (lf 2040023)) (node (lf 16712130743) (lf 9002677717688710758412) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720907) (lf 107214866546746) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852171285) (lf 1080963973643681844) (lf 7852171285) (lf 7852171285)) (node (lf 17248821457) (lf 129757338239024) (lf 17248821457) (lf 17248821457)) (node (lf 1056887) (lf 101166210220070) (lf 1056887) (lf 1056887))) (node (node (lf 10182836931262867980292) (lf 7895990169053459496976) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 125357547602052) (lf 123159932829786) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500509225) (lf 990900776048754758) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424537) (lf 1044943972181000240) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 15033171992) (lf 1319067) (lf 1319067)) (node (lf 62127843434569) (lf 105012756086796) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855513644349823500462) (lf 882786895388639240) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195219) (lf 8560280150977884684358) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4765048839) (lf 123158389325848) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 117659019165736) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410684874907) (lf 1098983323579875366) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130793) (lf 1044936278015803404) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745239183) (lf 16644595832) (lf 11745239183) (lf 11745239183)) (node (lf 136901614297257) (lf 16643981364) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876163) (lf 1062972119552196658) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 1062950678270148646) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 102264245534736) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575395639430) (lf 105012755791880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465768) (lf 1044957722653294666) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3195179) (lf 1099008059235991600) (lf 3195179) (lf 3195179))) (node (node (lf 2214830097) (lf 6862972507520915324956) (lf 2214830097) (lf 2214830097)) (node (lf 132506252353681) (lf 1044957718492545036) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 93461709930504) (lf 132507192074449) (lf 132507192074449)) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 927848736896958504) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664260750) (lf 819750794525327406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1567320846287716380) (lf 990896932791222314) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389615707) (lf 101165002260500) (lf 8389615707) (lf 8389615707))) (node (node (lf 82209907356971112272592904) (lf 702640708586242064) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1126004372998013082) (lf 123157516910646) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443580645) (lf 127556168122472) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 909828291207708714) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 8855401004873196158992) (lf 12550643867) (lf 12550643867)) (node (lf 12175256455500754599946) (lf 12819300360) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 1062972121699680338) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 909835988728627270) (lf 3375425) (lf 3375425))) (node (node (lf 1876137) (lf 1134992876326256668) (lf 1876137) (lf 1876137)) (node (lf 14430134419) (lf 1004400583371014164) (lf 14430134419) (lf 14430134419)) (node (lf 16846332147) (lf 134148203610120) (lf 16846332147) (lf 16846332147)) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 819750800968704134) (lf 7896134290838605381660) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16443285653) (lf 1098983322371915796) (lf 16443285653) (lf 16443285653)) (node (lf 139104933028069) (lf 1062958370958917640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 1597492) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 9150512897748741242926) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827031) (lf 122609103093808) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 8560199058696801173524) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161191059) (lf 6715371526736136437776) (lf 14161191059) (lf 14161191059)) (node (lf 614467) (lf 1135030259721961544) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1044942872669577284) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 127555697705008) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 1135002771930857496) (lf 121506840682637) (lf 121506840682637)) (node (lf 131405666967751) (lf 127558314950664) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960527) (lf 666609712007053320) (lf 7449960527) (lf 7449960527)) (node (lf 3293515) (lf 9002902928456405270596) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 1008913528579162128) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237606) (lf 9150368779262130241576) (lf 127555698237606) (lf 127555698237606)) (node (lf 1794139) (lf 1004413778718703654) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 101164465389580) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940485) (lf 589859) (lf 9731940485) (lf 9731940485)) (node (lf 1396180759362191382) (lf 1008908577555300404) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 876645) (lf 105015709941810) (lf 876645) (lf 876645)) (node (lf 974943) (lf 945847186716229670) (lf 974943) (lf 974943))) (node (node (lf 85771907383428) (lf 9297942718657935556624) (lf 85771907383428) (lf 85771907383428)) (node (lf 98531217821735768226848834) (lf 136354475212896) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751456828358694338600) (lf 1044957722384859206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359007) (lf 1062960569982206000) (lf 3359007) (lf 3359007))) (node (node (lf 1826977) (lf 1008919572671741976) (lf 1826977) (lf 1826977)) (node (lf 62127843434513) (lf 105015709630476) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186217) (lf 1062930883167813640) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359063) (lf 8707908152260916215888) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 878297595318222876) (lf 13355901063) (lf 13355901063)) (node (lf 1941675) (lf 136350717116456) (lf 1941675) (lf 1941675)) (node (lf 8191345281055680184474) (lf 93464864096298) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018101) (lf 8117450174931155845132) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222791) (lf 1135020368882270286) (lf 11745222791) (lf 11745222791)) (node (lf 136351858475176) (lf 1135020364117164084) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990891) (lf 122608701341764) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 8560280133385698639910) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330320810210796666888) (lf 9664266256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 40136939708425) (lf 122605478772744) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 945870277333106768) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 9002902918560800620594) (lf 3359023) (lf 3359023))) (node (node (lf 6509830169) (lf 8264925057125391384604) (lf 6509830169) (lf 6509830169)) (node (lf 1080987069898670224) (lf 1098983321835044876) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419314385) (lf 936842186350477320) (lf 141303419314385) (lf 141303419314385)) (lf 3162467))) (node (node (node (lf 79791760605869319544422404) (lf 1135014319756378152) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189333009) (lf 102266258800686) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709890977949) (lf 1062942977796333610) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 990873288056373268) (lf 16980599003) (lf 16980599003))) (node (node (lf 114909770817677) (lf 9663873040) (lf 114909770817677) (lf 114909770817677)) (node (lf 1024059) (lf 123157785346106) (lf 1024059) (lf 1024059)) (node (lf 15906676933) (lf 129757338861676) (lf 15906676933) (lf 15906676933)) (node (lf 1157563659344281824) (lf 7674728333653995716650) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12550627467) (lf 9298239956233342550032) (lf 12550627467) (lf 12550627467)) (node (lf 129207314800843) (lf 122608700391432) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 1044956066809110620) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 1062958376059502662) (lf 3522881) (lf 3522881))) (node (node (lf 30239724216359) (lf 102265050841116) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810643) (lf 882786897200971796) (lf 1810643) (lf 1810643)) (node (lf 16577880243) (lf 107764488110088) (lf 16577880243) (lf 16577880243)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 9298167905236374257692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12618104422856248672278) (lf 765703202493775910) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135043461982863588) (lf 1098992666072973320) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 123158389325876) (lf 1155085) (lf 1155085)) (node (lf 102266796662930) (lf 9298122879135705120814) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555735073) (lf 122609640030256) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224653533) (lf 9002947938064399990804) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161240211) (lf 8855193839290336739344) (lf 14161240211) (lf 14161240211)) (node (lf 1663171) (lf 123159127523406) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1062972120760156228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 936856480001851440) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489084564) (lf 1008906378532012056) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 131405532717199) (lf 134153237331976) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 882782497342062600) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 8707800059272789360708) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221666949) (lf 107213658325016) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 1008898681950601256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398212635) (lf 990896932522786854) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122665) (lf 1044912086343614476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1171471) (lf 117660831105096) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 113254932742196) (lf 101717107859607) (lf 101717107859607)) (node (lf 843843) (lf 1004411580500721714) (lf 843843) (lf 843843)) (node (lf 2105583) (lf 1098969576328527910) (lf 2105583) (lf 2105583))) (node (node (lf 5838675991) (lf 9664102416) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768159698950) (lf 138555109113976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 1099000917913403462) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 1062963868517138480) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 1135039055815114776) (lf 1826971) (lf 1826971)) (node (lf 62128917192721) (lf 1004410478438940684) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 101166210138120) (lf 62129454063665) (lf 62129454063665)) (lf 3178845))) (node (node (node (lf 22541129293831) (lf 981870486713819164) (lf 22541129293831) (lf 22541129293831)) (node (lf 26941189349415) (lf 9298239969427482083368) (lf 26941189349415) (lf 26941189349415)) (node (lf 1810525) (lf 105015709876266) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 8707800028486463782924) (lf 16712114361) (lf 16712114361))) (node (node (lf 1187857) (lf 1008926176385433690) (lf 1187857) (lf 1187857)) (node (lf 3959840811) (lf 1008926169741606964) (lf 3959840811) (lf 3959840811)) (node (lf 1876069) (lf 111063493705802) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 882798990016774186) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269787) (lf 113259361976336) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 105014769303560) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181262891) (lf 1044949469739343952) (lf 7181262891) (lf 7181262891)) (node (lf 3326257) (lf 9003056040948131495986) (lf 3326257) (lf 3326257))) (node (node (lf 10805813393) (lf 837755296490618908) (lf 10805813393) (lf 10805813393)) (node (lf 50033618214931) (lf 747678908379611156) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837136) (lf 107756703318024) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3178857))) (node (node (node (lf 1812045835) (lf 107214061240366) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688721) (lf 11677532206) (lf 62125695688721) (lf 62125695688721)) (node (lf 16980386013) (lf 1099000916034355242) (lf 16980386013) (lf 16980386013)) (node (lf 16846250203) (lf 828760197903564820) (lf 16846250203) (lf 16846250203))) (node (node (lf 114359947894926) (lf 702640710196887568) (lf 114359947894926) (lf 114359947894926)) (node (lf 434205) (lf 9298167921729048674362) (lf 434205) (lf 434205)) (node (lf 1876165) (lf 891820484734795844) (lf 1876165) (lf 1876165)) (node (lf 3219847) (lf 101167015542832) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 10469212184) (lf 1286173) (lf 1286173)) (node (lf 1053955576127045770) (lf 111063492804616) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1639378441600868452) (lf 1098999268176199772) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227973) (lf 1062963873617641552) (lf 3227973) (lf 3227973))) (node (node (lf 88859811120682653817520134) (lf 9297996768450533867548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443482323) (lf 909808494965243924) (lf 16443482323) (lf 16443482323)) (node (lf 9224480056519836713138) (lf 120958627840008) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178869))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 113260167282716) (lf 100616656707719) (lf 100616656707719)) (node (lf 2007261) (lf 990873288258060308) (lf 2007261) (lf 2007261)) (node (lf 13724936103172250681444) (lf 936856480001851400) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033517067) (lf 1080971124630487086) (lf 5033517067) (lf 5033517067)) (node (lf 11216124826914795094032) (lf 1135002771931070510) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1826911) (lf 14966784048) (lf 1826911) (lf 1826911)) (node (lf 68727732084829) (lf 7305793440084505690132) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3422724115) (lf 7600761199080276983824) (lf 3422724115) (lf 3422724115)) (node (lf 1564855) (lf 15033172040) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 936856481008582724) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1062947375842476080) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 95661001654296) (lf 1946329101) (lf 1946329101)) (node (lf 61028197556295) (lf 115455096930312) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177957) (lf 1062977070374420584) (lf 16175177957) (lf 16175177957)) (node (lf 3211591) (lf 1062977067757174888) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 878297594512916496) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 6862972514117985091624) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430036119) (lf 1004400584578973734) (lf 14430036119) (lf 14430036119)) (node (lf 16712130803) (lf 828743704692031500) (lf 16712130803) (lf 16712130803))) (node (node (lf 1206980094371930122) (lf 1008913531129298998) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3557187605) (lf 9298239972726016966702) (lf 3557187605) (lf 3557187605)) (node (lf 12987084341976450596896) (lf 127550328922160) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153060609606910172) (lf 765703199339659302) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10182728842672787832836) (lf 6862972500923845558288) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11953940559313576148996) (lf 131955757547606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 936857580520210502) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 936857579513495600) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 13825064984) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 860278797688422412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 747678904554258440) (lf 16040911055) (lf 16040911055)) (node (lf 3293521) (lf 9003056050843736145988) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2617319431) (lf 1597464) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 11274879016) (lf 12550758539) (lf 12550758539)) (node (lf 121510733373595) (lf 1062954526560845862) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 909828289194442764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301985295) (lf 14362894422) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 14630469684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 1044940128856637490) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 909828290939273254) (lf 2056415) (lf 2056415))) (node (node (lf 14429642899) (lf 8855256889685120040976) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575865442498) (lf 9298239996915272777818) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9150666052579048063144) (lf 1004423676739420234) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375401) (lf 1098999263142838320) (lf 3375401) (lf 3375401))) (node (node (lf 8191210140627507527822) (lf 8264898035527627112476) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 132506252353743) (lf 990868890211549196) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279994892218925104) (lf 1044926379994693640) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 878297596123529256) (lf 40133852209157) (lf 40133852209157)) (node (lf 96218744414351) (lf 1008901980485484590) (lf 96218744414351) (lf 96218744414351)) (node (lf 1567320846489067610) (lf 1004413778987139114) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056315) (lf 9002758786880050085908) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 1117024662070427760) (lf 44531361882121) (lf 44531361882121)) (node (lf 855786745484361882) (lf 8855274924974350483510) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693637) (lf 122609640865874) (lf 7315693637) (lf 7315693637)) (node (lf 1056865) (lf 1062942977795948586) (lf 1056865) (lf 1056865))) (node (node (lf 6107389979) (lf 136349106503696) (lf 6107389979) (lf 6107389979)) (node (lf 50033081278475) (lf 14965669896) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 1044950569250971730) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 1044942878038360132) (lf 3506487) (lf 3506487))) (node (node (lf 352291) (lf 981870486713958428) (lf 352291) (lf 352291)) (node (lf 102158438020456222074355730) (lf 105013292957716) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 120952453464072) (lf 7852679219) (lf 7852679219)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 131951865233436) (lf 127005875364007) (lf 127005875364007)) (node (lf 2007189) (lf 1044957719029415956) (lf 2007189) (lf 2007189)) (node (lf 139104933028083) (lf 1098986069003108360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624254603) (lf 107214866432052) (lf 13624254603) (lf 13624254603)) (node (lf 63225878437907) (lf 131953073193006) (lf 63225878437907) (lf 63225878437907)) (node (lf 778319) (lf 108858027065392) (lf 778319) (lf 778319)) (node (lf 8389566557) (lf 9002893894868871446548) (lf 8389566557) (lf 8389566557))) (node (node (lf 10134659219) (lf 9297861653864642740240) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 981902372551442504) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 990899676537126980) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 111063023042608) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1008901980485435416) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912858300615) (lf 122610311200776) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 1099008064269221996) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 8117459212916736180292) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 107212047974416) (lf 1409392645) (lf 1409392645)) (node (lf 15637749927) (lf 7895990182247599030312) (lf 15637749927) (lf 15637749927)) (node (lf 16711950551) (lf 882796792805621798) (lf 16711950551) (lf 16711950551)) (node (lf 16577880279) (lf 747674507178983436) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940491) (lf 1008913531397734458) (lf 9731940491) (lf 9731940491)) (node (lf 1499191) (lf 102259413696564) (lf 1499191) (lf 1499191)) (node (lf 15101206689) (lf 134153237332016) (lf 15101206689) (lf 15101206689)) (node (lf 1056879) (lf 882796790993518630) (lf 1056879) (lf 1056879))) (node (node (lf 10182836931263069331460) (lf 8264925050528321617936) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1630279) (lf 131956025983066) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 1004423676470984774) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473689) (lf 1062958370958917680) (lf 3473689) (lf 3473689))) (node (node (lf 1319063) (lf 16107044888) (lf 1319063) (lf 1319063)) (node (lf 44535523123217) (lf 76972189679628) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974385) (lf 891794094777597960) (lf 1974385) (lf 1974385)) (node (lf 3227987) (lf 8707908146763358076998) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208351879) (lf 131954482479128) (lf 11208351879) (lf 11208351879)) (node (lf 129205167022219) (lf 119858042454056) (lf 129205167022219) (lf 129205167022219)) (node (lf 138003407855771) (lf 1098969576328912934) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 1062950676525318156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892722831) (lf 16912449571) (lf 13892722831) (lf 13892722831)) (node (lf 12416630952) (lf 16912449588) (lf 12416630952) (lf 12416630952)) (node (lf 1925351) (lf 1099000916571226162) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 8560172046994641551398) (lf 2023615) (lf 2023615))) (node (node (lf 963870385950048390) (lf 7896044212248988041232) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466157489704943750) (lf 122604941836296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621449384) (lf 1062960569982378058) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3244331) (lf 936849889508851762) (lf 3244331) (lf 3244331))) (node (node (lf 270365) (lf 783712101901647900) (lf 270365) (lf 270365)) (node (lf 131956429430990) (lf 1062954524816015372) (lf 131956429430990) (lf 131956429430990)) (node (lf 141303419347177) (lf 101166478606344) (lf 141303419347177) (lf 141303419347177)) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 963877533915988008) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176664227982) (lf 8855256906177794457646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1567320846489067548) (lf 1004423674591936554) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8255135803) (lf 882786895388868628) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907429036952849072140) (lf 756683904919994384) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9224227823600260169882) (lf 131953610063926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 127558315606120) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 936849888971980842) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698127515) (lf 9298122862643030704144) (lf 14698127515) (lf 14698127515)) (node (lf 12175328513094792527882) (lf 14966784008) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 1098993765584724050) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 936857586492899398) (lf 3440961) (lf 3440961))) (node (node (lf 1876101) (lf 100066027552796) (lf 1876101) (lf 1876101)) (node (lf 16309248211) (lf 105015709696020) (lf 16309248211) (lf 16309248211)) (node (lf 16443662547) (lf 1044932977064558600) (lf 16443662547) (lf 16443662547)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 1035927981531660455) (lf 8265069172313467502620) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1098999269451923604) (lf 1098959680724262932) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980582645) (lf 1098987168514752520) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624369291) (lf 113262784528436) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 9298086850338686091310) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827023) (lf 114355585286192) (lf 1827023) (lf 1827023)) (node (lf 139105067180253) (lf 9002920916466635718676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013723795) (lf 756683907067609104) (lf 12013723795) (lf 12013723795)) (node (lf 680003) (lf 1135043453861691464) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1044957722250641476) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 129754720993328) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 426008) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912858267791) (lf 129755190755336) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 747674506507681800) (lf 7449927759) (lf 7449927759)) (node (lf 3359055) (lf 8560199085085080240196) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 1080971122617221136) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 819747494782468136) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 1004417077253636134) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 882782497342357516) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537279629) (lf 589891) (lf 10537279629) (lf 10537279629)) (node (lf 101717107957927) (lf 1080966172666970164) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 122607895986226) (lf 942181) (lf 942181)) (node (lf 14093889000144529899614) (lf 990883183661023270) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1237015) (lf 819734300642934800) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 138553498501216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 1062958370959122502) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 945870276460675120) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 981902372551442456) (lf 1269911) (lf 1269911)) (node (lf 62128917192777) (lf 122607895674892) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 1098959680723648520) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424599) (lf 9003056057440805912656) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 107212853116956) (lf 13356032135) (lf 13356032135)) (node (lf 15906201741) (lf 138549740404776) (lf 15906201741) (lf 15906201741)) (node (lf 9224371956933029675162) (lf 122606955397162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 8560172032700990390284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706439) (lf 1008923977362178134) (lf 13892706439) (lf 13892706439)) (node (lf 136351858475176) (lf 1008923970718318644) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925315) (lf 108864470450246) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 8707908129171172032550) (lf 8658067577) (lf 8658067577))) (node (node (lf 1261025489527685140) (lf 927820693310603280) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 57729796874311) (lf 105014500835336) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 1004418179583852624) (lf 7315742763) (lf 7315742763)) (node (lf 3440943) (lf 9002947954557074407474) (lf 3440943) (lf 3440943))) (node (node (lf 270353) (lf 8855220867485170778140) (lf 270353) (lf 270353)) (node (lf 1080987069898670224) (lf 1098955282677751820) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464107210014928) (lf 1044928579017981960) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3195235))) (node (node (node (lf 79791760605869320014209028) (lf 107214061076526) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 62125695688745) (lf 7896044228741662457902) (lf 62125695688745) (lf 62125695688745)) (node (lf 16980353243) (lf 1062972119015325738) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 1044916484390125588) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170764) (lf 1080943082922508304) (lf 87970662170764) (lf 87970662170764)) (node (lf 3959857181) (lf 131953878499386) (lf 3959857181) (lf 3959857181)) (node (lf 1941733) (lf 134153237889140) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 8560172049193664806954) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 9298275985030361579536) (lf 14698111115) (lf 14698111115)) (node (lf 120410416439435) (lf 108864469516296) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639371844329750628) (lf 1044957723861254236) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3547567) (lf 1098987173078532166) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 8043618171436002656284) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728709) (lf 1004410478975811604) (lf 1728709) (lf 1728709)) (node (lf 16846315731) (lf 108863999754248) (lf 16846315731) (lf 16846315731)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 13086654499) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9150666010240467468316) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248573974) (lf 1004396186532397094) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 1044956066809085960) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 131954482479156) (lf 15944059559947) (lf 15944059559947)) (node (lf 133053390700723) (lf 9298140893534214635566) (lf 133053390700723) (lf 133053390700723)) (node (lf 70925010313249) (lf 120959097602096) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527069) (lf 8560280123490093989908) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161436819) (lf 9150341744470226436112) (lf 14161436819) (lf 14161436819)) (node (lf 1728707) (lf 131955220676686) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1098986074036666436) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 990899676335603760) (lf 3490065) (lf 3490065))) (node (node (lf 990879889489084556) (lf 1080966172666970136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8781650092566125297862) (lf 134148203995144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 891789696731021320) (lf 16175194319) (lf 16175194319)) (node (lf 3178833) (lf 9002947964452679057476) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1613957) (lf 107214061027352) (lf 1613957) (lf 1613957)) (node (lf 10994736881380117200906) (lf 1080956277062271016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 67626072629275) (lf 1004423674323501094) (lf 67626072629275) (lf 67626072629275)) (node (lf 1693423836756623476) (lf 1062926485121531916) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3154255887) (lf 119859854393416) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 123151745351732) (lf 100617327796375) (lf 100617327796375)) (node (lf 843811) (lf 1004413779524010034) (lf 843811) (lf 843811)) (node (lf 2105567) (lf 8560090982201348735014) (lf 2105567) (lf 2105567))) (node (node (lf 3691175955) (lf 1008885487811067920) (lf 3691175955) (lf 3691175955)) (node (lf 127008023109831) (lf 8265105228598277226574) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 1004417079669555274) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211559) (lf 1098992666072973360) (lf 3211559) (lf 3211559))) (node (node (lf 1237135) (lf 1135043453861691416) (lf 1237135) (lf 1237135)) (node (lf 12396716473473078771784) (lf 1004411577950584844) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 111225898279995991999184976) (lf 882796790993436680) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3244381))) (node (node (node (lf 22541666164743) (lf 981891931620196380) (lf 22541666164743) (lf 22541666164743)) (node (lf 61026184060967) (lf 819750793317351470) (lf 61026184060967) (lf 61026184060967)) (node (lf 68725987057755) (lf 882810541734133802) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018089) (lf 8560280119092047478796) (lf 17249018089) (lf 17249018089))) (node (node (lf 9346855575561) (lf 1135026965952036954) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959840795) (lf 1080987063388209204) (lf 3959840795) (lf 3959840795)) (node (lf 7315726437) (lf 122609103994954) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 891806189405732906) (lf 8658034785) (lf 8658034785))) (node (node (lf 1946378251) (lf 117657408552976) (lf 1946378251) (lf 1946378251)) (node (lf 44535120437257) (lf 93464864047112) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1044957723055947856) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 9003074055346641010738) (lf 3162419) (lf 3162419))) (node (node (lf 15100813469) (lf 85766739230748) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668972421186) (lf 1004393986301149204) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153054011731804368) (lf 108856349163528) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3211625))) (node (node (node (lf 2885787659) (lf 13087653934) (lf 2885787659) (lf 2885787659)) (node (lf 3288670225) (lf 963865983540854830) (lf 3288670225) (lf 3288670225)) (node (lf 15101304989) (lf 105015306240048) (lf 15101304989) (lf 15101304989)) (node (lf 16846250171) (lf 9002812830075578630164) (lf 16846250171) (lf 16846250171))) (node (node (lf 114359947894924) (lf 6715317483540607893520) (lf 114359947894924) (lf 114359947894924)) (node (lf 1024053) (lf 9298239979323086733370) (lf 1024053) (lf 1024053)) (node (lf 1892455) (lf 1004411581708681284) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 882803388063301680) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 1008892084880637976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1053962173196812426) (lf 111057050353672) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091627) (lf 1098999263142862940) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260741) (lf 1098992670636671056) (lf 3260741) (lf 3260741))) (node (node (lf 88859811120685952352403462) (lf 10469572636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16443400389) (lf 1004413777510744084) (lf 16443400389) (lf 16443400389)) (node (lf 2007157) (lf 127555697704968) (lf 2007157) (lf 2007157)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p28264 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb21b8c31506e10dae18a836a87cb0c5c1f250eb8912128a250c489094139d60ed8e74a17b0c1485e500189264002856c3052159417628d905ca0831b9c82050838aba420a82cc31d20b1418e2fd9062a0970c74825501186224042828c31d20a140e61899038807b0c6401e504989264122801c30920053fee01c8fec9fc70c147fd447b88f63f8a135c30904d509c61848270874f125c1d344538926114a1c0c31d07010dee18e837a86f30c741bc43a1892e0e821cfc497073d0e9624b83a4858b0c1c16242c9860e0b22165c30705950bbe18282ee85d30c1417442e7860a0b9a1f9c31f07e50d3618d834c8853125421442c3860e0b0a163c307058d0d3e18d834e86970c6c1a5434786360d1a1a4c31b06910df618e837c86ff0c741bf445b8926116a22bc49308ad1156249845488b3124c22c44b1892212c2863c31b218d43a627d9064a02f0c1c80b50e780721e52872c5a10bbd438e0278218a1c3055c86fc7cb0e5b202c39650dd80660ca286dd07906514366268861c8e93202c3a450d78ece1ee63e887b88ecb202c3b250d58b421762869c24105cd43460348ddaa19f085410b8011098e07c2866c60921970ca43c08800a1931c9c40050c780ae146c1a750c581aa0344012432986220ca2861c4d3003a086273ac4890dce128a71dce75030e38ea7e5c1751f95430618480cd200542fe275854aa17b19dc17444a78912129a85dc5110a9542e62ce859b09b542de3e58809901620226d8c0b70341368e6d281871b6536566d1818b031a36526d1cdb1030e368a85ac311006604ac83c8328a1671bac2c486a285d70c1417547538ed61d4a858cda7030e365a28cc5190a2a1b52857c24105d10a460f48290a15b19dc1754af994220bcc57c503d8dd640f2855c505009214d403a90a98fc21c363e3870ca14f0c6c287834aa14b144410b47f18b8a1d563f88754a14702fc13142ed860a0bb2850c3050cee0bb284fc16d033d42760ee80b701f509be184826ea137138c29a423983ce01fc11c509984d6425e2d485a509b50c961888324a12b079c03f823ea1270d842718328a12308b4163821ca11f423c6ed80e71c69423e07480eb1b35423601d8134a1172cbc59d845f166538ce11382211c6542266e48deb04463882843ceaf044a3c827f8c3150aba3fc4841508580624202841c1e7010e08fa840c4e706551d2e27385570622079c03f8031047e1d2c19547818f8e1e0283fc4fd007e07c283ec4fb0c391c9e3e38726a0f7197416c50798f061ca63b58728a0ef133c2688682a0eb132426586829fbb146c7ee507389d6144482950718b2609f405f82608d5702dc05886ab009e0092193c31109ce0c9a837c07f205941b6272868d0af541ae82986e90da941a618d8497092a0d3a833c08704791d7e121824506fd03fe408875e81f303fc0d880f8a0cb00ec0f85063823e0fca385c70b0ef5418601680291ca5417e0168326a0bb0adc7ee505b804a3f9414c82c6a0b3023c1bd5057892a3f9c0128169038d415640b8754a0a719cc33884daa0a3023c1be504f8ad60de433c84daa09b19d423d86a68747125c06c83a2a097023c1bf50498cf20fbc22b504788f61aa2822c48903b6410425290438ee61f3e3e887cea083076c186503f860a19fc81ec59b0da90cb624983050d021b5201ec03d0659068e2fd811f054106860d081ad0345409e26290270af540ee1558107025940e6284804d06751c2e409870aa06f16842ee50358cee1b52819c6eb0d4140c63da88170e5540be345857aa05b00a407380a4a0571be43bc5029898a409e3f188110fa94096345860aa04715542bb50218aae15da80fc68d0af14076193901b8af640663be87e7900a1f9a80ac68d0c151d2e80a874a8e031c043ff860aa02f18dc0a682c68f1f1e3c80ac8110ef1404e0c480a8a02313a4019832aa01f173c2e486d4a01b17e434082a28e4b042409646538fde1c92323c6470ca61b52805c13d0c4240260ac8643200f1cc43e8880ca00b167c2ee50038b4209ba800c67508ad3ff6326865f0da915f618e8ffc8af315f425a85788bc33fe409a45db8bb61af42f04fff8aaa15ea7fec56f01320df27fdc67f05d13fe6088810f038d3fd629a873d9fea1cf21d1c5ab074509b6184826c9f7b125c2d583a68d57063c0c980b1038e043c7de46a98d521ae43554fbd817600940c781931f791d1624b83a28e0f1c1c3a2478b8e861f1c3c547f1902e1fc23c2c8110f1d1be637c87849fef1e147fac8110fb93fce408874a8f631c043d847df8a0a0ce237ec6fd0fbd1e1e37e87869fe30dbc38187508e7f204c39f4795863213bc1964269861209a2381c7030f293fbe408873c9fdb0c64196474f900a1d3a7f5c5070a693fa63e6871d8fee1c727f3c147029600927f2c149028a00927f1c67502de115a7f0c0bf04f203c27efc5dd09d6177a7eec05704353f6e08982a09f0f16f42dd8f869fb3044c7ebc5f105413f560d781b7033d3d3e7a782a91efd3f4e00e84d304393f460d881b9033d3f3e15b82d29f9b134414b821c9f971b0435c824705d93efe7df888704f220da7e4c285124d3f1e7e38f070b7a3d6a7e3c5bb0b6e3c127e0cfc11f863f1658383bd12a93f0e1db83ad16393f06599896507722c227dfc27b050a209a7dec053038d24ce13d82851265) (q (ReplayFast.packedGroup 6 0x47ee2ab909493e702742b986c9060a1b040d981bb060e11740c68691033e1a9c4f989fd051627b28fcc7190f0610543ff8c2ca3ef198c16951f58cba0b4a8f9c5b914d209e44a049dd93ba0bd44f651f18c720b4a8f7c35b0a0a47b6024833aa3d70d4c282909aa3d317a408683e2a3cf298c13d8ac085a3479c16850d7a1ae107a8f3c6c1060e1b3c1678664a3cb0c1c1678c28a3c713ec0f851e1860a0c1c14f829d0996477e00a81f0a333164c8cc504f8796413a557c2ff05ea2aba4efc9df15860bec55751dd89a20d2c1f8c3f10851476e37785430bb145162fc9144a3b312a41e8517d804a43148be51d78de607841e684b0a3ab184c30d9096a3a709b41378245040a136a8e8c5650b19473e35d86cb0bb14736310813d083d1c2e023802d00ea1c2c19251cb82f21a0422b51c983aa01ac1dc815aa38f03240658024a1f743ec18651c58c6a0b2a8e1c6e703b20ee425342b58c4a050c15a51c1827a188420e51bf9e5a0d5479051bd823200928ddc4a7236e1da43e951b987f210a28dbc13b0c460ad28dac14d085146ce0ea8158a363188431f51ad827646b208cc11d0232071a8d7c3e908652bae09d813d15d546b636f912783aa449a8d5c16d05d946a635c867b0cfe3f7c26d515980d645628d3c5ab01b20e928b9d173065142b60b690ac8a9f12040ef909e8a9b1534263854ea0af05b482b475f8b5642bc06c826f0ebe080c102834d074d1d9e0a1862503561d9c15951a581aa0834137505b891204f482d84a6a34713cc30e51a1808e07f28c4c5ab2311467e85783d2a33b06fc165519b80d605628ccc27d0b85465e3988766a32b2cd42328a108f9b1b0c80682c68f371e6c3e6519382d204c40cd519182260a728c7c0c1017e2a528c6d0c504dd462e18f831d08a9462606c826ea30f05b40ce512d803604d23ccd12d0f3146167f884daa30711648c0c1b90e8945fe3968734a2fb090c136517b837211628bcc20104d609a436581bf059142be06c90aea2ef02948bac7190f0545ce29a91718dfa1dea8b7c1f30a3e08d28b6c257206d44d60ef9134a28f0c148a3514f8b12453a8b5c1b901f945a6396876f0619459e2c485dc88eb05bc23a819ea2c3091c8b051658f6e1f2a882c6ed2209458e362910ca2c30a54012515f89e2152a8aec4a90d4d415e12090a0816702cc82b515b82d205ac0125159827605628abc16d2141437e0b481310339056e25390df02b5455635d86c30d4d454e38c87eca2a31bb48a7c6770d4d453611790baa29708bc87451498c5e1b528a3c67b05d645162fa86d4a2871664130513b82da44ea8a0c031015144fe33f82ec81df02fc2c980eea27b090488681b9214144ee1209139a21a44de36282eca26b1bcc258513383b61b9c253513184020b240df9002a25f1f64896c7b7083d44ae03580f0a25307640359127894e437c0ac51258dfa1f92891d07120aa1c6a890c0b501f1447e7f282c8a23b031c1c6511b8d02116a88cc58709b5445e05a80af0049445619891138c4a050c20f51118cf605c414d82eea21f0334886c24104d9442e0f080cf01f944262888218a20f04f40ac510583be120425851038b220e2a880c06d01e143fe28d834c8b8f05e434084588b83171c35785c0a1fb1dcc3e784a6a1f71c7c3b950f9819a09b287bc0cd21a543d6276854aa1e71fd42e247fb8eea1fea878c6f70ef143be3988772a1db033412090d38b4209b2857c5ab04d9098e2cc8262a157143c2a550998f621dfa849c7730f9e39d2848c7810e7142063a9873aa0cf00ec82fc4f103e1416e38287c88e4306ac3ed40ef81de170c39087faa09f167c1d2503d89d2433281dc5a104d540be08f85fb054540966f584e71bb91aae01a86aaa03b424410c4ff1860e416a7f0c31120392076184909890370d6c85544a38dbe128a40cc4e52049205e272902e902b0c148694813805a424a408c6732079202e0438ff0900b0c2485747ff862242023fbc31120bd1f7e2ae90668ebf0c743af47d186261f7a3e3c31d209d1e76019903a8477079c11d423f83ce08fa11ec1e704790dce18a83728eef075c7f044a58912129219ac31306690cee189833a83fb07940fe41fb83ca07ea0fcc1e503f107fe0f281fe86df0c541b7429383d20a4a191c31106450cae188832a87c70c5c1f1433786260cda19cc31306710cf6189833c87bf0c5c1ef43e7862e0f9a1f0c31707c10e2e247838a8e6f1ddc39b47758eee1dd23b4c7770ed11cce3bb87328e431ddc39041ab8fa206aa3b5c7d10f391c7e3e8871e8e631f44398400f8ed6003a3aec76b0eb91c663b587188e1f1dac38747618ed61d823e1c7c70f851e9e3e387a68e2f1f1c38b47b38f8e1eca3fac7f70fe91e6e3fb879a8f6f202c3db47d7902e1f5a382c8170e091ed640b87b48f2f205c3cb4763902e1d8a3f7c7ef0ffd1f063f787c08f7f20143df47a3900a1e8a3c8c8050f211d6e402875a8e2b201438a47a190261e823eac8110fa91bde40886f68f5720443d546b7903a1ada3edc81b0d6d1f6640c86b68faf205435b44c58fae13123eac7d509891cee3ed84c48e731f6426241ab8e7206aa39bc73b03551cd639b81aa8e0b1cd40d5400f8e0a003a37fc6ff001d1bee37d800e8def1bdc007441b891a106a20ec48d0839107e246841e871b123c1c6436d862a) (ReplayFast.packedGroup 6 0x7ea5e7c5570af52ed6370863f061a1d863ba880e8e770a4c3b0873a975b1b841864bab825a194c3bf832a974f1c1c3c14b9d8dee1c8a5a6cbd5042a07941828307061247cc5a6829d053e478400f85e309aa09445d3908118f20c442ab8cf704662e745d68d88974f0c14183829d053e1354184801f04a247845a6857323e634c410a86c90da61b045d38bef17c208cc3518be718161764346825d0b722a9a5d3c305060e0a7414f84d50612007c1288101169a15cc8f98bd5174e085436486c11756317c3518bb519112eae2b982150d921b0418486a3175632646348bb584ba0ab43468a6a975715cc36486c10d462eaa5d6c8130a0e42425d5c033060a0ab4346901515722004179920a969b47e45a68bcf19e20c4410a8305060e0a7c8f084d5043e08cc6728b971b0632a49168c72969b0c4410a825504b22eac5da91e1043e08cc5a68bcb175a48b602388130a0e09743bc8fef03f52f565ea84e909ca47e65dc82591a312f5618283072102139c8fc8bd504b2363a912c015003e02ea910c32b203215da90fc30705af198c16b521986be08ea8f9c305060e47e280ac5e52029420614492209a630c14183919099cb0c14184921e99bb155c40b4cd7886e0dc2623c3630a0a01242998073076a0ce25bbc0a908c63ffa572c073215214ca4eec9dd005a00a45dc49dd96e200c45a6428f8a0a14ca10bc7eb0e2e487210ac9dd060e0c2410b8214851b01fc0408c5f2432340211dc02d0475085e11790a4842b48444ee8c47246e08545bb821f045a33445b68cd7244a0c441468505196a07a410b828f0aa21f542f385e919ee0fe4672428f988e335c5b6804903d23344016831115ca33dc14780790dee04346728403020e2fba147ccd70df20ce41c18ff303d20c1418482511a620df462e87d519ba021c841828f0ded2b966238cd716da012437c81e919a200b418885e721022fbc3ea8d3103d22db46238cd700923344016831100f21bdc08683fb19c9085e01687090fba2b9412c8216a103179c0f48311020e0ca43bc86f90faa1bdc03c8d31860a0c241288cd718ba0ce42ae838306fa3372676c55d2102420a4a8c305060e25044a8828b128d2e46014922c96ef0c1c18490ce95cb335c6418bb5009248b2146c35306c22dda10bccf119ae14145724215a46e344c91c8c71188e34c45c88355009200b40e181b3042a360c27b82591796329407b80e5042e08ee91d8072842f2f2c5c880e5060a06cc0dd821f23e633b4663920705ba302c0cc81871201085691b8d13247231c46238d3117220d54024802d060e0c2491f823b043e085410b91f30032133c27f8cc7051a35241be838306721be490d523fa46e344c6238d3117220d5491ec02d24771c3c3c183288477311c6988b9106aa00b41948c471a622e44024802d06aa01cc652923918e2155c3bc877d1fe61f9c91d827d04760b749128cc6a47748e48108c70a473311c6988b9106aa012401692191a9209546c1855506521e0c3be870f0fce094c2bb8bcb194a0a049165237a46e0c1c184822d219d48de67683070612138c867822d19a148d63b28734a467133c2c65231827a46c4851d00702ad1d5613e91990eaa428a917c04900e948b60728072a457135430e522981ca489e37b871101410b4618382d0a3e70c141838309042a085c00d91f2a44b0c14183830924470a7c14e84d100360872910c305060e347c8fc8cb8a43f0234128521d80fe029290dc77906512b9666b8c8306a64852146c557062207a41828307010e0ca43bc87d50dee0a3c1468ae4a4330c1418492178ade026412852158b7214ca909c7b90fb5484627e9200a41f155c3ea520d80223fb2905c727025948262ae836ea40f08b48325205925609ec4b25203899e0df2900c03f1fd947fe21b8a0aa3e7134415251e5891e031c0d54c47860e0c24620c51b00ae0872616c563209530a600c80ba984b0e3c2be43358a0a0cd2610c44120952f6e0098250974f0c141838b57823e17ec15249f38ac616324eec9dd16ae00b40158c2d081a2f6a4eec3050da61b044f98bdb13ba311c6128c21174e30a462085d923e616e455b80b705e627aa614d1e5046630a28f9cc2113e62f6c61289dd188e1b4c3608309188217648f94c4d84f229a25d3c9dd18522e9c6108c4723ca1b4c0e186c1036608cc5ab80f71882176407285b91281306e2dc857693bb306c12c8ba717b60c140d981bb0332061c4ee8c25860a0c1c6124c1b97b60c141838c1b184b0ab41538c4d184a47e62f8829e983709645ed81b303760c2460d819913961624610827b13d5306e0c38259174d27ce4f98c4d060e0c148c88c25038606cc18491f9183647fc623825918420aa416e8a6104f203dc49c51ff860e0c148c88c2513e647e460d8573189a1b2418286c10d460aa434691fd85ba2ae28fccc4d23ca1b2436986c1061209546108c470d460aa43468a6b04f630a457182330bb130f603f80a893e730f46238415185a1ffc3bc877d1fe61f9c4f94c3d84b22e9c12a8c1b00fe30f4054818d23f930f61838305232230940d981bb23f2311c12a825918362e9c16e91ff187a067c0c689f4a3ff0c1434f8afb05fe2ac24f9c307060a464461289f3174e094c6108c1b05ba155c11d8413187a1a4413d857893e70c1c1829191184a27cc8fec4131879))) (q (q (ReplayFast.packedGroup 6 0x138c195877f0fde124424a92691abd1ce61ff8cef001a030c21b855d0aaa124c39c836116091ce65b0825517351c0e03480a2801b124424a8d0524d20032344c495092e141c28286879862431c67f400d9a460fec68680c309c210dc2f28315090e35a41ef83e5001a05046bb8cd70f261c0c3f787390c0e140428185050d0e1a248974d778aaa157468e825518c535a63d587fd1abf1a3c303443d887a10ec3904d4d892a125c62890c71a7934d624a849324dd33be1ff80c31b0233bc2068d1109c20cac3bd86fd0f061c6494186391a8e34440408b770922125c69a8d5b07a203740524d358922125c1ae852f16020ec45834d178922125c11d853301ba16bc1ea4cef806210346884b77892a125c2838505187e431c69749e78082125424b834887ff030c2078c0917fe02045bb8c1313ce0ffc5fb84e313ef00c419587830e32063405449e7981202740da81bd0336301421b86c7037a124c12a82ed031a27dc17889e697cf10dc5f34b778102030c26f855519de30141ff8bf700620cac3bc87830efa1e1438c87e716ee0dc2677c5550186335c3c287e30aaa137c664cc1b17d5303e2f88bcd82260a8a5bbc08116ed030e0618491092a10cc32e8cee940310dc5004b958926125c82c4a0189262c123cec04d0a120ce237fc5e521921c92061c0c31a2e1bfc2028d7707ee35a442e8d5f0926125c82c8d4d086e1e7242ec6d10d7e124424b83d124ee0f3a3cec493092e2c6c2488b2d07562c1237fc0c31a2e1bfc6a684051aee2f340da81bd081a303c0cd8189092a125c5038a09250e27fc1988d348dff2f345ca80290186345c6c6927d036a06f4249831501021e746bb83f7081a35a4607819b0bca10dc084818910ba28041f280610f621bfa3ced28b0187030c0168b9481873634274832b0efe1fbc3ce85e5018633241568608999349f46c6879d0bca13a419587790f56030c08483e302460f6c19084910c42105c22e8cc90c0a04946c3928183aa1b7c875901ba16e190a6c3cb3709062832664c4910bca13a4195877f0fde1e0c3948b4389262d06392860b02fa4a02061cd8d0f3a179406184e906561dfc3f78c0f1686182c5a0929e96872d0c6078d8d0f3a030c30284091aee10dc80d8d4c968736343ce85e5018613a4195877f0fde181c94e8b41886e1a2c6c38d4c8f3b3634274832b0efe1fbc3bc80ff0f0612542498d69063e418c664818307f6303a0c1c5e70e5213a4155879d020e182c17d829281873634274832b0efe1fbc3c187290ef203fc188927d092a124c94d8d69063e418c66481e90bce0fd46bb83fb181e0aac3ce81070c12072c0c182910186119430540c3892212542438493092e2d0c5a081432382030c950c7b70e694a7e2048d76a53b35dc2048c0e8db304f40ea86d921c243aa94dcd8d09d20cac2f2877f0fde124424a929b24d2182294dc4e9065617943bf82ff0fde13a4248849524d2181a380c7010efd4a6627a8ffaa52f2b244f08461158d4a5624a8493092e0dec1bc801f252713541f94a9f84f62a7a948c493092e02642b78380a51f17c41514d87a4ce361a940c685090949f6940868524fa1244249848502fa102420283f5080e303c68b8d691b1a00cc808810924f14a06940927d0d8e1afc4d980c5880e1a8a061c0c3018a1bda946c8090c854a06940840924f94a064d98c0f24fa1a7c6c682ad1b1a49f4940928b880a345a940c495092600cc27490110f061dfc39487ef0256182c08081090bc60fcc6b4527da50249f2944c495092649b2943c4950926125c1a38349099e00641c0528585960b4a941c491092a10ca940d2810d8e1afc20786a4a50335dc0da81bd181e06740c5897ca1934324305527d9aee124493e89ad24ff117c4d9527d892626aa834c19f04b21a9a80dc493092e41641bc837b24ce2f342a884cf0032361c8348d350626139c80d9084a287031c8a1527b892a124c591845f165549e683c8126a4ef17640e281b509ea3fec07b50f3861a43cc3b8527581ba0f5a938c349068e00442638feca4df04541f9526389ee4192930cbcd24c2138c9379271174a00cc9318328a4e32f3493084e3036a06f4204840f07f62f240cf8bd9178a1a3c2f2927106521dfc3f7860b05522ecc939c113211949c60168b4e99cb179c08383290ef21e0c3bf80ff0e523392937cbb1044e2d3a936c31f20c52f562998bd500e5498e3bd86fd24c649ae248849524d318e42194bbf977e431c5d452678926125c932c56306f1498e2718495092e47ac5df90c71752141c29a926186c22d3a92fc621027a1b84186876f0e5a1edc4048159083e0d6c321525d8d0205e4176525b8aaa48862739220a1ff015c87f50358dd640d2922d1710a654856113921499af020466b5029a052491292cc2ad030e1c9292bc67508a549562b1837ca4a715bc1bf525189520f3a927c05b0141493607380aaa4970204052524980fa1bda923c0e5014949162db8576a4871a2c23352418a0a0d6c02483388e4f0ab480a818710021c9c392523f856e086a91dc507234148e61b185b70a651bee39f86faa46f0adc150522d8c6e46d2905c4c9098e0e3c1a591f980320df2840c24702ea0b9a3adc1fb050e1d6c3a04d89a1320caa672c7ef19330a4c3ce82fb0c1531a6403864297cf04342f483e497c3002c1494bd584fa) (ReplayFast.packedGroup 6 0x197494142b18a0a141c1588361119d0ac65a380330a0a141c5c285030a0212cc25d84ff092a125c866863d0a420ac41a38c32856300cc194877f0fde182c8668495090e125c863822d14761f643b28bbf197a0ac415b8a36977f00cc194877901fe041c14891b7216928ee11684930cda28ea5cdccbd218e309a5c2c5070a0a206a5adc495092e30ec8638d2a968f147c21d4a9f89fa3fea50ac495092e0d1a467c495092e2dec8638b5a9037125424b8cdb218e30aa3efc495092e2efa384cfef0e111e360f3825d0fbd1d6e387878c8c7749845de44c397fe4a445f2443b86e2030c21d825918261b4436386bf037a094c5f585d905da16e457b82f115950dc62048370887b1a8c242443b86e200342048ba487ff079c26f920e86e31b1c35f83ff0d4e10ec1ff8371087a103c6c986911b01127e271802d103510f6347868d1af50dc621d83ff001a030c36886c70d7e06f42ec8371093e10f45e48d7b04a616e41768aff05e22b8a24fc6d1038a124c5a385b917a6094c1368a9e887b0dc424a8493093e16e45e984c304a62e5463b8d51087a079c18a831f20c6100469a8ccd1a3a178c16e84e319d90dc62498497176232b4651825309be315c1b8905919290dc62ab8fff010e1f8c7f9878521060dc416e843719024a2464e449f8922124c845443d9aa210dc6b6443b98120ffc60980c30da21b1c35f849109261a9c5f585d90b72422a1ffc00d07fe09645d243ff887a10ec1ff443d84b2498420a8bbc88771b1c35f86a50876124c12c9261177a2f64200868f178a10dc598443b84b22f221ffd26704b22f02006c00d24ce003494880c30876137c1ff873917ca079c2ab843d07ea101c2028c0518322fdc18b863a887b0ffc006929117ca10ec0618c090aae1ce426f843d18320fe42058c0517ee0c5c842877d0fce332221ec55703ce10f43458bf707ee301418b849e87ff10ec006840907fd156e8b8909a87ff103406184df252249ac1ff8c6f18c60c441fd8c6b210a1dfc3bd87ef0dfa156c2f2841a8ab74a440618c7d21d2087c8f5928718c9156663290c7183d106e345860687ff079c20680c309be4a441fd85590eb6156c686831708361f8c1ff8c8c8ab7030c20683fb0ab21d6c26f855b0bc6103c6b885e90e96333c16d8bcc8eb7030c2838505081e35322adc3110aae079c2ad45598aae079c26f8559062210f45bb8d650c7717942add091210915662ab81e709be34343448d11062e1a2c24fc5e5204d10f61888cdd2032421221dc0c3182610f4271843a887b030c0068c13252a35b49488c77087a130c249849706f215442068d1d0062486c0f3849e8a5f09743ad44c3892a125c28385050665127e18b8ff30faa42542f485e505b633346078d92887b4a1c69c83530877103468e441b8aae3fcc3ea91fb0bd2179416d8cbb181e348a1ffcd1d18c60f562ab8c1a8097044c09a400d801a1024025438986560dbe8ba80a886cb0d843fb43398a0e011c11281fa866734e48638c4a830b0d841ae8b848283076c37390930619012e0068bff009605040c28bf70062030c271835306521dec37e877f0fde1e0c38c80810e7212442498497080e0fd460c8c050bca49ac29786070b5e1a141ea848501ba05f4051418590ba05060618c03070a0d5c24b8b008097012c9088bf6827f125424b920d0691012e0618bfb009600c42718497092a431c5ef873906561dec37e813f16aa011c11d8d1701ce300a09fc22317d5012e1b08b54801b02740618495036a06f4243849707fe00346048bff0336306418a808109c20dbc5fb803106561de43c1877b1fde1e1438787190dfa1ce40258371098615642ad814117f6431c5ef8b55008e0d845cd82250dee426c03a81fd027e18ec31e8cff02ad050660c8c0917ee1384018832b0ef21e14040809d036a06f40cd804b06e2156c2ac84c309820db418a849509260d4c1c48185161e1384018832b0ef20ccc0a086f6830b0f6c20b414182821384018832b0efe1f043f78495090e124c602831f20c62fb408581850c42357a0c2c41d0f761edc39b87d9030a127c234404b8e721384018832b0efe1fbc3c187190ef21be40408315092a121c24984370876301418f906317da07a42f3843d0c7618f43ea855906ca1f6c3dc88cf083610741a9804b0671233e2488495092e2cfc2308a148e73125424b85070a0a2f7c8638bfa887b179c303846301510dbe24a8493092e0fdc602843706de2fec5918b1b06622c121b7c495092e49c2006c40d19de0ffc06186c70d7e0fec006831109c600c439c836f1a86354c2f2832b0ef20e1c3ea81e718ce09543508d510d16233a1c3c495092e141c2828c35218e34921b7c0310186138c18883fb092a121c24b808119ae35c46b48361102634143bc87830ef61be47f787850e1e1c6437e837106de2e6c21d8d87070e34ac8638c3b0a0e011c91d81fb0e1614d429986230b2604ec31e843c870f141402483871aee0cea6c3c2271939335e0188cd70f1e0caa6b4c3fb17111ce667783ff001a030c1fd87391a8602045c483fb1ad2039464e4d778a6a01d431d863d242647026b4c03109c60cac3c18719031a028a682c03109c60cac3c1871901be02925cdc031030a038c051473987fe1ce46a98cef001a030c2608b9a99ff1ccc35b43dd87ba0ccc37b4b9b8062)) (q (ReplayFast.packedGroup 6 0x16b2053c6230c85000e0558003014d33fe76c82211c4533be36e86230b7e190c676c8090fe53376066826899af198c2a64cc9835a06e407b4cad805a0d84384c04706721c240394c9183ba066263bc39120a131ae922832898cf00c492d4c658aaa30ea62bc1dd01ed2f5602387790f061dec7f7870f0dfa2f52152c4cb098e0adc91f801b0549312e84b91d28ecf12343b3415b83aa056a623c6c5235131160ea905a81df09f40774c3f89b23fc261dc4e71fc1106e272841a986f00cc1954c3589be48e2619c2ad20291c9e2728726986300a49264c2789be48523aac5930ea9308e0e89158983f0ee489449e58a16279215ac4e30569306e1829034981f00bc92c4c0980620caa602c4e71ffd128e24484a29097052442545e98c6e17a25f3c22524750fc631783f088eb077c23a4bdf862242121b8c12306e12f4e067904e88f7124c23d4083810631125e2cefb04ba3b421b2c4e306c92f0652583b314a12efe03f855704792ea6220837e97370c54040924f0ded2e16285850d0da92d0e23c8b4296ef188c1594b5b89e208d25a1c3e902de115a5a0c6cb0d8a17f485c4a3d89a613342a24a3b80aa0d2250ac01b028e4772500c567070127962af84eb09b5271e289834a938701440e349bb9376258c1d78b1c93770ee41d5895c919f233c1dc83b712c9233e4b183bb1665212e10382c89037077406581c69027233c409884b06b6206a409c8cf1026381c1ab8e0a919f26ec42588cf103526ee4098e04919f212c1b18f8a9037206c7cd484b86be212a42ec50703f5212e1b083551f55206e1b183591f21204e4098e1906a63842409c35d06a2384a168d0e920ca13c416847dfa28a0a8a39cc497019e071a344c1d302ad1a1e18d851b20a517a61fc91b48ab3212c26d45218f7e1eba281c2f105e627a225fc2f105e6279225ec5a309b510e63739044870f07841e680fa86771b7c8d84333870a2c7a16acd53252231f215ac35321b9040614180f0814717c430e400d8816147c051800d010601145ba835b19aa10ec09f822d006e2ef409181b5037a06640c389c2814700340518b75044e3232051c21f20fd0036051865d001a087c16c40a382020036051804506a6138c041851f001a2edc21d822d00662d3c19487790f061dec37c870f0dfa0ad2006c04506a6010c271851f001a00bc194877b0dfa49ac29a42b5808614d429986dd024617fc24881b5037a01249178c470676054c8d8880d080e1f3c0cd84a7138e049451e42b1a38246c4148c7b5100d028e0518083006e04fc12c8cf4827f13ec09f41cd89f600dc09fc22d03e1028e3ec80a30203321c1138b6e814701141a984e30086147c21d803306521dec37e85330b72321a041c51f087601140808c3106a6147c04184e306521dfc3f787830e52028c61d813f187e101c62882ad0bca12445a141838aaa22d43ea413f808a040461883530a3e020c27183290f061c640518c3b0926125c5008c3506f6416403c90131751040628f885d014630ec2058c510bca13842028c3f008a0c4c0218493092e30dc0808c352522307c0f3837924ce15448148c4a8203124c24b8385086e2c6a051c0450a3e0fdc61884e301060d4c1fb8c31092a124c18f9063184e12441fc8c510556179c93490cc810700cc21d4077899607c2022c04509c235342718290808b011427e881b027e28ea022c07716b60fe403b8b5b092e125402290c7039a0c4446788130efe1fbc3c187790a3e10ec0c183f5187d01de24a849100ee0ccc219407787b6011418d81cd0622233c409877f0fde1e0c394851f087600ac09184910926353420b80771682233c28f843b0106011424b8495218e073418888130f061c6401581250146040415a40a384b2499c3ef8c350562020407280a28107073446783610a3e10ec04182ad2169040624b8495008a431c0e68311119e204c3bd86fd06c2010c90a8c22808b073418888cf10261dfc3f787830ef2147c21d8083087235340c18d2f07ea2d6c080804518660c4446788130ef61bf41b08043103608b415b838705a9040618888130ef21eac07f8361055642d40a881008307353407f81cd02461254249845d082e0c7c8318183008910e661981cd0622233c4098779008613ec1fc8b5b080e0ccc697881b045a07c4009843905aa0adc02244398f56124c24b81e90bd22f9c3ea8d250aa20e021c3c6392136089c64843338cba206a15ac495092e0cca158c495092e32448638c228523102c0e6c495092e1a1a080c5e905220f8c15a862521ad020e084810701062d6c2fd804481071254249810102120fcc5ad4077892a124c2f285e716b6418c02240438a0e1414467851f0876141428380431a9a0ab41584045892a125c5cd40438a0a141c50a868906c200b428184b3097612f425f8495090e125c2078739080e0fe41948b7716b61de408487ab07c60f9421b8439070e4a44022815302a2107c3dd873700861bdc0418558808b141c28283f916b6101c5bb84bb170a103c39c8109142a1a241b0802d09660ca43bc87ab07ca10e41f187830e1e1ca432e85030922121c0938461008a14844dd404580ee01d40e6804500862d1e950841e942b1414283881b09fe2854282850714750ac62838505170a0ac434484ff142a28ee6198a37845a41fa158cb850a0a141c1588d4d0fb3) (ReplayFast.packedGroup 6 0xb4a765c0cf01ea0e548de8235158a052c0a6929c958b1b2c56249fb9d0207b47fd808b097a094c05780b5016e10cc36286cb24d649341e78fe722d60bb48c28813085240bc95d8ecb13f62b028c2c6cb138e015c00d823505464aea740c0f90866022c0f683cf18d303e436580cf072a03dc0d78ac5885249f418f843e9097212c61f479b90964612185d2bb09b60a6488b408ba41e1e6c2e691dd1d0214fc28f859f015e02d405b86cb046608bc12982c91fa6078407e81b9245e022c946830b13fa277c5668997158a27841808c6915a927f617882fd05fe27f27e9cfd3086547760d792589fa71b2c214927d063e42e2740d20f0f3617342cf80b5016e16744e38051003603f40d681e10d8a167c2cd905121ce17342d7823304a604d494f82ed140a3a047bcc50315fa27e41818ab49d03477418082ff13c128167be8dfb1ec63de4740802b24b51e6e05780b5016e176c1e680f501e61e6c219859b0b3a167c0f691bd241a08d47e98fe7140946f6169822d029a46f23cdc4330bb60ea42ce859f0b1e1b2c19789c71fc2108402b801b046a07b495d81351ff64a7c051841708ba1e6c9578a1d05fe27a2957c2fd06022b823cdd2af0f3639d295dc2d324df08b4165520f81f20f343658433257603dc0d7920f086617342cd859d0b3e28144e3842100ae006411a81ed05a6136c9378297257b094412d4a0588661b2c93e8a04a57710cc2ce859f0d9606fc028927d08520c7c502c1ed2171273e502827b139d4ae65848b1184f629f253fcb1104f629fa95bc25b05d6094256cc58f07924ad45608a6915a6031c56c4a1f89d612f24ecc9d904f6287a95ac27b14c94ace36986c50da21af45c284bd099216b2956c3ab117148be0dc86c5245e0bbc95691c6a563139c11d51bd8da61b44365805908520c7c8de52afa55e4ac418089cb223a278a958ca6b223a2b52957c2fd13b60bfc88e8a18a55b136415052a985fa0bc44e649eb93f627ac1798ab693f70bf417889faa49b134c9264a21a5522882955c6c50d7a494435252a984f6276e17e82ff13b5288617e82ff14414a7636986c50da21af494e52a78ace0df256ccad315b21e645564fad8a4e387c7d683551f454a9606783cea547216c17e8892a54317c483e529f8d8a1af45e0d0b3142b101c353408b8d962852044c08b0112071a20ecbc112310146028834a87b70f6c20e529d8a32087294dc50b0a2a08d28b5c1ad22d548be011911121712856214831f0b3e1b4c36886cb21723f9c50a922ea52b101c1fa8b40a51b11f48eb516f835e45ba945c36104752b1e09281cb0dae1814894480388be2b1a383c70710054a0e3dc8772a147428c321527d87d610a28ddc3ab163d1c260ea90cd0f96202436f813b23761c248d6520d8d96212c80b814d138e48342144e138a26384a93bc3ab0662129c3cd911c9db31b1435e85cb1db149c60ec83b3094d49be365814d245a384c165526b89a213542d652698dc231a2930c1af096144a609d86232251405616382c50292086239ad0150e6949660df80fca2df06fc07d50b783aa433485b86df22dd493e10e8234a49b135c2d6523b8c261a8291cc035026948be8e381c6a4370d2c91644bd8a16151221fc5a709790e2e21f838aa137074484d5219875e1e6290ad0070d1131a66349088a427149c053520f863e0c6c21447098e12029a906c31f0bf6136a8b7d08522de029a634c6210f6a31a2322c3af01821e62320c6450d5a19028f7c6210c8547ae89385daa3bb2c341d58b209553465c1594aa395462aa45358f9d14e5431e0ea813b218d474e063879982860cc43128798a2e345c421951b59ef63dbc1a98f62a3530fdc214517187d248b28acc61b1a85426e035909aa25f0494894d0a30c7d449e2cf83d0a1c32a341d98a88a1af0f442ed50cd8dbe129a864c01f0036036a863d0e109413bd677d83611de942a60a682ca9cb70fd422d4bc189322f02384c7091aed1d6e02491ef0eb601ca729c0810df533be2938cee9b43368472d83611ca516fe2df8ced0c891e663cc838ca13704f48449031a0620562844c13d2111424e09d8b76a1130cc4310841ea10b07548dd50838dc6129a831c6e7224d416e08d81c69f0b1a443468f84a09f142419e504582b2401c31f5035829a0b227d7ce211f4a0d547d7502983b2129c7f480eca03708041694fab81ee3eac07c50158eca2dda809c34b01aa09a27f8ce2300ae16ac4e34f8788660fd42144ecb9f0e3df42dc8f7a9b7b3b2c6ff82231b793b2e11382211d952a0681782ca94db2a04542898b14c63e745364e2380ae086270bc0470475361e0688d868e7b141c19c873d0a65350e36286bd1a85383e70b8e2306a6383a7f0c055084e0d327cec1d50c4604ec36f84a70f961cb43b288091f391c2601587089f3b2ddc0ab82ab0c7d3a6e2dc8f9c9d333a642de85bb1d413a6674d85b91d313eae0f083ce9f271b5c302863e9f231b7c0ea84a69f172e9c15a4ed989521a82709c39500ae0d2a703c0eb2431345e36f8d169c0b4a343b74d8d83b6345a6c3c08d04d135de87084a69ad30cc420f40ab8156357e0df80f69aa30d6c1b08f929a9b42a40394d4388fa1a8269cc43107ad34d670080e51c9d34ae08c83f29a4b089c8444d17a036129a682c3910af902ae26484c70da6332407b8739019a)))) (q (q (q (ReplayFast.packedGroup 6 0x136a724ce4901ca37ea54dc42b151529b6817922c92e701340fe490f81162a6c487496d8b4625b44b986c50d7a120c3528a05881e06824cac47d0d492496536892492030bf41788900928f09e44ca45a38b46251c5028fd3209e09e454990e185fe2992827c08b128e28142d189431fa7162453f4fb984f229927b5c83504f222122d1c2590116251c2cf85a321ad3b2613c8a66940b168c04589470b3e28142c485db07a21b1435e915c940b2a6c5024dab84f22632502c08b0b4628144a385891b56380e35e86c50d4d36ae2cf858923b2176a6a1c47d22b2479c85c4b4784b2176a538c03701752816045890e8ec31d848d84947928e022c4b6892f12e6096453f497392e62a0c1428973811625cc17f8aa492db25b45388c4c92db022c502896c954f09e45534ad58abe163254ec1d921992a6e13c89db13960c045354a9184f22a4417f82f114f52a4653082f514d5277e0ed84a6928f251c2cf84990b46022c4ef4a85929a0bd44b44a738d8a1af412c86a2928f022c47b89d3013a251c045920494e30a1413c82fd13ad29b6142929c940b09ec94d49df84b2435a444cfb9004920e6444883893a7264c0458966932709e4548494ba44a48e22d1ca730466168c29f894b0b9a022c4e985c91536264c955859b0b3e41447fd90b90b5e2a1453892250be20a5c91c8d43140a03ac7018dab055a277a4c9c993150a167c2cd85af1fa642e453885f105323fec8288d43247228141d78ad49327167c2cd85af13262b345428ffb20a2489491c8a0501d628440928daa93a7252c11985a30a3e022c4e985c90a7e173454d859f24d242e45368a718d961af4163929524c129b62f88d431285274e0458a1f241e252c4e98aa494c711cc35049d39a860bfc4b949799c060d547b5494b8466168c5398a9b08651916178894a8b47168c53985c9253d168e1198a730b9a168c5368a71150a1734370827903ae167c28f858f12f210ac3228a6301d6402c18089d294c737ec03589db14c52a5e028842894e3167c2c7842b14e129b6045894392d223c617f893c8b4729cc2cf85cd0a7e08cc47889270b46094c7648dfb1dde0974536806b130e0bfc4ca492784f24382478ca730b3e173429f85c90466147c04586c5150e168c1298ec9128646ac777825d11e22a8c17a8926950f26ec4aa4a738a1607b42a2464594e62a5c543864515391896312833102862d1a7e9c279107e220484d888292f309e44bc830113293636026904e9537142c29f859b0b3e48324a3ca9912e1168e2cf85a3245e3f4a492c925128d2a563708d8c950b11fc89a4943921a1b1435e890f21661a9c2ff845d0c8220343e78e7524d5243e487830105fe23f2487c90f05fa250a486cacd05fa2432444c279111129c613c918f14e22a1454a9219153549a64198831107220bc9348820a55b09e441f52ab84f221f294ec27914dd249613d8924954b2a94491502986820162626c28518992a9613d894095331b7c03583b9183e069c8144a8384f22a3a4b9c93504f625d24b8c285150525b647d82fd124525664b98958925b25c44b6892c925f2a64497497184f225c254cc285154925c61428a98925f24bc4b8496d84f625b24c9c27913252a9613c8aa092e709ec494493392e624cc13c8aa492e724cc4b948f791ee0a1413d88f0a537250417e890a91ef23dc13c8990a4d724fc17e8908925f09ec497523b85a61b2c2b48fe5052e4aea614c01118512a0e13c8a82a3cf1b1435e923aa32b067c2048198918b232495688c495ab2b5417e82ff14312b564f0830115a909960638264a30b14fc2c385daa0b713cc2c64fb98da61b4408b905a98d31b1435e84830d4d29fe36286bd09021a9a4fdc2470135276636286bd139f11f4353498b8b763ee22dfc5bf14260bd44fa45bf86020bcc57d40aba32a2cf2045c08b0abe15cc362858f253a03e466483a90b9627ec0f083c9095202ac2d6858d0a264a6c12a92ab05a60bb40cf85ff0bd227ac4ec85bf0dba273c8f3898b039604949188a7e8b7f276429386dd0b7d27664ec82fd159927ee045929d01f2172c50f8d5f1992157c36286cb086607b412a8c6905da49ac2d691850a2a10a481789faa53b0964045528584f62a4270dc6c50d7a28543514e199c3216f42dc8e1a9c3338642dd8e20a4fb033c1d0525981960162926c6c505d615a2199c5bb066548be029929c8ad315a4128520f89da12f28dec1dd016e03da765c251003e0a8a740c513068d357e0d78d5e88b3032c0a480588617006400882071fca0162045c08b0da61af418581e108b203e48ee916b01fa12c405b873901964acc4e384051026273c17e91e695b311f425849fba50a08d222cc9fb01160c2c1e492b3249a49ac25483a903c21b4c36286d10d7a3a0405b80af01e6094c95381190d4e445c76583f308b249740db918500b2081c5108ad8a03b0a9c7a84ecb88560c2a740c30b03d627ec04583c9256649340f086cb01ee06fc06591c7023e4aec36986cb2536407411a498b84f6262a4fdc30b03d607b47f6808b079249ac25481e10da61b1436886bd0d4e41f420b89fb016e03cc2f049fb8d8a332407b825b1fa203242b49273256d168e02b89c686173a0405780b50866022c36581ed097a27ec2d385a31d964774562831b068210fc185823510964a72185c1ed0616) (ReplayFast.packedGroup 6 0x305c5cf836306b2362c69d84ef0a1e3fb40088039069a2f5c21080e71ade4b94277848f09121eb43d083c30b5e10b42a252e983124b942908468a5cf062423452e58916123408483e0a5c70db4970c7850f794b7e1df85bd196145962dd8cb098f731ec8b252d980920cda8acc227196131ee96e92d917ae32c4247848904a6096463d8d910aae16ec273857722b20efa96ec35f173d4b665cf8031091e122496c80e707821ea43d087190ef60c9c6c88255243a31ea96dc0eb19614b661af9165881a348211cc2dd04ba08e2841d08322ca107a39ac68d09ca15d2081c1050206041c39a4a87950e2c1c1d98b00a5af0c1c31686d4a233160488c52d58b4246d2929c09924a54b4e02b92d29def14f429b84da9de718ac3324dd19de63bdc1ad8dd0a5a7146c1a5495b92b601a44d248f380de01b447952d1899e13242a545f7a28a0a7a2f9c5f70be61b52967c62f0daa17dc21452cd89ea3fb2965d0a70a1e014402b9002a593144410d52c7934225540348a46a157198c85552c58f461df2961c5ed0bd61b52960c23121751d863708761061949c6825867f0ade0bb2880c27f03ae0ebc880516d826204cc862496f8dde40da4a7c96f05ea253a131c0c704c50e1e87b86f3079a45b41c34ff78ede1dcc3db87cf239a49c41478ff70fa14afe2758544a57716242ed52b78c52189c26d52b3861a069c3b7872d23354abe0eb916918454ab62d092ab8b12476a87dc1d721f603c294fc285126d4a761e3859f25371bcc2ef50ef80d209fc8d990ef2081466e0e8919aa4d743bc49b44a78dc6129a519c377074d247635985c4894f07641de84a6870f03341c34911922228cc13c891c9eef0d1c7408af38a2e1b52557cb850a8925c65578af292b325c44ac497992f23dda626cf131e2e1a2c78c4aa5989a2a92488c28504f62442934d0ff04de16ac7404af385e22bca930c5270c85497e26880509e3f3c7c1b08de69c0b3814186523b850216441d685c4a45f185c907c4830d51483636286b90bb14826370890d83b624328f3c6c50d7217728ecc53d0a6e414a8dfc76b0eb146ee29c853f20a5003600680c2a36b150c097c6ef0bbd04a60978005025131a62878548939301242dc84df044e14141ad8ae49383270413d89c895432a8463451a9962a0c045014357a36a0d5c7b383511ee530ce2728c328e4f00bc3934ad98dda2b6250fc5c9143d44762cc911ca06b18dc81a4e238a36388a63bc56718ed0fc60a383f0973700a45cd43dd86260f7239dc1e90e753fc678a8f0b06a63c3228ac5151fe1463e140827b1455457680c8322a2b31e843f24fc383c212c2599cb331f8646ea599cfc3166544d61398a8ea1fb0cac233c46721971efc3be4947928e27fa306c4e90066432c30650eb8b9a03e286bc5cb01f11c4e3d08712a19b033407b4aa184e60a045504985930a09ec4c045c38b8624da85bcddb1e2a0894756504f8a1613c42a44eed8aaa155c776503d887229422d6c513072a16b27e9cd9b06c239127d8cf151e160d846ed4d9f9b3e0d4c6d24f7b86c20d547d8490f83a6497a3fdc90f1611170e3fd85c29deb021c9044ec984ba32b272cc02d24b5377e28a8218995b08946564dd58b6e37aa6d5c5e50c1525fe4bf8f1d1b5637724bfc97f1b560d446ef497f92fe378a6d5c35906be3c6a634ca5b04f628c2553d22d08652a8e5518de31e760d8478e4aa395460d741b18ddc954737a41af8f208e7347748b580fd0e72014254dca9b1bd2377c1a98ddc953746fc1ad83611e352a467b18dfb06c23dea4ecc52d0a562ce2483c9071ba2375c1ae8dd4920f3bd41b1890693a700cc81e49938092011c758497f86aa3c9a4b6cf0b1e1a0d546ed4947941e0eb45034939a35210ca1abd1b506ba0d5c7b049378dca0c32493c4290865243e1d88b008b871b942e1490da1fa4102484c3551cb1241e1af8ef69207076c0e981cf12fd24061f6843291ff09048d548ed89960a8a41cc1150bf9208e27980a28b470a14553408b8b4636ac04545a393a6168c4b6808b04f2167c53e8a8921362a6a045c823011623c2411c5a312da208c7e9808b12d1168e476896d0b46162441c8a9091db022c4b685a30b122a1441cc8230d8a09548d545a3904631a42d1479b84f22a322d1c79b0b462a423cdc5a301162a122d1c08b0b461e6c4a382ff10711e6e3cd88f88b4725b42cf88ff124e23fc4c988ed04f20bfc551888b0b4523fe4b6859f01162a1c04588230d8a05b417589670512258c0ea90cd0f961d9484988ff05fe20ec2d1894891ff022c41485a3126d23b676488ff209e168c85b827914bd208e476882291ff09e443b483984f2261a411c82310724ab447f4839904609e441c885511fd20e6487882303a220e417e890091ff23fc4b6490192da162435e86c50d4e117485985ff0b3e022c76486df21d61f2c40486410a3e435a41cc96d011620e447fc90f0b3a166c36281ed226a42ca476c90f12da16244ec48239046022c48088fd05e624e2411c90f12da16244ec808b104623b417e88f2904725b448785890d8a42cc0f6808b0b3e16742cd890d22b20bf44848823120e240c82785a3075642dc47f5159905244d630984da8f370bfc47945a392da16742cd85a30d96096c82781eb03da091c3cd504f92da16742cd85a304b607ac0f682472476)) (q (ReplayFast.packedGroup 6 0x1f96052921d010231bc9488d468f5305f409a47a781d2328a3d0d1770fed1d760728ca28cfb125424b836106aa030c1b98d2e8cf3356c1af8b8e8c33042408386188c5f179c2f28619998a4a246b245ed8212169e2f283e48963388c06c92d2894f129c821929e8887186430884da8847077405b819e878b42e42ef43738a1e0d1a039c373085601cc3d3417788e640020b9c17702e50dce2478489163a01ce24484430d6206a40d286b500e60dcc35c83c50caa123459285ff1686108a221c3730de61bc424683a90856110c6908b290a4e2c9a1e2c3c5091612342158b22884728344d68ac9225e2cd21cec39f07361d121ccc7a507490dce039840709120e641b987a8873312c41d483990cf2108433e439989620dcc1cc81b9073a18bc361842308ad0e661ba84b106e601cc1d485a7073217b418e80730912136c27c84ed0eba2c1a1ccc4b1090e0ea41f48457036e06ec1cc86d5084a0e92258c7a106e701cc203842b07523f0c03985ff0d6a122c0d281a90d621234258896b136e0dcc218806b208a2d12258c3a9096206b47e180730bfe1ad40d281a90d6212343f28d21135201ac218904516511f96039848d07f240048e5894e8baf13cc27685d68ebb1f943ae8d148c5f033c0e181bf090e0ea436a8b0f06360cfc039848907520f0427984ed0bae18ba587c42908960e7a4ddc7e320411f961ae8b9e8b4f169c19f83a482e705cc012439b83720e6c22d47a989162cb21d0c39f07421b2c3d2c1bf085119f61cf83a10d8a45ea33cc45308aa1b148c0417982f2446a1e0c6790cfa136a039c7a9085601ca050d285167101ce1e092010f5201cc05087a50912122c59683e90f511e96244842d082e26b459a81230f491ea6244848d164a0ea405087a7088712346908431165226a4221806b2216257a3d3c48f091a2c623d2c6b5034a06a435890a288e3033c1d2407380e6122c24687a108e22c8a3d0c48d09122c923cfc4bd0a8a143c1d24789812e0dfa221c6b5034a06a4358900887331b2c1cc842880e701cc221475d86be2e4a389c0cf213918be4678b0680e710ac23b842d00e513f628684fc80e7122459a8073166e181456444fd8c5e136a221c42b078b122c2448b2c877f26ec54340a189fa01cc05083c50b6e1384247848908860efc3d087a70fca1f845b98b4b184e322a27ec40509fa02842db8073091e122438983f71ac61e8c3d687a1077e0d8c5c6471380e602842db868b09561f043f4857889fb01cc05083c51a1e2e7c03987a501410f16270835d182d0dce245848d161d0c8e3c78286814302841e092008143110c050837300e61384191437380e61384247848906e600c412c8baf0b7a33e21b9c07309c2123c2448c3506521de43bd86f90f420cd41df85bd091a323c27e8c9a850f123c24580870aba0dca050cd1b0886028412c8bba81430a1c5fa802f091e122412a8c8b18c216f4074807f030e0f1438980a0850f0f042478489007609546458c610b7a03a41e287a90eba07c410f828704ba30bc9038cd289fb1084581444386ba0f041b1920116e50f0627e83c087cf0dac97084aa878313dc69d8c4f00e62f5c24784891a360f041f3879f08860efa1f3c4c90f0a1eac1b58d0318421e8c68543c1989e2eec6278d1b00e62f5c244848f0f120f043cf878506d6340c3d487190f5634ec264848b091a2dcc837802918c202645d48d0b0bca0f9c00580a48f13313c3c44d3b989e34ec2788d149a77313c0398bd71a1e1e9427b8d1a8f4b123c24485b7077e1e943e084aa989f01cc5eb84dd189e13dc191c3230ef234ec3d587a2982f305c6b74d3b8ef21dec37c87a1066a35bc6b58d3b1a6d35be24784890b6e0efa69dc4211a4312345814cf9982e0efa1b6c48f09160db263dcbc307f62e8a627cbd709ba313c278848f09120c8c3bd87a1077e16ec6534c4f89e213dc6c24c35865242643d14c17a58a0c8a5ebc4f117ae0d7c1ae8b9297af13c468a8b9f86c62dca3d1c5e5091612341ef478981d2322a290c48b091a1794255852107bd12ae24584892485110e2dd8c8a86b3122c24685e50ffe42641ef407399f20d645cf87891b16110c0399159148d0dae247848b0aaa0daa221c7890956362a039c21f00e608b4627407386b21e246c587a70fc21ea43878c7b182e2e7c01584431a42011c2838073186a039c6c8929917ad1e2663d8c17173e00ac1ac848f09121e2410f82311962313c0758047078201cc38787a88f132e7c1ac848f091234ec3c487a325b60f0269dc4431a4213bc1ac848d0cc64b042a58c4f0a1e40e469d4b4b897215da19ac48f091a0cd2255c3590912123c96f444398f6305c0198359091e122422184dd06521dec3d083bf0956362c27591651b2112ae1ac8489091e31ec60b803308861374194877b0f424b7a221cc7b182e0d64019848b0912110c6bf83250efe1f040c58468888731ec60b835925ba35bc5a5848f09124bac3bd87a1077e16bc9768d910b6e362c2458487091a12245828b071606110c255842f155d4bb65a5848b090e12342448b05160e2c0c22184730956108c56a86d486db02041b652eb98f6305c1ac92dd1ade00cc5a58327065236442718d8b0916121c2468489160a2c1c5818443095610bc211900f155d4b76019832507874264972435986b24b74690435998f6) (ReplayFast.packedGroup 6 0x23448188884a25f008c00e8021002e211a88dc1bd0da9442e31682c4a1eb05b417350ef81ca020427387a0a1b721bc198886c92e748f403a45098a1225ca455c8ab245a236a854c48302da108a3d2c7a5074d40e618d831d0b3e0f1c1cf48dfa072237c43250a388e6410a080c1d100d2040284cc6cb04d542260be8484a0e30c6c18f813b027a41be453922d11ad239e417831906360f5c40948e3a0de238c37188e6a0df1b7436f88e091bf239423088dea0870c7418f9256a07340e4231846511b940e6430845f10bd40c62d5831b063a03641d35015836e06bc0ce50099f020d846fe4ff786360c742cf83a69f7b077405b8fd101ed3e8e2cf839e9f1f05bc8c54e0986320c6c7d18e0906b63e3a7d2c0d91f793b66947902f02364002697c6e90bb63b642ec44b1898e134429b828c84db12c4136469d9a5e294a34bc69d0d2e1b527cdc4f30ac93b4e224817a9d370e3c92a4d9184f228a26adcd5b1231362e13c8a309b0327141808a569aff0f2c2ed49fb82ea27ea6bdc3cd253535be37486170cc9112e2258416947f0eac56f4a23947e09ec511455f8abe158436a4d65827646ca6adc2791455351e4898279144534ee26392329a5f0a1448c4d099a5e34244a04d2f85020a144894d2184fe25d22b2d09709b615941364d1f85e22bda68cc28104fe2592689c4c924551856307861509b5344668885bd1d3534467cd85bb1f49342613f8a3e95072a0c4b24d0180620ca211ec25d0aae2174003823c99f316e47694ceba2ba15e2610c4d5184124c614082731261334613f8273125524c613f89308527179c1494cc5806232e6271850718d5328e2d0808a97c30b745f0823e99131a7c82d4c6f827a40c48e64c5f819a09ba627c0cf0b3e0f2c3a24129a1b604a261ac6372151156e1b0855b06c93086122881c982f00a44b54bf38ad611141bf4bd7871e4b4a5e4c53d256d2efe92990af06f52ee626884cb0a892ea621a9252973f482c1c78fed0022004c901834a8473097411c4b958df249025c7c38324812dc6100826e96af18849304b4b827648d484947f18fe241c25a2c27b0b850d062cf8341074929b6536901692430a041428920964713ac2e8858c9633097419c4b0f892a4522543c4d10996152a537c4cb0b19289e0a68637202e0b2c10082d893cf3b6c16e8efc923b1b743b7877110121fd448e86428e6f04ec39b49dd844a190a4e6c0471393138c94549b7899e1354151901492af0b641644847908e00923f6c1d322d11e9e4498acd112e422444c475d8ac60dfa0c1c27303051d462a185da8a8314ec2a084da8e9b463c89a8a528df7139c27184e91f7519f618486f30b421b5233cc62d058d1866370813d242a47ba146d0b90bb108e637d81fa821b085418283091912043462f8619051a2d3465c823916e2088416e8a270466334211cc28d169a32e4644810d0c3208e468c83050da61b0418383091a2617642dc8a7914de0a2c534428d821a317c11c8d19191218645df87510e2e0a3404e8b7113ba491a086cc8904a62ee408680e516e10b460178187015104361848305242e340411c8d1904a62ee42aa82d119722774086924b1a3e1c643f6906c85a30c141838b5723e634c46848d1f0e4e2fca086c309060a485c680825317720a3418a821503ca2dc44ee804724961c4437b810d020e34242018bf2847332240d981bb0612095412c8c5f0c322ee411c8cb923e634c468f8bf303320ab40c389ca84732ee410a8305036606ec18482dd04721d3439f8cd10cf20b445f98199030e273233cc21504662dc419c8d128c5f007c00981348c33085412e8c5e8abb196487a43858ee61f3c8e1876f10121edc39681db094e1b7c8e6813d23de0cec87791b309c201247fb43338b32474a0c1c1f51d5903ee0c6818b1c4903a60c180e90186328c2de86d10d7e0ea42ef83710d8e06d40de80fb04a60bb40ce89ea81d303a407dc55d03060ea40e28491036a125c07d8a8681d303a412c8d7a81d3060c65180e91a22139c19985bb0efa1f9c129902118dd0cce0748d1109ce15743fb8b8e81d3060c1d486d1038a1afc0da8333172a499c5e48d7b194603ec2ee80e90b762592199cd47070a35ec4a78d2f03060ea436886bf092e328c2ee8332870b4a644a78d2f03060e140da81c503060ea407d8bc90aba125c3d389568abb060c1d48679242234420c1d2111a22060c33e8b8e8307356c9088d110eba030c271843b00660ca43be87e70f061c643bc89b71a8e060c5e4825318de021c2ae4183a42234443ae80c309c610ec01983290ef21e0c38c877d0fce26dc6a38043062202042ae8c6f0c3200346c0862f04aa060c6bd4619a42234443ae843b0066186418881e50dee279c0268d2e8abb4844688875d087600cc30c80c30086138c18881e70aba1bdc3ea89e70c5e34bc6c0804d001926de7f992111a221d7421d80330186138c9488b9524ce31bc5e48d7b177e4874810827d19451f960f3807f0ded1d769088d11171e19f401689b71af60c943c1825917922e3c38c875d0fc926de4db8d47242234445c7867d09e2139c2aa87f70efa1f9c4e481f1006e2f2404084e7005a124424b85770b5e49d43d049c9846633aa4dbd2111a222e3c016867d25222e549338c6f179235ec03f84e70eba1e824b5c0e51391253e24a849706e5))) (q (q (ReplayFast.packedGroup 6 0xe842a1821f063608d415f8453093e209c26b887d00d6156226bc31906363d847b38df506b621f224fc0170a860c6c18c849f1ec23d9c6fa8f0b06b609e4417449f802e150c10f831b093e09e441784d70ab337dc1a98dfe89af0c6c251c35506c23dca24fc0170c720c6c6ed8f151e1a14142ad4453802e18e418c831b107e208413c8ddb1e2a3c3424f8f0a857f005c316831b063e48b426c84cd09ae134c5e98d6f086245ec15f8559108a20fc426884903b6474a15fc01706360c7c916862d1ade101c011831d057e128c3e684528947074c00b8431080e103c8bd838b1b620bf446f885b2012382215fc1d3002e18b418d831f245a06dc0df82bf23ba357c8de83cd04a635bc8bd838b05ce27f21a8c3511bf50eae1d4927d0755106641e8273107d0e8637785430cc90e2e18d8893113e227444c887717a6474c44b433b86360c741d483ad076e49f4468430f8d8a1a92149c3611df1097e7f4877682c718b41644161805a25ca070c66b0cd2131205ec6772165008609d917f1845005e466841902c2038412f868506360c7418f84a3245a005c19d83a9225e0e2c05e80dd189e00844528f910f9620243b286df06320c6c18f86231f3a029c849863f0a4a0d6c1b085e70c163e343fe87ab23d102f61d48f910f9620243b287d303aa1bac18d831f245a1b7c2448685074204ec8428f9d0cde0794023802b07a2424c0538495061e3fdc2cf86d7017a070c36a861f0e6e18fc08185e709c2182c3fe80ff0dee058c14943a1914601ac415438b8832058418d831f094648b419d912f075246b4452433b8636128c18e831f074248b420c81610dbe231419d851f225e3e443e58809014e229219dc25f2576005a010c8450cce3e4200bc31b063e128c916841902c2038412f833b063a28f432083a1071616cc06e8023003a008400b86d91f22211a36cc3190636204c333c7c90f2e1f2c40486df108a228c45d813b0c46421405391ad0cde277401587090eb644721c5c6df09120c6418d8fc10cce239c40987c903b2211446188bf114622ec3cb813b0c461644060870507161f5a36bc31b063a0c7c36186c50f49199e7c88a9d1041190633383a9094610640b0831b063e48b436f831913be1f2c40486410bfe105c09186d71086213c90988448daf076c18d831f245a1b7c6bb8137027610a4454861f1529190631f86410c4622a2337c1d51aed199e18d84a30832097c2669251080e0f648b48ac514e6357a30cc4e3056a141484844a388661066070842b118d0586070825f06360c7c83788d7245a229c42684a302c2238c47091490832218430c8731101a190c29388c08c3321340e5831b063e48b4453813b0c32055a20cc8a706762374245906f09b2008c44e82a1215a22bc337828b0d6e1da4849416183a60c7462788d102760cec46e848b08321d8c8db81f321822214063870502c2059c43090a9115d10663958157083222bc178889c883310644308619824a227220cc4830831128e426831b063e48b4453813b0676237441a81d109461cac61188c0894720d489a848b0ec61c142518b7702ce0a2485688ae8c07167c2ec45b38756460446143ab87560edc469450199461762251c861106a058489a8704867711dc82140e181c22252158c1dd016e4332070d12f01c20576266801703e1038612f86e105fa188409e81d305621f2c0ae876f061a0bc407086eb19460cec20c85890bb2147c7de900b115a01ac41644198dd6453a19dc6eb229e2162158c72d1012055c156863e82bb1174241847d1cea2182070c2fd0832097c18c831b01c210cc51e91051026216a070c1d30dc204f4310848d0832097c18c831f086628f437690a308fa12bc07085ff082e048c344861905e21cac39686a50ede199c33b830d0fae16cc45840e18dc20bf40e9813d0c42123418c831b063a0ac48d89231208a2034403880f02461ee43ba91cd061a0bc407088632546217c1ad8fad06aa10dc7cb40e1833a05740b6870501c236c4416425f84be2284475885111561364266861d00460c6418f86e105fa074c432833b082e048c34482f10e5a22cc3b7816d061a108c41d828504f209fc474888b10ea328c47f8241102a1b0c13582a11f9e44c219dc1d31156117423f88e509461f2c396880902ae0ab48c5425f85fe210456686d7103e1364011831b063e1e9c44e84890602480442b87cb0fa61f3c7c7872d0f6e1d94404877511364104336845f05ea223c0b6833b113248b4150888d102a188c8db887704be1f6a19dc4890dae0c3c310813d06761b648e091ef0fb646cc30186010a011e9e56686d709b2133430e842b11262264180885724061cac39887b5101a1e9c5ab9039113d480e18c831f08fe105c215812323e62262900ce7508be0c0444d8f8f10ad47ce09e868891ab23548e9c59924ed3e3e23c8f8ea0df0c6c18f86210c4641ba076c71b01d944d606080bf2269472e37983cd0bb91406015850102121c9439186f90f561f541f1859524824732149c62321260a4c31f518f89c21bfa455c31b063e04f409d88aaa3171b7c18d831f0c7e0cec31188aa915322a429388a2a3030c6c18e83a9076249f445d517b8dce1b6c4725177910a09ec470516986360c748b2c3cf07b2033c1d3515d8db643ea8acc33122391716372827b0b8945262c88593226b) (ReplayFast.packedGroup 6 0x118c506489f913e284c22f8a0a913f11842328b30900712442498803159d22761d88a0f08c22cba44dc18b23fd22662488493092e2c6c58e8461140d223e13d92a88c53124424b83ce808b011c02480448c4f223c570444b8c52189c365885723b503b60e880ec888b11142254897a30a20dc1e285dd0a72215a44ac6eb22cd04ae278812a8ffb179c272868d0aae182c3fe8ff301fe2f821f1c10907c5224e274868b0e021ffa401c8031591223e4f4846315b922361a6881291173fbc37e8be7055e47c429a48898b26076202ac0551385221e616837f0ad61a9a442c0d70049220e0d3815884cf0bbc0e3826721c5220605c80b110590e8e71183a325a504ae119906480030004004812a90ff04241f2487d8a22143c02c802490f714f41c583c102f509962cc826490f329b4969903490ef1b2c35e8664854b08b415281f090eb136c408854481db030409e806b0caa03b2439c543063915962898af2802f005c2b24871802e3e6a30ac0170c2912c600b84b090df005c8c6486d802e2f22434c0171841150600b85408887005c22143c1802e0f0227ec01709f90a3600b828c82e7005c0b943c5802e0f12433c01722d902ce00b80b290cb005c8ad4863802e46ea430c01723b1217e00b92b690b7005c88f4859802e3bda42bc0172231215600b888890a3005c6a1484f802e4582185c017061510fe00b843e909b005c94a484b802e2d02424c01713c9211e00b91d4908b005c8be4843802e471a420c017189520fe00b9096907b005c623483b802e445a41bc0172171207600b881c8d57005c3554835802e41ca419c01720d520c600b9052905f005c7f2482d802e3f9a012c0170049136e00b84da90571b142ef48298376446a2e2c5930b89209e36e8b56894f076c253482581824402046c08d24991cbe1f5872e8683035c1a048218b422dc240fc4e9181120560eb929e8cfb124433e407380e630023edc073192d1f5e0398d068fa701cc5c147cf80e635723e6c0731ab11ee60398ce28f4f01cc6b047a580e635523b1c0731a4d1d6e00b90c48e6f18c442547318dc2484a397c4d124351c763188c3e8e13033c3a240ef8dc603ba36ccc3508651b5e0188c3c8d67030487d469d83a60762333c0c10ccd19ae21882d88cd319d435246678dc243ea32ac3310f2e1ed41c686b31ad1097e12f91c28c83108487f4291a3de0a448e645b38c92195436a44d98b96174c96144d7962a280c2318b12893f00cc24f44d38c521472266c0330212127e93c832888a71bbc33185de87570bfc509438b802e19ec33f8ef68677155c18fc02d187503ee07d8e3a863b167c097431b9262244218cc14d0c6e3e1a13ecd190d39076637290f2830313ac2c64017802e2252011c1d324d61a2200ec4e90651005e45c802303b2007400b843103020eec19d883483b322e4011801d076e060618e801706320c6c409866307560d547b140ef83b20ef40774023802e10c401188c1109a09f40c080cd063d09f683888c1075200742d7883507ae44d403581d1233640c439788850e3a09f4078431f803a16bc00b8319063645dc54d866312d906068de82fd10c1008e1d4801d0b5e008c1eb9031063d05761ad8f6080470ea400e85af057e09ec17f82fd05e2008c1e7903110aa42a443d40239116219445980cd22750076465815d002e150c45c83190636204c54d83a9003a008c2c7859f0b9606041e6887f1192167c89781d311721b9c70d845307160bfc46a88da88a710b400b41819172060400b8453105620c44138333085a20ca229d12f1172060400b827900d621e4440813b0182418c90c8f6b085e220a011c15d002e150c00e88b906320c6c54d91db2556095412c802308a621dc13c882888a70c6c00b815d0a860c6445c88130752114c2188f6a88a744bc45c845305fe01ac41d402389b2060401182a119920b9c2df841983ba465200ec15d002e150c00e86ef0b424354116835184aa09aa00ec15d002e150c37788b906320c6c1ab801d2062435412a90f708620f4200ec01702ba150c0c0801d09a6493a18fcfbf057d0c7600b83190636204c3318df506a237da0c0c01703020b340ae42bf8dce24320c0c2bf030221cc42784cd0632134c18d88c30a9201bc2ac8df483030afc00b831b063e48b40c0841902c6430c818831c883306fc7fb831b063e48b418ec31b0832127c41e882510d2436c18e449f863609fc41988211062127c417441986320c6c4b68ddb105e21a4034884483030afc0c0801702c6430c06690f70b4219e4377862d060e1364011841901ee06d436a82e30545106600b81630832430a0c0c31b17a60c7c9168137037e47746af83a9079a060420cc25321ed06060c0883d10de21b4434886710e2074c37391d2830346f44818419108a22ec45e88c110fa216c3738d77018e0604622441986320c6c4b6841904e601bc8318884893f01bc24f43ab86320c6c7b0835f1edd0c760358df6857f0afc2d983ab063a234a1d5c0cf237a218c17e889e863b0afc42788c306360c7c91688d9027a16cc26b88e10756019c37381d306320c7419891d31ec23db4443925b22f209547ba43ab86360c741d590628b670afc41b82bf109e0c6c18f922d11b204f426b88e10dce307c46144d78862005a24fc3311bed114e83182ff11550afe00b862d2262)) (q (ReplayFast.packedGroup 6 0x2fc420286390cca179466a894f13a60d5466d4043876603a420381bd043e08cc21d822d010606d402280c309c600cc02181f7174206d40de82330186138c1168083043e10ec0228033008607dc19086d1076603a435f8495092e0fd45c48109009a22840c28b7b0c520d2494385d900822e0412a81c516c101362f2810909c600cc02181f7001a0ca402690b513a61de43c187ab0e520f8c39281cb18dd011606184e300660c440f28043001a0ecc074848716ce01141b087d91966007411d87790f061dfc3bd8fef0f561ca438787ef0dfa21745f380750a6a14cc2c980bf0c46054c0a8863d02061bdc09683f502be32743908dab0cda169a0dac3ff0369071618a81e5010e08e20dac1bd191a0714368822d04de08cc04180c3001a1afc0da82590bb22274534825d04a6318a0dacc8d16ea071400681b501ee2ef4072893c837b10dc1b482d5037a41fc5ba8bbd0186003436881c50d7e06d407b8c8d0bb22274072894086d30b540de84370876030c45583b301d21b1c35f8037080a478c4588d1d0d46348c26f868d001a0ecc0748491092612140be83f50dfe343216ac437018610ec0de82d5076603a41fa84e30066010c195877b0dfa0dc40848b891ada0d841b443718186138c21d80330d7e1b1c01b91e30d460cac3c18729001a0ecc07484910926422409642d5915606f41d980e9080e0b521b4cc27193906f621b843b018622ac1d980e904b21014458863b037a101c1fa836906ca1e0c3948719001a061c096800b05a10da65d08b89181e41e440141bd836a06f40cc80c3116218ec0c3800d076603a42488493090a101c1fa86851a46463c68642d5876603a424981b5037a066424886bf0d8e10f2152c2cd086507de11188bc809b01340f2810900860c4c2498497056a18643bc8bd50aa21eac37b887f00f20da41c08b8082cb05943b341c19f161422006c371076603a40fb800d07fa4a24667400d83ee0dc41d980e9054a333c66084fb16d60b54061800d0382104465d434f8b7227aa0e0c22500860704455837117da00ac271836106ca2f5464042d5838222ac1b88bed0056042418b823320fe07c465d8011006e0d3c5d98cbd030e0d5402484c318b64a4412a8cbf199a43bc64042a583ee070445586c7037a0b5417682a5046613c483f81f11162004400a8037069e4a3c69e8c191ae22f6463e8ba11a460c4c0248109030e130e3f287110dad0a960de82d503ee070445583b301d206d42498497018610ec152809d0332130c12d9265082213346a944c3887600bc06188bb1ae231f45d08d23062e04240f3807f008a43c41b242a58d8e06f416a82ed03ee0a941ffc3b3080a03a2152c0c30086070445d8d7117b231f45d08d23062e00dc12c8365054a364c3bc8c511fde0ffc11291a10bc60abc14f42d583ee070445581b5037a094c0cc84c3018610ec02182d50be213ec0068853043e22e45d88b4f0056102c5de84e3117b0d845ea8364917307140da825301ee10ec0619291076603a445c8b8101020b4438c8783100610445ba48b9801a07cc0e286d104de030c21d9291008a22f445c8c94917b10ec0c386d10d7e039447d827b04aa176448548b981020c5401781e5193a042437b871105a1214e0f281f30876030c94886d1038a1afc0da907f03e222c400a82550542176407b826f055e0c6c5b38c9d176232540228be7062e042472942d584a608dc16a8bd9099b2e840c3802f010235c4084831703820114266822d18a232cc0f29228899b011401780811ae2042418b907f1a46138c1b283610ef21e0c26686f70e321c0c42944c384a608dc0fb81c1115608cc278907f03e222c412a8011069e22ec16a8bd91742348c6c98cb3117a43ba0fbc1f7055a10ea0fbc2ad09e2070411981f100220d3c01b88ab20fe22c4249849716aa2fdc5d28bfb09d20d54194877d0fce07dc609926504aa2ffc5f28beb010e230a0fbc4e90d1a30145e784c283830dc436886c7038a070435f8495036a06f43668493196e49b46738317117633ec2f282ad17e210ec45c8b6f059230ac1378c8723220794176929104aa094c66f8cf50d462edc07b84e50aaa1a340729027129207dc49a4371854e0aa445d8c19117e0dc2461c0e50f412306008912c917f04ac67d48bd9742348c1aa8d3c91770ecc20380e8917313c41179064916701a400148b1916200cc0168b5491632fdc0158b74869f125424b834e915f0884703434f8a1e0d3a456c5110a9122ae095837091474a4c1c048a186b60d4c5ba4129806604a244ecd1d0b723232192c033025a41e4192489b81ce1e82449c5e71125226630584c120d9200e2718c36886f198c16c43b387661b1c35f845d0d4e1624249849724ca1a9421b84911006226444e840f07f20f3c6018d3f1136355a401c45d036a06f436386bf20d20ece21b845d036a06f42498497113e49ec4018423033a048c45181d5027a055c39687cb05fe44cc59083b312d110de2488ac9086e0bc457a443789222b2421b82fd141910de24888a1151a22ac2498b2d08ba06d40de84970846067c4b1905904f210dc64e48a18d8e06f447f824121422282455c491251222ac57a82f1159122ae36381bd05d510de21b8c94915313c42ec48a792d2117c4b048a594ae117c52748a3a4fe26aa450c4910926118e44f8b37165a) (ReplayFast.packedGroup 6 0x76e16982cf03b6096c1198d7f0afa07b40f58fed241a332424c865d16c22d3c2df82eb034649cc20b41db85a6161c16786ef0a86197432880f907520f2c2e58911199223345b081db16ce443c472867b065a227c25087c920aa2dbc4608fdb085a0b9c1a4823709a607cc132c9e305fe276c17e82651431278e4f18b7186022b3a5b7c499090a2dba4f1c9cb04ca278a5b7c25524220b9c0d1841696d7095487b4b678b7e2d86664841891a705cc012848511a52d5e8538421009a109400d84171da620a24b9c83712e5025604a82508ad315a412d4b55824a18d25a7ce5b09092d06416842100b12cc6523827314f92c7643180e890f71bac5e046158dd622e48e784b110f609bc30a4b1ba5a6143c81a8346961f40247b248e191c203a2579c6ef09612b961568f24954f1bac35345ef8bde04824a4d02f154d19560b78654815b052c056472b90c212520e7c1cf061919560dd882902da25220acc13d02b219543954217842e408256ec375189d08e610a823895a73b141128df4813706dc04d882e958b0c1c41780250186046c1654ac1829e030a42ac8551e8507d60fa826290ab379c1ad8f2a8c6718cc28e484b90aa009408c884a957b29544c18a43235a29420c1ca7d148e060c5744aaf860a030a54ec6150d452a465488363953a0d8c1af8f66953b37d41ae8dfe86330c6421946df844a1b7a54ac08f088e0dea539c1411591292615f8a4889f313e47f6473b80aa1cec0614a6d832a3bcc20848bb85b222ea51fcb0b0c0a2c3251ec10d16c60d8465249b980b221924dac6eb0d45267612c80f8931f0d7c9584585933a26d44c783331371135e44f84d6878b1bac2c283c49417138c26f8f2293fb00ec93981311086315a2f0c5e1160d27a615f8b0693cb0c5442c49df8c620b1a33cc6630cf1277683b91af0851274e8ce9002938718c416549ab802a124246fc43b11bd25ce2b884da924f136c888884287df0fbc242467f9576249c58346438dba190a177c2ef0cf619fa461c8c31c01238e18280e9030b0614471494f8d86253a4b5cf691c020d547ba40b382320fca056c0ad0165253e2b886309293130c34149418dd6176249ac51d09b524c621d91a2829f00640a74929a02e43fa493cae913423e7458549118366070c07b482b8d7220aa0bdc43b20f90226485808902f524360ee819a921703d407980c2921318c407448fb809e086a473c8e71b3e0d844844179890a0fd40bc48eb8dd20ffa474c5a106121bbc42f80e891cf394472b835b1b3923962b088e38cf6136a470cb0f0c66136a46fc43d082d237630a88768cff19fc26d48db87b2204a46ccdf51ec23da47b38e45005625aa46bcea11d1a0d846da434b8abe0d2a31ac6351d1636cc1aa8e908c6b18d41b083531b5d18d66d6835b1d0d18c631a863109b523562b580e88caf2404090464b8c96195c074462b8c5603a20a7c01f029d234e08c841691a30b4c466c6510cc203a2465c2270e4923268c483d0918f405c21948c590c61a9a461cf6906be3df245fc1b3038603f245ecdcf1dde0d7c77548bba06a10ca45cc6c10da617621a2c345086522c67d78d511c1a0d4c70a42939ba222c41498dd291630d4c1aa8dd69157240449348a19fa6393244ec51d1061226e6648c9090f721dc8ed48758c5a1992429c1f3042a0c5416084c309b520f624283c11cb520ce37486a2903706e40d8819c9023109407441958d861ae43324191832a064406147df8c720b623eccb8f0af91da642f81c48ecf1a6421d473b884e0d22392c4e318d51c8627192451a011b7e023850715c91b5e41e82ec8da34a3c14f81450da1093e14a824f00491b5635d86cb0bb91b460b182c90a1a1512366c6630a9a475c21943e5885a10a435d86c30d961b3c2ee8486870313042a883e5086a0e02363c313062e3ca235fc92904e6245a355c01b003214dc43d43b187621aac1d68a3e8d570ec456983b715a1113e227882887170c141c580e88b8f40bc2e3926c87632b0455e83b1157d1a5e0ba8171004919b631285db21ce03e2312d29901f1165e39c897e8a4b0f2c80242df876e44ca159c3b9057d050e31086e10f32189488a81430b2e16543dd87b50ed2201c15991b10c86179c08582df0a4a1cea323c6ef0a864352126c24d02ea44e231ec4eb18d11896247862480a7014c02780c2823f047c2fd923687c717941f1463b805a226a314c4e11fd517de8e2814507e517ce27490dc84db14541368e228bc3227c0a040a78dbe029c8038d6488af0df41bd856b08ad16ce061886502bd169e7a485659e460d846f542679c7a38dc1b08d98801b00341334055801a01522afc00d0ac914ce006887489b3003426c4519801a16ca266c00d0bed130e006855e892f003434b4495801a3ff2249c00d259d124600687de890f00345574089801a022221ec00d0be510ee00692c2882300347bb43ff801a4b5a1d9c00d10350dc60068b8486d3003460d4315801a451208cc00d02310b56006914684df00344084239801a14620e3c00d0d5507160068832837b003432341b5801a403a0c2c00d207d057e00685e0820700347fc40e9801a1b52061c00d038d020e00685f31a550136006805506950116082817f0259010e26884cb0a91003645d804316de33ec00683b301d21afc24884950d9a0fd4204843319ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fa1f5c2590497092c2c4808d017a0b3418380f921ae174c2e8893107d63f3c15d831501d2215c1f6851c88874954932801f20190fb69088cc9086610844fe84171922121434085be87d7092c07c808d017a0b341e58433186a082410383e510ad092e125808d017a0b341f58fcf03d607b49088cc91afe483421989fd04b615f443d8c9101462d3c20b8421205e116442743eb9abe092c8e7808d24de02f21f2c72f08650cce21989012459092e11980bd811a02f42c08587049602d4057873710ae18c4104885a8497023412580bc858721e421942938c620b22125c5870b0203e46af90d70c62174c4ef82c90307082442940bd817a023412585430305092e05a80af105e0c1c2ed8235239e242c10382c7023620ea0edc0b5015e20bc183845905920b0c41d86d50236242a0c1c539011a02f405a80af0e6e14fc26d9211016e0c1c2199017206a18dc02582070a6620ec30e83ed052a105c43c8add090902f605e854323b6166c39c40bd811a03e41e58433206a4b4c2f480bd1abe18dc7c38cc9245a0fec486901722e224e4103820910f20b6c0c181eb109e076c26b8e4b1de23e0c3a58f6483b725b414988b1114218d43a588d8830703e4875853f0baa238a05ec0bd10f102360c1824b0b121bac292808d03b60ccc05a80af086620b426c92d30886461495d889707d60f92221c08d0306076c1258589066613640f982150dd6149496980af016a02dc11782530885136625082348887473c9068442866702340c1824b0b12076c07c8d5f09420cca249c3550cfd0cce37585d9239e483411a8e1313b5092e0c18333049602dc29f853903b608bc24984d90c2b0c142df44d981ea03cc2e685d5079610cc05780b5105a439c05b890b02f6057c4699259084a238c5ab44938306092c1298333016e14e48b586d70b7d0e867b28f7106aa37f2125c183066614fc29c81db21d6332407c89111abe0ea41e585d5086607ac11790c10742092c47180e90ada136c12884930032429a125c4330a3e187c21284fd24b2092c1248025099a195c098890315f2345c7bc43a1866603e42e8825a8667076c0c1808d074235fc2ed88b9239e483419980b7015e02d411a92d304a6110e07a8433105a10a48d7890103460ba404443338742176c1d491cf030635fc0ed808d046a33246af92d3242210cc7c38429235e0fec4868333161e19fa1d0cb6b04b2060c04681db046a332407c89111abe435c62082550ba6161c2c0843311c2124c3618857085222fc0d182e68667227c4ea80aa83b7060c04686ef0a86112c1d0826503b60c2406690c125aa435426c820510e109962a185890c29076e0c1808d08960e8437781db04b209920edc08d0306112c1d086ef03b609968ed84b10b36110a0edc183011a150c22583a110e61bbc06e840b046a332407c90d703e6076c1d4842d080e0ccc89985bf0f920cb482a889f04ca3e047258f651bfa01fc271803120121e820c1cac714321cac05a80af030603cc546915e8307060c5638a19150e2254568c4f1106d28665638a190e571cac2198ac71abe060c2c48ad109e2152c2878f8708520fe43544ad188664b4427884fc8e572b1c87589110e56060a563c183156b1624555d20d0b1221ea4edc4331f0e10a41fc90328307276c0c180b520bd2a36286850f086620b421483ed10f9299e31192809437046c0614a198a7a02d40f84449842a320c1108b6c830748444ed8449030643044d1c4f12175060e4ed90a50892357c664808d09e2152c287850d030625b47c384231346360250bc56d17b511264ed853d01f20f2c29b90eb122212543e385d50c9a286486082b1142e4b24224885900223fb446088de9433276c07c90eb122212542e885d50c9a0e2c2df91bd01924af42b6825a942f091487b4a03a496454c81149a3934609cc1808a9293b7276c876808d219e27e641e89708e73473c37784b10e7127c623189e39bfa3c4c1138f8093bb1bbc33249db811a25c441e90cf056216fa4b8ca3905fe295a493c0470a0e14ba45fc43311c21b0c4ee483d9b7a42da39cc4430cc9076e203840f1219023604681db079a47dc95d45038e72140c17e8ab48e73140c4fc408d907a02d40ed83cd23ae07841c386f30e720c14167918512e214e48b591dd01fa276c8e5859b124e023444b829b10851ce60ed91d70de607841e6883d059e19b44b886630a7245ac45f91dd01fa1ce44ed91cb194625fc2c249db816a172444b8843062a10f4204812092e30f345a3458592e22aea0edd1f7059e20f44ed85db01e603d41d488b91afe02d405b81db04a6484487b82d302be16148ed49db84b220f641e83cd01f1268e4e2827313a1212e5288a0d151a09cc07d483d83b62d843ccca0d05fa2b22199d1a906660bfc17e8a1c8b0b10b42c78e810b0a20f45648b550f3120f650182fd157d1e664f88a1710961e6450d4449907a112441445858b0a268a4eacb3715da26b45068ac7159121ce1e58872909727540638a1686672b445558a6706662b5a269c3c10bf91286431887a83b7076c2c482cf05a64aac32e86c51369076e16781db09a602d405780b710960f2c07980f505a61bbc2a1865d23b6483445c822d04a607b425089db036e4964216841093b70bb42df484b859e134c3a882d289a709640ed444988921212250c6d31095) (ReplayFast.packedGroup 6 0x5767b3815d1be927c6018922093cb155c91040a7a58e2ba458589a1014e2c1a4f1d0190651026e0df809a93bb024c06149db8a3a238a4ecc2a9055a39f24ebc6c30a392756098818f00aa00924e0c8e30d8646aa4dbc9a7223a26324c0c6130c36136a42dc0b90162216a05ec0bd130113662d084d89357092426d49919472291417c8a56930b00b49104909a4b624224c0cd91122d25e613c898092e709e451a494f80ae216a49cc03720bd2436098884492133c3c76382211bf124067008ecd04423c5a476cf0b1bea088476241ef94a22464515898300d607ba174c30511c61b0c4b9831505d123662b686828a2f4b4c28b48d5803e0f42469c3a501ae4422463d08f1c923c4245fc37109b5145e81a83471476145c16442718b56036413848bba27e136a45cc4eb217522c67268d9b044a38c2457c1d3126d227e283855a8237046c17648798e5e0a8a1cfc43f073d02ce24280b3082d21de17882ff15f521ce18089fe90e30504583486995ee0bd459d484d95ea0bd459b484b85ea291241bc4c303010eae1d58b7113c10eae17e83aa9047208c72a818b1c51208e0c681871d111ff634c86930c4919b6092866c8ff716dc7a247c98b6e39e23e3c5b71e391e86365894e8e97131c86c473d9ce60ab479f4739930a0a0413989908e5f045c50d472b8d9e1b04332466d8cda288a36cc5251e291b567eb85f10d7f046c08b8aaf053d149629289d914a6149c52a46b399121a7c689466d850219b22b3c56711a90a6614c82ca8bdf4a9c2f746ab887e11c2299c533006600c471246799a26416a2cdcb330b3519b61398a68877b2b2c49e83bd159118ee261858c8c4f1ba43524625860e24222f7c7c701d1135e26b8281138112c612284b08bc3133c26485488b371fec5834597948e0a0458441b3836606622b4c43f074914ce71b802f1cdd14965238b0b0a522c2226cd1a51089135e4e0827313ad12c610784da888718c442d441d89aa29ba1f6c6db0d650f3615b831505350e2e377838a87970d7c31d4387808e22ba1abc2a90ff903b61d780ec8607074c1814045805e0112170c4c910d1093637282e080ef00ec03b40d181a2093211cc1f304710cce01687a08607164c5a242eb803e3eaa170c52b24750b1e112873c85871074528429b8b0e215c41b851c84bf33446ad40db81b6030a0f7c3b904bd02f613f86be815717c42f7408d938a0bf451c401f803e4a3400f83cd011a35ec2ed825921ad013e0278aba811b007c218801f079a267400f91d7079a472c055808d230a2132055c01f03c20f3407e80cb239619b4875850b0da60e1c379883b011a022c44b859705361612046c01f2396142c8af404f961a0c0c4ff401f81561bbc00f8589011a18b4183826f03de48342ec859d1539007e0278259003e013c2c380bd20ca226a00fc01f1992013c2df825505cd013e0f7808d0156007c37780bd241a43542ec804f02930524106c1451076357a027c62d0596377c00c804f237a0834129824b85d216fa106c56919920baa0f7c0ab011a18b400f81ef016a02bc33181da83df357c055808d003e19e20edc82f058d02ae00f80bd011a0b64463401f841a007c16180ab0dde0234183862d016e03cc05780b5105e03d4061811b107607bc2ec859b0a4a12c439c82b703b507be37785cd0d5603a200fc08d01560b0c12580bd0dde17642cd90d5041a1494258801f052e0a5414681ef09f621dc15b82e11a0a096a170c84313f600940edc459085a0d1a00fc25b04a2004c00f81da8497083404680ab0c5a1bbc05e83070b9a0e2c4d5905e841b0b0c05e85db2242417a03bc0771799076e47681f0815702ac05e8bd3011a0b0c6bf83cb0daa092c0ed8e23215e094c1ab80aa83b7143c164903502920d32055c0ab017a023419982c307da2c6c4d181da815702341f680af016a20bc19982c3239e0b2418385db1216046c41d820d25a6483405b80bd05c241fc0f884cb09f60a8c859925d1b02121405542e182360b844db809487db02f404683ed134622ea1f6c333058602348e78d5f05924b4c664920d017a276c2198f8722e221e491690ed07f624346c089e3113e212a1f5c6ef0b922792161c25905860d5e1e580f88587023426c83570b020b0c2c3863113ba17c4377883707fe162405e844307f2101c2998cc908aa27c46c043578b0e160431883070b92173c2e8831522de215c28882c8858713642c3808d0b0218c42c480bd060e208c29982c30ba6172c18a80e91abe0b2496983eb05c64974242907f1b0202ae4f184d7113e02ac4bc86270c0a0fb2161c0bd0b0e02342c0863109b245bc16485330b1218941ab90ed05850d5e96983568a6703e42c3808d0b0218c42c480bd060e174c2e583150caa41946484357a2e20d5c59885e089b3161c04685810c620c1c19984d910b217e40da44d9811a0ccc37782b70b0e160431880bd060e435c18a88570a3a07c4008842d06910fb650e82fd15c10fae8ef82a2866702f416c424b856e0ae44ab40bd817a092c1998259046635fa199c08d017a0b341f6833304621b62199c08d017a0b341f6824b07d602d4057882f239e0b2c10392d3066620ea1f6c0bd0466023405e82cd0866092c05a80b700960aec7e783eb015e20bc18385db241a03d4079890b10f648449508ac51682105c54a817982f2)) (q (ReplayFast.packedGroup 6 0x2b7a486c1331219092e12c824a92f300d491c804b02220b9a4b7d2391296043c088890a8833106413d896f05e22b9c863899e92df26648638aac883344cc3e5872d08320bc453b91f3131110664c390c714bd092e1258cc90832013c1258cc9083203e41e790af12dd25ce44789ea92df0ea485088a1162227aa4b5d0af019a0baa06dc053057a036a4add0af25a6207492f8268907300ec9038838928b08b482e489f9e3a3cec6f1889f1d65247e840884c8b6718c4480424b8b6613dc2c68ad50ac2246c30a88cd0dea0b4c07482bb0495246e8d585848b67162c2c185b30c261a7c3498699081e26040d08239103a24564ac883f81f627fa2d9c58b122a16cc41f88bb8906068241fc9551236428489e81b9107e09a445d822d059d246e28184a713d524562c5803b240e20e42d9c9590b6524265d38be6920349cc846810f059523ce68989c305a506660dc81b1033123be16c82d303d608b414cd099053120e6135881d04d21b2c362875b022620e2476c09324a90a6640e8269037e0a643ad48d9a4ba42041bf48cb85fe2cf22e0c5270b8233b4321488581a6221232bc65702660682464c4c30b5a03a221fc43f0c65230e4678fc5161122f67db8f9f06c2387245dc297217916ce5848fc513d10c3e35e830e842706847ea8fd10266471410985b291430afc2814633867e18ca2c8c5930b2228b244ec42f05b10c5e18883171f31225e4ff82f315e122562c588310d4922068c88fdb10f717e48d548238b16208a172c0c305ca21e2426c82f0595208e35286c511391e2e6ca882306c23a7c0c38e5e8f13006c91f46cfa506473235fc5930b85199e3c585088c071b0c36586cf11c117362b187888aef1afc150456b8ad641422acc9e30aed0d6e7078f7b1f2a0d6c7d3445b8782116a1e8c6eb0c060f42266c0e51e110b5616a89ab0921128e41886a289230b5445d40ed8226124205dc3470692133c8fc406580ca03b400f8589046a02ec41e8fb114ae097c81d80bd8482212a032c0ed00ca1bcc05e842f01762a440ae83c71d02176205dc0ed017502f6076823500ca02f437990d5003e097c7d840bd81da08d403286f321aa007c26683a9078e02f42e6415d82ba128c2ac45cd92aa4b1c5858667160113362ed80ed81da17242e8801f112a096446389428743231c4aa40ed81da10c4032414580d60562076c0ed028a01941e384cd074207ac2e6847f0856077c1b986579faa46547e889b88b9b01942668145078e0e8432b83aa89ab27fc17e8aba8743007c48c8a551306291c525842b21362932076c09d028a173403283c7099a135429f853904a6195c04e86f3003e0eac23f842b13820dcc2c28943074225ac34889b3165603b459046578de611f446244fd92aa09e453e44d5803e24644c18a47149610ac0768a4c828b13340a284d500ca1bcc2ee9005206e022c2158e811e223c2c6ed8f17118e264c4c744d580ca1bcc2d788970bba401481b84d50116414445e44cd80ca16bc10f92d1099a0f1c476890120be004c013837d1211133610f814580ca2a1c3798ad10bb901960a280650b1208d44fc44a186c2232a032c14500ca1bbc224c01f05c747ac2ec42c38e8a0e7c06b834c83df3e147c4868f1f05058e17188d8828b01940f783072216058c316814508920b0c2e685c90cad0b0e03281ef060e442c3168163028a11242e685c90cb21bbc2a182c288931bbc1c5849083df01942a1801f03de0c242248659190633dc6a382a923c232d20f7c065099a128427e81ef04aa40ea0f7c543003e07bc05e44fd84aa40ec27e44a18b92174429e8537094219340e2838b0b09133603285430dde007c32684cd0cae17341c580e9119224e482f8a1704b5195e2a1801f12de097a266c5430c9a196429e85370dde007c78b8ddb1e321a3416185cd0716071426685851dfa0aa44798a4085873c5c78c868d1bb6007c2508f1123ce40144da895b058515be0a58656814f007c12f4065803e019411a883d0ade3ec4548836307a210cc8c49035014e228442680e5157921360328235107a20b600f8918814f007c04e80a7122a247c4778a1b123515be03280bb846a20f4523406580ca007c2e880bb118e16244a144fd803e3342250cf0b143a376a05dc25900cb007c0328235107a176c1d480bb07a2462412f42e984ba0b1a05dcfb11491029e4bc89731532362a032c01f014e096c27880bb075217542e68433206a0f448c480650ade494c90b84fd0659019600f85af117a097c250867f128634d41748a231c8a01944fe43f185fe25a2174cd3501ca288a05dc0a70a3e007c8f388c710f610cc81a896311ea259c4aa8969128a230c3488a66814f007c42685d50b9a10cc81a80a716b614e40f584a104a60f4405d82e9086640d42d78a19099a16fc058888107e2195e06b902887e3009443281310cad02ee00f83d10866023c1c9838f017620b481489c1004a219409883f1053e195a053c84d003e16bc05383d12312097c4b6838f117b3c2c6ed8f171cb23c3a053c433206a147c053484da3ce094c43d8a35118622f42ab801f0b5e0eac8d5884d130a2a1251cc2f5129928d62c291ab009d26161dc8f63130a37ea053c01f014d288e6fa8d9b18ce37e250cc10d19e228645b64a1d86be3c4250dcf9d122528660168eed244127f6727925b1c8d) (ReplayFast.packedGroup 6 0x246128809501222b02395c8a712c51bd609881c689a709fc6a34273922609cc49143ef890a0fbc269436f86de34022b4c0930ad1109e14a84268d5b088435641f7805a07da11ec22304791b9e37689948da317c4368408981ea0222006c30500191ab62dc89268d071cac53641f78a0e07da337c08f110d186618986188cd31ba454e43c5878a176a250c02d094119860c6818b1c4d1736432819e843704cc098802482370a8408d829e829f086c0a7875c88e71bb42398668843717344ee875c838f07cc10a81c680a7014c10d4657972a1de232acacf05ea2ac2301c6bb0c050dbe018836e8ca32394176463b9e320aa477e463595960a1449e46339e320ab47364303932e29941818aca8c571d9484945c189ea16ce01e88ba8b5b25a41428b3a897f0894731445ba42201820bad13f1fc606b40dc81750576016456244279f960092211c9211a42297220fc4bf15651066101884487af1034030435b802a48dc268923e85ab12b437a424b910a0e920b9c17308b5026e213843280c327f412c824b01362a6c551806105aa0f240f0891119920c5e02a842b06910b5612c82d500c20bae5b083aa85ab0184664809b04962a8c1d483cf019e315c12a90a111410b0e3768fc28137018404d899c852325e42df409b8136198c4fc809a84af27ac179827b14e90136026834906961344341842108a9026e12c825709ee018404d89110ca2198431d4257813610c4030825512d61d3412580610136244412a896b09ee160c42f83cf019e315c66490a10dd20ea42b9822d059a197414888e706b6208c4f584090c6a061c156825685230f3c42f86e9075215cc2d688c9038a125c33a863313d6223c4f5850304ae4a5c3c581230831095e4e5830312f507562b784328273055c620409b84b20b640308cc9013604e4045825509ee075425684af095234ec0cf82d50b7d075627b86f5199234ec1e78491019e315c2df413984b201841588cc9027216fa0adc25502ad04e68878241226d026e16c809b00c204e4045825505a609642c1858b0c62357c66490a1045a056c16586ed129104e62c5898881370b6412c8583013616b416983070b1618c424b87fd00c209546af8cc92142108c11685b3123d026e2c58061019a256c12b88ef05d6462480d898680c3018466b823300c3092c030813901362a8c40981d5052210bc27b8d3b083a27cc56a82c3068d0a46409832f126610ac4968621062d0756030843102720184125809b154624cc18d808b220a1bb42c1858b10260cbc16986250cee27ac29386dd08560a4204dc0610cd6092c030813903aa026c50b84a900c2077c12c822d0cad07560308431065e026c125806102720ea42b984af095212b40ea825909ee427c0cf841d15aa10ac32a861f062e21a42e088cb15990c5e552893311ee24b409e841f0f761ed439988072336209c7c9897483ab0eac04dc0610136075411686ed0b06162c42f84a90cba208a0eac24b00c204e404d8a9b0dda08b404582d302b7160c2c583070c621ff448d409b87a60e3c1cb81390b0616b403081eb04aa09642c5898f045a1bb41838631013618941658671095e0b920abd0af143104e603081390496204c06a842f09ee262209cd19f00c204e40ab815b0b7e095c23a83d323121acc44e90fe82b709048cf40d5a4d2035406c834882af0c242c5858307a646242d582d90ed2083c167413980c2055c09c8309083a0f4c85791890b56036412b82410402210423a90750ebe0b4c378862a82af018409c83d3215e09042df41398612162c2c186ed07a646242d580d9040a210441887670d4a2384239875e80c3092c1ec8aa300c219741eb831b125e2a9416688f7124a233c09d81d5117a0ab4154866f02ae1ab4554406184b20f641eb824b09ee01845518aa51266233c2c68d13117a18142d1406184960f6437383d71546095448381e71026233c6d0807f12661b84497817d11ee10cc45d842102460c5c8e4815b0cde01848308139244d0f5e125825507ad1b9e125825507ae0f64551891504960f64551825507ae233c510831b04962a8c32e88bd059a23dc4978aa5124a0ab409d86e70cdd288612583d9154609541eb831b049609541eb83d91546022c2c1858b102608b41698433060e18c43fe89010842125c20b4a1d9e3e3d0a50dce1f04423b521ebd0af07ae204c50cc95b25a6131c8094a17922a2a6a148c8f712660a4449649fd8cc627e6119854c93c7189416949d58326275248fca81082d0a5e14b891e93831a4c34c8486937306e41d3475b8eb609a24d5ceb31e7608946f1499f8446089c6e5499392b6388a48dc4971045168e2d18968849713dc12582550b1a158448d8992933345d41b249938496013a48aca21154923be0f090cc8bef08b416c424b8bee19ac125483fa312317c1e946b3a15e494c7d245f784b2092c37685830b1623bc11685f70cba1acc34982d30c4a022c41f80f9220a103c48a483f8b06162c31883070dda1a4c25788c90cae103c41f45f7849617dc88284d48bef08b412586ed0b06162c25484af112a1a9418786c90cee19d44c7842b0bee105c07682130b6517de268926d0bed263e21882d291df092c2c58255086223ba4c4c25511dd261e121825701f2244416c858b079e46242d588cd0cea1a1c3ae8fa4849709541254985850a))) (q (q (ReplayFast.packedGroup 6 0xc2442084971fa106ee0dd8259068624b423b44ef9e3a3cf47398f310066319223bc1bb0abe02dc1a1854f08ee0c6c27888ad04d511de0dd86a9032e411c05b84ef0686008c34285e107b2230c82584768a9f094c0ddd067117506ce0dd81b289df439c27785b289034a642e043438b121bac1a1848311890d0e1a1893911751056825825a8687120420a8342890316244da886320cd0d0e83382e5846616f20b4c1b902d221f2105c8612419008e240820b00461aa2109c06b1231008e109820b00461bb424081a10d4e483446284ed10d1084e011848103424414109820b004612bc376848104e2413453f80b9033a1a9c33781b910ca19cc1d38343130109c610584810d51084e88283d3004612046d8421185a60c2c16c420b8902008c12c81a0833f3e9413885ab102243fa0b5d0cb0655008e011825909021d9a011c4810ece441424084af0f121bb40118893081e2254008819f02d205ac7e88fd510fa08d49314023826644142068589090212bc0cf816902d606ec7e88fd50a9e1e2409186ed0b9a24bc215840f0dce225433882e5106a084c108820b0e9a22844cb8acb15d6008a450c2f102ba2bc2449c03b0b991e26240840d0a661d9e20786a8815b02b47ea4385870a41022e4c4cb098e1e2491b457f8dd613b4349857f0b921d9c45f48238b6e0d742ac4815878e40123fdc28507761bea3d0c66321750f3e46a83ce8ec30a1446488148e130a04186470783a61d8237dc1d100d61b8495990fa8dc7065c4b7423f8aae08fa351c01f224d171e2758769257d16f611780648b771d2c95f457d8d2215ea2bbc4a911aa49421dacb0912aa0ed458045338b120182281cc23232e424a27ac9d104f22412269c8d913720b9a090c1b902410f5e016889285d7349448f40c99e4a37b41b08f4a807f00fc064801f07ad0326175803f016e33246af80c885d700fc20482ea8767078456c40c9876646f4064821a894b115c16984918f420b2a23bcf1d1e623cfc7398f3d0aaa241a01fc233007d11360f080cf079203f220fca0f076e28321d8cac9076e2b2a1c3c5bd0ff50c5e27a8060856f09ec5494089856e15da01fc03f04b202220fcc5bd13150226044803f006e08b405b81ed04a607e47f6916b0b7e497493882e705da1b0c35c86c509221c2428e8387090a078418b4387882e10842e34257803e4ae20fcc6a9080a02dc354847d04a645ac85081f91546225a0fcc6a904a645ac850855f0d0a08b466e80af016e477410f801f12b61bec4f58e191d32095c067874517e620cc35182d30d760abc165902f03f216f42dd83871dad07e62698095008e3edc7da8bc51f6607e43838c3284af27ac1d884d3012a3edc77d87271f69022601f80b7075600fc0f686a908fa120c11683a9006e095c45080af0abe317c0444257807e094c354847d045a428433b8171106620ec0eac01f03a90226354847d0906240c22e855f0752007c281808913d61b8c25282d30f961ba421687b710460cbc4b9841f222609ec52f41d583aa0f3a044c6a9090611dc07a80f3105e022400d80c5158900fe12b844d007e4b32226c257003e0182213c68f0d223d3218ccf450d1a3d1a12bd21104ad058e18a816301d10c0e48d8e6e85d71aa41d5425784ae1aa4175425784ae096c07c84a908ba037418c857d0606494a18cc53314e6239c438826711ee245212bc25b01f212a45b0801f079e095c2428179060712a42228391184a2344466831884af08b407c84a9003e087c0f681eb079e462412d83f516c20ea46af80dd08ee494c95c8427059a20cc3388677053e27ac18185b904ad0c0e00f80dd0606235c4894427803e4ae406e843305a615bc61a8975084e27ac57c852704af113412b89e092f7141c0fe49758d46128c33986710cee3b2c8e245359a9a14d22afc6bd0d8a1a8a1a6c55f06990ec64b983b092b7007c68889ea84d308b4129826888a30e442284949874e114604b84511051228e33b8832897f39dc25f8da88e4f155c483444d91461c9c2264935941e09ec4e84933803e1532497c05700490df604b837c925b19642a6445188a20dfa313c8310c4d249e3018428818b1aec36180c522a9248e71082231b91202e4058dea92430d5c6f7491f9e9238841108ed691af235c1538df11eb62734760491b9cee0d846d4491591ae0ab47a6491391ae0ab47d4490789ca15ec80c901091f71aec361915508261a8a32bc65706c91c0627487008e4f1c9c5ef80310f061c649258003030e3a52393ce8b1f421c9c7d348f797be1e0c38c924b0006061c73848e795ca39ba451cea1055a3eea226ce2b055a398208ec11d089903de00f80f701f1113604b844d1145232e535827b15c52326293891c81ef4a9407b446f831211ba45ec6c51269229e41d80f6913b3c9476e8eff06ae3c8a090c1bf02422212447ceab1d763af41ab8ea6910f3d1c7a28f0306ae3b8a269ced119f23aca076c8e301d909ce269827287e7020c86483f281b720bc06d82ca90d300dc0f84845844a3d2a0a0c14112c5208e35189d70945202e6e68ded06ae3762403ca1b044e088c6e247fd840246223ddd0d311f609aa3dacd99044a38ba3afc75f24091e6e3cd89628f173ee449e475f850a2a0a3aec489091a123c59f47338b12116a128c6f5129507de7878edb13ce202a04ac4e303ed) (ReplayFast.packedGroup 6 0x44c0e380350886464415185bf01621cda221c1c703da094c01a9273031e02c444086f5227e110a128c25304a243d44bc425184b2094c128863b094216fc0cb8887084e2b3a250d20f1295108e0c98197006a1bd486f875a84a3014c081894b006a094c37a81310eb5071e874805304a6096443484cb038e3f6c4a581970ce21aa416781ef084618ec4f38ab8838f09440e343d7805a12820e3c1c7055e21a426e907f20ce014c12983d70d9609ac0818ddb1e2a3ab47d88f0b17ce00b43a1878106510f5e42d8900838f094416c862d0c7241fc833805304a600d448081970326437c335875b02060f6446189ab113d03b67828f491dca0d5c7a5405380a6016627885b310d1014e4a580b10326063c076805904b203bc01a91cf03b6071c83f886900ca131c02941c781da252c37a823481db096409591cf0bb6016401a894b01621bd442682d3059e01de218912723b5016612c807702564834089825301de00d48468197016222044ea91ab154e136402c840d1536161203bc113081a42340e3806480b3044c129825901de00d409585db241a473c84680b11102071c10d89d5235620bc02c82a300ee221426884cb059a0f3c04584ad01d9040e0818113154a0964207908d241e0bfc2d14271a11a0b4c08784908207102418d825901de00d44a58193016210341388103004a103c90789d50b4607bc11982110862236c4ac4271881a094c058818f063607b412c803504e208b411983d7026206fc1fd88851a7212921ebc0ef006a2754409895884e309640ce85a3081e07ba077c4090d82103c36486a50c2a1c54077840f04e2065c04e840d04a62d342b6870d07ae1a3c5b18b690f122d72386c253042a32bc17d8c7904ba0b7405b870c8adb02742068b4d0e2a103c1848c9f0e9e201455243d787ae1c54077840f04e202742068253169a0c24347856d18fe02dc2d1456d8d1e0434274802d0552179c2b688010f020ca43f08c83046628f21ebc1970e2a103c04e840d169a043412c8309016e0c6c6578c7f16c6327c65482a907ad03be204809d081a2d3438a840f0d921b0418482530d4a1e5407785a305fe2a92402cd7d0552330a077c6c10d921a941828309195e31fc64f8c530d1e0b741ab8afd12a62bfc0778a7a8f2b094c04e840d169a1c5420780dd0e9e1e5436086c90d4a0c144028caf18fe314c154868f23f920160868215100a331c62c8ec916d1201636486c10d4a1f84347869119ee01846c747e186121e2463c82a911951e2610a830506121e223cac74f04a602742068b4d081e085436483050d820c2409586a5190633dc62e8cb50d1e1e2612e82dd14f51d3e206810d0e9e04ac674476785ba29823a7c215193e094c636825d01ba35cc6568b8a8e2b1b4c36082d704b2176216bc5b3042a07cc183840d05ae0192145c21506122a94145825d18e6316463885b904f22542145c3070612249410a870d05162da46658cc709be16e4163470d860a0c247e48a788dcf08947fa8be6871300c41c446df80662eaa2bfc4f30afe270234fc6f321c91a5e4528a508ce72c3417f8aba8ce305b444082e68caf03548d3460b807e0b622b6c4e90c15071634b90a082c715b47f081c50782058c4ef4645a0fe13c42d54627a2c620122f0c6e104fe38122e0c2f313ea0bc44f042f385e60bf455845b3a4220b920dac5cf09d606d41b8886d0a9508be11788ac8b57153485d80648b17198c85f454fa1fe405c09c42fb85f63d42266d21100c90bee90884cd1e1237cc2a78f5d044e0964721802901ca3d4c1b084e30b1608b476182fb0dbd162e030801f122d153e26682591c8637cc78480e5046641fc7a98061003e17447ab835f12a913366f984cd0a9e3d74119907f1ea60d542c5454f899a37cc1b0854e899b37cc7af84cd02563d7426f85ab1ea641fc51b821f1e123b0c2dc8507008e0b1c613825d0fc23ba438682531722390a2d5cf5f099a04ac7ae8df3005a16aa266cdf31ebe133401b85bd1eba137c2d98f53146e3c2476182530b720ba477445bd8466417a2d9cf5f1be639fc01585ab89423c22266ce7f1be63d7c72181870b563d4c27387f70f061c6426645ab9cfe390c0c38f5f080a3d640d086a90d22284a266c4cd0005162e7aa855f89e208cc855454fa4223d4a2a0c4e706be1562250c3610b72137c25084b90ab10bee2d78060815301fc3a787150fce47ec05482fb179d0d36470834c894f267c67f43d19e9237ac32b8f2e833b06741e880b708ee05a40118b0712aa129c5558b0887a302dc23b81bb02d2008c54883d107b106760ce849286bb139c1ae85b719d5125e0408c0522a64502249c477241d121e4ec901d1d09120605b80f888ef0964011858906860f640dd816904aa455c2c480611522231c322893a8687008c23b41bb8902102c90741698376483c32c8169033b120c50241698906008c1a180b1017213b42a28487081e40540b4819c890f06c4546429f9bf63d8c2498f6e837706ec1a180230b16160c14f869f0d321a4c7de83d911861204299849719c2121a24bc60f0a810a7e011829f08ef077405b80f6853f06ec0f5858b03760a7c29d84830c4d0a7e12c87950a66008c1a188c307b2160c2c581bb257e287c5dc850d0a22143c23b825522ae125c7a782a3022e0a4c14f4497954a25fc55d44778b16)) (q (ReplayFast.packedGroup 6 0x2d3412c85d903862a94145836116d20a9c5a841c3846e1b4c36081b30a3e070c12c85d9042a088c0868305060e037405b82d30c7214d41a78b96838708dc04e80ef169a094c0e1423785ae0c1c1698309060a08dc90b81b3042a088c283810d09c618e412a855b172e2df42dc852f224a14c211bc23705af06cc28f821503e60c2411a806512220c6a11bc30504b614cc0cb41c38cc231720d9c10d036618ec0e18c7104a62f2c1848305242e352412a8d83046e1a141798496846f0c140cb41c38c9e094c4888309042a07cc0e185690b661d7a0d9c2d7046e0c1416e81b31b050b763148cf1060a06ce12c81b285af085431d825d1a620c1418482d7198e0b7453a42d781de0c2448882d70ebd18ee31d8ca4846f08dc2b9865501de096a32ac573046e085418283090cce18a46528c0b04ba096c04e8b4d0caa331a333c573046e320c12d809d169a198610a825d060a0c245f78cb50cab0a9c3b3464f8c52317231dcc830c5308cc90f461589c645ca29ac047005a138c28383610a6906ce0d985c0839f1b940e7406d843e01b2308d07f0a6517ee71f80e71e79178e15685e28bdf071c05b92728bc71a3c4f6427391360664684900304e503ae07280eb1cb910de119843680db4b1c036806f11e9177e2748ce48bab013c45185c08b6b089431445a39a221f1a04fc361044a32e2007c09f00b6003a2c5c68d09ca22622bec4e9020e179c64c456d84fe25322b4c25f200609f22acc701003901c607380290e1e1c6403880072059130e119915e894b136c41884c30d4d06d633a81b50949152607786e28a5f139c811450983a61c22252c6ed09491406379881481a7034c51943178b0e0c5a026c05500990f3605188f285770aec1e644fd89da1b4226ec0ef12dd136644a86a8898b199c3ce44a58cea298a12bc25709f909962a1858904ca197469744918b121242250c5b30bbd12460b486eb08910a3690686eb0d42184c146445f879e176a22bc01f077d0de61bf856906f1110e215926c884f198472581871d05063e301818e8847213416944138b12104c030819d09a9104e0dd84d487af2c3422f8b048633033442041059bd2039c79d4045820a2e7402243138dca1b6c59d4269805e0ca43c1872904d20dba151c02f05a2061c134c00b024d08ee1c78576845f0c6475292111d1e09a46db823b045e399a11dcdb7054608ec1108e7a8547484474783191d4a36dc1998ea306263a1211dd2111d1e0c647528db7008e0a8c273823b1cf603941298e2c8667011c01684e706ca0d8411285070ef232e411d81610ab63fbc2da81d122522f9a151c33324223a3c6db83191d4a39ec1eb8ea305460c647528db724223a3c73d83d71d4608cc74242a389e2399c7348e7b04ba08849088e8f04d2413c2a4826b0a1e0a8c51443339b6e0c6475292111d1e09a4117ce7b07ae3a8c278822e863309a490880611d090a661b084e306310a5e003823a84d316bc6db82971d4a39ec1348e2d0052039414c8ea30bb6137c60b8e9307ae3a3c5cf8a031d2d0a6614b8ea51cf609a47168db701ca484474784e705323a1418983198476001c199431386aa157c7494299a4220b942788e7b1b6e088473387a11d09085e273821684d32a7c14b8ea504d23a5c2aa8e7b1b6e16bc747802d09ce408c12987e30ab239a47f9878506aa3bd4749878d07064b4c7334269953e0a5c75282691d4636dc73d83d71d1d09a604782971d4a36dc2d78c1509e2439c74782e504a609a474e85d50532143c1c789930a9617bc32780648533439c14b8ea51d1e36dc2d782531cd2155c273802d1d260d542ac42979cf60a5c10f8db70442089c7338ea31d0a14442c54297852e096471642979b6e16bc73d80e5052e399c02382990b663a8c12a85070a5e39a2151c3551d250a5e14b82999b6e39ec072882c852f08b4742427182f625a2134c4e704d200b42ac855704a639a2134c35f1b6d0946379850083fb16cc0f3c82b0b1209541d591ab032f21dc32a419381ce385a0c7c85f086505ee13c8a928207405c429903480a7109c18c4041838e094411681ed00a6094c12c80350082040c13490af10720a6440e826b1b0e108c0dc84131fb218448248a0104e101060e38251045a04ac0f6821f04b201046f58f491d7605ec7fd856482f710342838a0b1e460d940bac77911161dea020c1c704a208b4095821f04a609640778035008237a475c8175055e063c05889d51e5a14243a18781081a3c8401687fe82eb09440958253038e07b412c81748083071c128812b03da094c12c804102eb0b4c4a580ef006a02c44ea8671245e079c2c2404189be08b409581ed043e094c12c80ef006a0abc166818f032e064c05890df043627541858885008205d428381e703fa05ec3a08dcd1bce1f9c148c5570af9079e7fd8a9a82eb20bc26f8ea71d623adc0f3855706261414348829102ea213444788fb11e50a462f1902682f703bc12c8253031e02c401a89d5055e137c09581e50a0e2f9c3a1873f0f020d940bd81750bc617ec3638297098a155c76f418f920223ec148417b84a609640778035032e063c058882f109a124435d86cb11f6115c0bd840111390a5e1978253006a04ac12c82bb24e605d42f88297241e16120bac2b905762f340ba88bd23550946207825104b20a8c90792728547) (ReplayFast.packedGroup 6 0x295c13e85a1025e04b41e780bd215d04b6094827d0116168409783a912324a7452580c103ae291c2178983028a2932094c27f1285044e08981290dd616242ec4129822609f404580cd227a46f42e04113811616840898b3905022952089c08b0b4a16a446e8733011616a42d286c50cd103b62158a4c811703b4045875f014e0bf41a1893481db03b40458101856e2cea076c08b05fe029e95a8aca80430744010408b803e044c3c5801f01161624094408b803e029c076808b239e0404094c2ff04e1044e2d980a6820303bc2c486eb163a1762076c101003e1e2c07682fd09e903b6080801f0f1603b413c81130862258a089c4990922007c1f841018ebe04041a180ed04f62b2c17e8a0e820303b413d8acb05fe2cea076ca65014e03b43af82ff05fa2a4c1a189d0814f029c3a640ed84ae03b400f892b07520ebc8da859f151103b600f892b03ae150c076879b253a2634544806b018205642178a8a81db007c24c80ed02f6162495581b30ea103b6076827921c103b600f825f0b66126400f80ed12d2162437582e281db007c47840e581de0dc411c823481331a1434c869b081e36a42058deb1bce37740c5902500660cac3bf87c108da10d43be87e71ffe2f3c2bd8de11b9a154404c837e817703bc63b838f013a0f3c2b5873b084a12b4414409d871e02ea013c27f12a9005601380150446040427180e501da00c410f809d05d616e45ef89f124b61de43bf877d13ca13046e087ab0fde1f9c6dc81290af2129c34890e9100e369c1fe8dc3175221fa04ec027002a088c08084e301ca03b404e821f24c60954858834f1b71005607280ed02020c84013821f107a0054491806104aa40ec19080a700c100566e38031013a087c5ef87790f063fbc39487190226129c87491e31b66368c00a82d10006001c0058275050604b44f882a7097237bc0ff82af1fad044e5ef877d0fce1dfc3f787830e321de47f78031043e162c182901f20da0aa46d9828304ee12e46f79065014a132c0038fdb055e07fa072c027107a0394253821f20f5039601382270442040407680e5107a044c732809d0642087c0c382ad060a3b5c0308273003e23f2089c21f0076498c8748ed7094e2f7c3c1877f0efa1c643f787e7000605f42c582a900963afa076c0ed0203009c10f8101044e088483f8ece8203009c10f8101044641fc6df4101843e41fc70540ed804e087c0768101022636946d9825921d20bac25382530bde24846eb4113804e087c1118d971b4e09640e3825305d6007c05b85b912f227aa080c0ed004e087c0808da504b200dc17591e3094e094c34687271bad0406076802709c6088c4018d970efa09643f3825305d60f546dc40ed804e087c71982270442096401b8ed723c6094c2538ea90d1a0d5c2ab8ebf0bde241c7324027843e009c83f90870202044c71e825904a600dc7a48ee523c6155c12380ed0d1a17bc48384be82270404013821f107a41fc84381131e92498c3088255097e3b940c3807f005a30f41c48711096a3fcc84a82db032d044e01381011d72011c10f907f210e00b42738bdf0ef21e0c3bf877d1fde1ca438c87ef0fce02a413484bf0076419487484cb048e1a342c5906d0af20aa425c84c10aa63c143038fdb02261b7415781ff0546039c3f842a38e321ea400142698546061c4594101804e087c83f9087044a138c1b2877f0efa1fbc3f38101097e498c8748ebb048e04a6346906d0af2130429486068203009c10f907f210e0d943be87e706c208940808247025238bc12c82531d763a9c34682ad0aae18342948734825304041238027043e41fc84383650f061c641b084e3005a0ab40c383250252002c3814101804e087c83f908706ca1e0c38c836109c6089427d88690f6a0fe475a8109030e22cc24f40f1831209a2013cde9043e0bcc6f691e3006e1ed487484bf20fe37742718027092e37aa013cde9043e36ec41e82f31bda478c01b87b521d212fc10f907f1bba2f7c3c187190e521de47f7877d23c6009c00a84e30a0e061c05482a305a2000c0e88007001601ec36f82a71bb217c47eb82af03fe04042a982610eb21c7c078835d0cba1a1483e410189c627c4411912302010bce17983071bd50bce6f485ff05e612fc18480370f6a087c83f8ddd09c6125e12a8dcd030e0d3e03f8388860f37a42ff82f3097e0c2401b87b5043e0c1a184c21f20fe37740f884f71bd60c246cc82531b9a1a343934309843e07c427b8deb060f41fc6ee830597be1dfc3be87ef0fce0ab42c542f3843e37a483f8ddd048e498c6f583050f6a2f7c3bf877d0fde1f9c1798de909c2179434686070a5215e2182d26304a617bc40542f387f63792123cded108a3af2012c24700490b9e11685c903e10b762cf91a711a508f67f98fef04790b5e12a90ae85170744935919a842b090417381b90c4d05c628386e681a3090406882ed02e207ac01280ab84061d6a028c051006e085442181bf037202ac05b82530cba41f485085c080a303bc01b85bd01e600fc0f8907f016e131c02842378d7622aa028c0ef019e014440985d50c15085612980371086044c0dc82e7016e17020e1cf3b0a0a3c9a0d9c6a307b104363f6868881df48440778c8301de08540d98507021a0c1c5b1822523e2156a077c1b30a3e043436986c1061208dc04e80ef04a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2eec2048ba3023a01845e8803305020fd41ac8bc285770dac3c787fe823b047414080610f4e0b843d282f90f9a1a2c15d87d7060a10040394305855a1a2c244846f0f821fa43e188011032130440b42f9823a0a0403087a705c20fd43d242e185c21f5c29084050f990b860188358823b0a0408e82f300620d641788281023a0bcc01884e506561dfc3e084ab0ef21be417c805505c234b41418b8c85f300c4272832b0efe1f0425582b707ea3512179d21105b50bc60068c9a85df123c2468d8c85d70204247848b05d50476030811d2422346a175d2e305ad047614084e900c20bac69b82ef1ad6015415b8d4e80ab10841c783490eba0474257805485df0a043d187b10efe207a175c0610502207c3bc86f905062e62170c48b091211042548b2c85b7003464542d78916122497342d1801a2eba160c00d17d10aee245848908ce207a15bc36d0f1e3022030c00d00c10856210809c80c30964140806104aa2ebc62a9211191600c4274807f0fb6085464989f7194212a411d83d9191e17446538353003a0ac68158334842b0c8c6044061803e48440308c84812f00343ed40939d360e3c0498097042a0f3a151c031064d0a0e247848d00920d5419b4281801a32c20b6c27d068e06140b6907684ff1bcc2ec427d80aa0d2213cc88321f509de65184a084eb015485342738a3e00520a3c147107509c600f803f0a990856257821481df03bc252426f81de15fa135c0ef0699067e077819e815b03bc056403f81de00fa134c0ef0b8d097e07783f281b703bc06d414f81de053a048c0ef01210646077819084a303bc41b40b381de02ca123c0ef10f10916077872e846f03bc2b3422381de0faa110c0ef05750856077873a841f03bc46f420581de24c2101c0ef121507fe077834a838f03bc325408381de020a02ac0ef00a906f60778518836b03bc21e418581de10420bdc0ef06e10466077811882cf03bc137416381de06f20afc0ef02bd03a607780e8818703bc061414581de1bac33a837081a306fc54b40cd83a244aa05ec2a7055208ba045c0ef0929013636181848043115c2cd400d811602f4026800d00420344100903b0ffa095406640d181de022c05e800d0042080441081bf05c216848d287fd009a14e429f89c309b60c5437983e480430344010804d05a502f604580d1056202f2026c0d101160ac402680bd81a2022c31a82ff0b5a415c17880bd050a25320a1c97d05fa265a089c5c1011616840068241221a40ec0dc820502261b5a096c5b30bb5044e006808b048242bc1e786f3022604a62d990d4822716042c385a10482443481d81b9040a136c47185f505dd0136077808b001a04a432385810b0e4ab422585430dde168408986650876215c4208407040a14740dc81b101b223b4026412981de191c2c3844b0b421bbc074824111ca081481d411381160034089822d2075044e045800d04aa191a076c0ef11990346006808b0756170433b80d08043022c15880210c6a067417f85ac8043003404585a10042219c486820320050086006808b0042191c96a843105ae0f3a010c08b0b42003407681df08fe044c8c981eb0041044e04580ed08fe077c2d0800d0172437c01040ed8116168400680ed0172008412990af21a6055c1e781bf046e1282076c08b01da066486940ed811606741208196819b094422f40bd85fa0bc4507905715ed009e1dd83ad12b9008620c886e801b008400680bd0c72022c13e80cd237a15342cb85c10482055c908815c801b022c05e8639001a009c0769189215e268c12a90d481db16841e790e5206e3f7c85d8350804f009c00f86eb0d72022c13f89690602241447f82f50ad9009e04586eb14ae1ae46c088ff1095003605e86390116003494e918911721402006d211003e003401380bd0c7203b400a92d30cd60572076c2d90c8900863ef80bc801b007c04580bd1232291c0108a45001a290c10a82890a06260a006c08b0b4244340df81b10372090413586f3041e0034361867b11c6215c454400d841e19f4160800c8043292c523808b0b4202f431c8021149e03b409492d1022603bc37981b50cea13b4312412981161bcc86a858902270bd452b40ed803e24641d780c10116075c43586f3017a290c08990d50b12295c17c814301d9044e16d82f50b8205a452b4021803e246452580c1091e291c0b38113148600844c1411381161bcc08990d50b1225c2089c08b086a292c05e86392596291c00f8919075e03040eb898300d60564526922d0886289a05ec1130252051413e8163011602f42d0862d0716291417a812c817b04b40b18145022604a413e85370116168405e87ba82c704b40898129028a09f429b808b0b4209fc0b187bb048228e20b1c14504fe09f40948113011616848d28163214e25744aa842d12be0cc4218806d077e0f3c708416381de14f429b86ef0b420ffc1e0862d215e1acc3318162825b0514096896904fe295a0a2c12d003e05ec04580cd237a0c040a289c482f72cec1408a56825b044c096801f209e03bc09681130252022c87c8c5f048a14442788768825b04a4089808b04fa168429e853710c223a447582450f7504a652a8113126604b2089c11314aa04a4096c27f12cd04a60898a55003e0a0459c4113822604a409683aa828b0a04507412d8562022a094c08b0252) (ReplayFast.packedGroup 6 0x13a000c001000a0074004c4ed0a1e19642a285b30ab9001600e8001000a01543b190e719fa024c69b803517f201cc2038d2c80030004004811d19a5002600e840700021ee4000800519b20154004825302ad0026004803906c2000400e84fb00aa025411a8868812b007427d8055006e122c24486410a3643fc02b8bd7043a05cc2129017162617c4256842f01de1872039c69102d500265c98055000a00245bc87d316b200d45eb82f916fe0aec12c8b988013015412c805516ca094c5af8b9909c608f42dc89ba8003007402a80370bfe1ad40d281a90d62478c09f821f04a609640008b9316ca02ec5ac8b5f17320fe4207811d0a0e1c8c3ee87e309be155c2dc8b8716a62dcc2988575021200cc8228301024d0006000807300aa096400e8037027e0fe404a8c43001230e204ac02b012a36146b392e50f621dfc3ff40958012025464d400987860d92000c00100aa096400e8253006e04fc27d8009013a04746458c611a3616e412e86ad09be01ac163409d80aa3fec617407380aa096400e8253006e04fc0398035013a30345ee8be917c6304427183610b720ba2000c055006e007409f800100e600d404e8c0d17ba02545f44073803a103c039409d803a13ec02a80351ff62fd2000c01d09f6015401b825904a6478c09f80010012047402a801d04a600dc09f8c2f191631841fc8b191a161d0c3d992e4801301547fd8d14800300ac10f800500020d8469987cf1b0a0aec6a5838f013a10ac1e74001805600043c183650652139c6c2400180561ca43a9870f00ea001c00480470002049c60e8c4905ee08fa05dc055003a00dc09f825304b22d645b28b5f047a2e6201ac055006a010407a80f3016e057a047c08f109202ea047cd3b011d02ee137869302c5023e42484ed257e023c26d4039801a329a002c00505e20fe400e400580aa001401c84f900390016002801d0176103c5fa40bb800a4b943d6878705de30bc05d801d09da19648a640bb891e34549208b72812f1574276865900c316cc2a24005800a1de437c87ab25ca0182002c48b091a025c97283e107be001425b832906a609c40398c0d01261ffc60840978f5a1e1c04b806185de0a0c5ac8b5301762e4c1a980608177452c00e40978f5a1e1c17782830642007405d8b9316b213b432c851121760b942a24093856e007202ac097050e12a410a809705a20bcc00e848b09120ac41138281031211a43de87c10f561dfc9728bdf100601540498d330cb205f202ac215012e34dc02a8d6a85030a1c04b821504e20bcc00e85ff17f20e3c5eb809317ba30445a98333181a10ac1b9422785a20bcc10a8271012e007411382b5181a19640be8c1117be0a043bc42b585a20bcc247848b091a12240c484690f7a1f143e086f90e321dfc60484b3067a001c8a042b184e2301c10a809705e60b4400e8b8d07f2358c97287ad0f621e1c3bf828317be34b40498d7885031be41418b52844f0bcc27182d100620d4c1588328842b0a0413882d1003a08541fc8226842b0a04138809705a20bcc018801d06da1e4c3e082bb042a0ad415bc6590ba209bc2dd42b585e60b4415b84e304e235d416b8c0c850f12242468b25085a122459a800d003a17fc35a81a517690a06203801c84e3103c00e4215842a3042113c48b091235145fe92e91a8108566bc82eb1a9d018619a8061172505f62b1826f164505ae24584890066139c87e411d8816007205dc35305620ad2047c56102c50076908801c80c3123c24692d8803b02ec00e8287011e00b416d8041050e023c05d802d0502047411383070f5605f43d18061050208540b5800d1955085604b80611af2358c15d82151a89089e04780bb005a0a042748779065505f603082811a5a05ac69b411d80c20a04603816b1821023e00e8287023a0184140848b09122eec68d8d0f0d160f9c681808f044e1ef40be4227823a2eec14080611a360a1c68783e71a06023c345801d09161224113817d88d605f453842278f86200414087ab0f46342c37c809700c2346c1438d0f07ce340c05d8227042a33f2113c48f091a0124920833d1a2a13fc25d841b0c72130c66940bb96e60a1c5c68061050202ec019816b173102ee00e80bb00820b0205dc281050e04740308bd1178e148416d803318f500761708227050e0474030801d1776346c6878bf501760fec68540bb85021a2c04b848b09121e8c3d787bf08d605f426e401d84e200b404b828105b60aec07a80f302d6351405d8d2d06aa0a0c815801c82d713a40b5427180c23044030827107f635aa138c281005a13a46c487a2844f0b8400f828700c20c1468d8cd3007e322c1138d150cc609c2113c48d091216e41138a5b08562962183c355050640ac2f9430580560a04274806109160cac3bc86f90f560a0c2f683051a6e35ac6798cab0842190401f8c490d9a02546c24305850213a4195877f0f82025c15d84ab1ac6351402a8d2c85c300345b242db850213a408e806117a22f1c0b5c16b09550a1e16d82e1012e1524183828705f2018414083f5060a0d545cc8359170d0c1604b823b00c20a0469b835906090a1e17082f905020a1c18483f506b23502184c2f905750a1e0308281091630446a783f51ad617b43d78791050e094c63a4307812e12a42448b06860b0fd469442f9805a00cc5a942e1823a)) (q (ReplayFast.packedGroup 6 0x3fe120801f047e0edc07f8b2e848308fc1dc80ff12c108fe58280ff88c203fa11cc49907ae0edc84541a7877601ac8ae81a70515050e0a189b305fe265a115c3bb0ec1050e1158023028508ae0eb89af135a08ac1db89a0845705a44d641d782b626b400f88f5001a0acc4d0415b8456056c94e89a682b748444d0822b02b60cbc0b9415b803e23d41d78383047226c4379822b003e23d40eb800d15362eb43b9876b136e056c86a4239803e08e41e389a70752090447a80c1134200344c18203104a43ec38d86af0f2e0e34198823e8483265c13282ff136508fe21789a8847308ac90882388457007c4d088f5001a08ac15989ac845710c42d9801f11ea075c00689b1175a1dbc3a489830a3e080c11581f30b66484411ec2d900c908e64d0800d154506a61d4802108e2230a07dc00d01f606a2119c00d079e08c60108034844f0f6401a41f99252442a0e8cf171bb63c2c7878555063d070e37888748197032c21941c18b3e271a0ddc231007e196c03082d30e9600948e2418b83f206ea0b2c00d1bb5009e1da8027163e0ebc4b2412b8752230c7d183be823f16842cf90c881ff00740b140bb880a068203cc00d006901862768060806b3c4403c82331e7602ec01a409da4222a8a03cc09d1ce60fec03c409d9e2203fc091807907ea027207fcf3b20fe00d204ec939013902ee1fb80799e2202ec79f840b006a3cec1198078817717fc90880351e76089c05d8e72813b3ce4739809d047d02ee0958f1080f3103c73984fb10d208e411e40359bc601e473980bb1e023c4401d8f1d06ca0d84271851f05ce3acc00a8034817701e47398f1d1bc603fc15480ba81ff0d84016840f1e7e179c2ac868f08123ce203cc12301fe378c7888f1d06ca1df43f384e30316048c1b287790f561be41b0851f005a3cfc0b28f27038601248f687d1023e3cdc2f685e500f21cf4448407982120e0c3d583dd0c3201e41b383811e61047e28f81a3023e0abc7598015038103fe7398f1d1bc60d943be87e7048a39cc7808f1d1bc60d943bf87ef0f061ca43bc80ff055615f20b2c3650f061c3c3bc87ab1fde00b428f8311051225141238eb3002a3cdc0f28241008e0ce408485ed07c6272437b8075017e07440b24247834625141578be71d65091678e84e31e7e062e2038f39031608f412c82531e7a0a44770424192120d9211fc23d1e7e38e401781231e721cf40d0868f0bc61aa4308821f046608b46f18f3b1d66138437f8f3707ee3c745518035103d08f62038123035108e6091809d080e3ce2113cf371e7e3c4478e84f10466157c434897f1c7217cc3c18729181d0876278850f00c108662758060842b1acc12b4213801a3ec2047c08f1772183c20e41cf93422c245858b03039e04f431087070ede17fc3db83db082d027604e8e3884074b1c03682131305075626784c900c105ee00e8ae28117022c0bd8060838f198c2d982d883770e1c7a141b9853a21ec15041ad92be2c0c1dc8b2480c301842a541ab8a2e0c2a0d4c1a102c506960068e6c831306e44a4417d884e058a0bad0350412040a0b9c00d153505ae34a869b01d1058e4be816302d62824006890f13fd05ae0b189ff02d6283400692090566107c00f890482d7058c370816b13de18dc0a689ff0c7200344be81d3061a1dbc3a48175003e2414035817d138a14b40b9822a82fb05d4379801f120a27fc0b1897d001a1bec1d78a070b3e0ea42504175801a058c4be86e103a60c344ff8a0f0a4e1fec48e8905089a251a0b9c1f312ad05ae4be89ff02c605ac507800d0c46149c321880f0eea22ba0b5c1630dc2007c482800d255d058e0b1800d057e05ac0b18499083e27fa0b5c01f120a058c00682b313fd05a600682be82c728442188a0c8297007c0b1814b079e0e54331921102960ea4006896d13d1052e00f843102c5051e6af814b028d058e27884bc803300644a7407784b2058c00f807682c7096449c811d8dde007c21882e281fb1bbc00f842f05c503d61168e2281df11e41ce839b03c6111c06140eb81d617ea068c3b907ad032e214839701a102ee2078f3e817300344b640958de61282028c2411549009627d80250cee02ea012c051035a007401280f904a60bb42e04025811202e405d8a150be21ba47e782d3052a0b6435e86bb00a207840d882330196009404a8249068a136a065c6e903d60b6205cc051035a06bc101808904b501460288089803e116a028c5f100a21b54122824701120ae433b80c3199203f4434883b059a02e40ea405180a2032c12d80bb0cba0b4c16c81eb109d02ee00e85c081731bb44e740b1895e078a04ec1891ce5026611c8218812b084428e824f09b5024e1ca8346800300045a54073800206aa02ac0010e0900e600086b6803b003400e819d08ee05a40dd84930686008c01c88bb017202c4129813f22ae120c701915500aa19d476c81c708450156701894109f621a410f868520960dec337855107061ba404c82d3055e01541c78aa300e60c7c78e8f210b46347c1de40739e9239e47918ebb141600d440140559536015418f83d080ab3abc2628f1a8073124c00e847706860104201825b08f6494a00ec493081e11dc0b481bb09260d0c011868509f6120c1468e031036007200bc4f7002d00d62838174803b0f643a28aa31f8213ba002c58521ea) (ReplayFast.packedGroup 6 0x142c0ea84070072007c3a5803d07f2103c27691650866249c0db80ad2002412c0be403d803e102c16181a9086617a414f4039881e00f404b850b080e00240258049009a00e437980130bb9013628580fb006e489412581ae8093012c04b850b0cb20754288850d001212b42578049107e0f4c0c4804d0cb2023c2a680970a16075420385110a1a00240f5874b07f210ac0bb915109fa0b140908091082a0e9a026c659009227e2025c04b00920f62025c049118601e2024c1c7007100f604b8659003a1d2a01cc0970a22102c032401b830a441c02486db23de4734383862109c20a3c28286010fba1bf437c87d501c21f442ca8038802700f4009804b079e077c2bb804d047e00ec00d85cc809b096401e8013009615dc0d04013801a116c02583a9002616cc94e813304b200f4026840d0175013622d804b0ba6167c00d83170b02004c2d98a9b04d60e5c1c7803d253a00740cb804d13f60cfc10d82a503420c0c8fa845d01920ab4098404b802607f422d401b807a012c12a801b037243d400e81968097116c01e8013059a081c02580890ade10ac1e7807d001a08c2044c01d0b660a94379929d03be11d40b6404b84223f442048198807b004c116808908b6007c01d803d03c6057c0258135023e114c1e783970026112c37783170b66276c2e0404b807a022401d845b003e160418b80130b66078c025862f026a0b4c0af810f022a18c4426820910ae032c415840f0bf901f61e7802104ee00d201ec45b002616cc0448317007a162403e80950b3a2304215888d009d01f6009845b062e1604044803b0b664a7400f8431095e012c317813505a6044431880f500f9022622d8581062e004c2d9812f0ba6172c0448431085603bc06a82d3044203d2044c12f075204cc22d812f079e172c2e98589062e007c00985b30112112c216865d01da078c90880db028a1a04059848508c60e5c0898854828b116c2c485be81130224097c45b0226116c90880130b662a8c26a40f58c6208044e940ef88b6172c2e98581062e278c04484af085612a422d80130b664a742e985890b96081400f86c301de484413e8417089e05ba077c6c3011212a422d85cb0ba6004c2d99211045a083c14d4089a422116c1e785d30b12172c1028581062e004c2d9818f0866036c42b808905a5036e07485f901b6083a06bc35f0325028e28386148113134410480d6802719ac009808907b2028c03c4013862e022409781f100260f3c12a90af20ca06cc16780ef01ea09040cd814c81df07042c480ef0146005434b8144838304bc2e98317011216040d982cf0c6207c400990650b1203bc196814d002a26420a6c5d3062e16040d986250c620f3c12a90af04b203d415e8189029a0e4c5f980c30342078a0a6c589074e06642df412f802203be0e3845a8147022446181c70042022446183a90b3e03ba04cc52b1111004604c80110bb6007c908825910260e8204cd2110145004600885db0b0e162407785a10132091a008c5db0b0e028c7f68011038203be09782d88147176c2c385810b1220ac00f81ff1c463f744c992d30a2a43fc02b83a30d3e23a412184b1144e05345df82d901461c7401d80ee83ff176c2c3882b047a1bbc18e81ff002207c2123c5db0b0e1604415921100ca091c47482d8848f019412392111026291a123c5db0b0e162400a809985b2388c41586ef013200447f688130ce508c6379823084732ee4122839e80eb0d8403a422589f621a203ac22500e906be00683d3047106160e986cf1759055e6ea8de881df19040778416822f007c39c866d09ad006600f8a530ae609540ab8247065e09540ab814303a60ea4711801f04f6061428b9035019e0f245178aa1027a420c30f82c900320b140d78117114d061613d832f04aa055c00f8a25030a2a8416f87cb0f6e20248898731145e10b452a41858752007c31e8573079216446778a55085e1bc41a38683030a1a4c69d42478286074c1d48247079216442e142478752050c15f81d30d7e28c2122c50f0431073e006801f039e058a120c2e700220d6a0b3c1670cee0da42ce8668837f0bfc0df423f816e010211cc0270069085e1568e6a83b70c6c01a41bf85ea2ada0dac5b305b9013635c804c81570044055409f805a027a0d8c031042d02b60d780ac8127144c0494019802200620d6c6e50a11047e00f811e81b713441f7407d81b6076a022c07d0089066e7f184d282df06d412f4145801a40f2099c00d13d104c60068a72825700b42a040ad837e02b207fc23708a1035e263843e81a709b400a40d181a2034c26a40d181a2034c0b1801f09320bf41d840d381a2126401080cf07524272068c0d10932008422e83a91186034c33a859f2306035c1ba8613130205141e240d78dd6162435040d38932008446180d10936127422e83a912860ee4586846502c603fc0d6813101a60cbc006830d0ede1cb43db911315d200340a18385220e2c2c166820281a70ea401088c301fe06b40b7859f074a04ac06981b101ae086c0cd825906ea41242ed851f0b6621645238b0b0c421782098c3a90042230c07f92110262167c099881b074904ce07f9211047104c62cf81310266092c11cd0ff00c903fe0b7859f06820fa45a184550d861ae41bb839904360cfc1e085d724221112068c49901fe08e4068801f0e55))) (q (q (ReplayFast.packedGroup 6 0x4403c80bb0952096493180fa800b021c378804b0022004c908841d01a206540e1825502360012025c011009501e604384310ce6004469d92110752004c10c8a90804f01e40088026800b004c109800481a30044326825080f301e40088020819f004c11a80cf1881021e0088086819f004c11a817521fd031674c80c51ced032e0df817b13d503163e48034810f003400cc019010d01be00c806e817700640ed405180320142058c0190161009e00c802680db006403640b780320502020c019008102d600c83bc8167006410140af803230a2056c019119d02ae00c893e811300644954065803223e2027c01912b9010e00c8962807b00644af4039803224f2012c01912ed008600c83d2803f25a400cc00d003e009400c809c803f008400f803d19ad009601280190902013a012c01907660222010c039015602bc9088363004a008405680190cbe002427880430a76267425183aa8087007c0218c6900c902be012803901560084067801f003248441b1854d03da1e7a056c0190e2502ae01280898072003458380d110e1009690884310032009410e80f900720d8c05b84d4804b003400c802504b202dc129897f10e6022204cc01104fd025e01981270ca61dfc40187ff1e91025600d8b0880b3016455a409180221122047c169160e006c03c83c70122025404b808f0c5a00440b38896811f006c16c808e812f05a404b8abf003a0bfc58a4097803601e41e3802301220256006803904062c041f68b0c812300e44aa408f8072255400d81d7148e0034868401b812a024404785af003e00340ad8b0d161622dc45a8955003610ac5814095812200442d9885104fd02462d98057075204ca047c5b300220472043c8c3044d01a600c83d88037074c5d6876f10121edc3968775220e01a400d406f802215cc53e831316121d544aa406580321aaa030c22d0481015e00885da809b04b4008c04d0752004400985872422015c2d980650b5606d4218802080af01341d481e6809b484412c82550b1201e400980110ba205740068f0b1e2a3b6c71a84e300fe2c34180836e8023004c00892d30999004600980110b6608d4008851b1fc2015c2d9859f0b12004c12a8857242204e48bc854f009a3f342e98a910b0900462cf8011002613ac2e7808b048a158411181f91fba1332008c0130022388c26640118b3e004c06a9189067e3f7400885d309ee040a026c0130b02161c4ef8183052500e600c8078804b03e400cc02500de0062012c0b700330eac00c806105b20b4c01c80250c6e0a92012c01900c20b64116801900c20b4c043802502920b2a00cc087003e0064030808f0c3601342868546809b018401c8433011e007c02680870c36180c3659211007210941e7815d22ca0dd410a408f810e023c048884702d5024600c80870c3621a487480fa811f00640ce8087009a045c047404d810e0134047c40f034901360ce803907520afc02640618c2e021a00cc0870c2e021c0048061010e006401c823509f610cc0478bd725a60e5419f868701d21a6c20780fb1302094c2b8408f828e46e2030c087011e1aec36180e50bd6484401c83a900c210cc11a863709f60c64620815d0cfd023e3248087810e00641d486a908ba003421c4089801a3c2c6ed8f1706763b6a043c039003a1e62026c143009a2b22041c0ff06f900fe15385de807b002401f40198032052c0099211003e00f42c182690a1e01f605c8412807b006400f803d099e060201ec01909d609640378cc904aa01f200cc25900de020c00c8cc904aa00f4027401984aa004c908815d01a60062041ccc904aa004c908823500de25ac043815d01063102043c25512d6004c10f921101ba095c6ed8f0b1e2a0a6471a4083802613dc11a820900fb19442e040198026484400c815c80df077401c80f680072664001404d824a058a01cc039199207841e4804d04ea484403e8083017101361e4804d010601f411a921125a605ca026c07d010601341e483a9003e050c00681d3010e294c5478b1f00de031c0ac8b27011241543b68bad085e2ce2044c00d04c607d40f9903515dd021e0e9800d115e1dcc3b8876b0fea021c5258a2b22b21714526842f0a49021e0068099049a2a2203ec083009a00e41e483a9003e095c0a18a7d16022c2406381d30112291c03e81ad0a52147c29185250ede1dcc3b6842f24221cb43b590551606440c131914303ea04f40f98171010e479456988b102aa05fc1b74089875200e4041804d04ae29f41e48b010b32050c0e9801f1612037410f921103b23c2c71a82991bb5020e335803f081e12a401c80fa80fb095c00f814314fa2c242c9869c809b23bc01cc0390cd610c400f80390a9a003436c4039815e02d401c803f009a07b432e801305a620bc1e680c5004a2132026c0b5007204fc01f4039809a12b425480f303c210ac1fc8039061e11cc0414039809a0fe421583c901e6078408c883b0356068c21880b7007212a42438acd003e094c12c80ab03de2b0c4cd88cb121e2b6a026d211095202dc07981e1007210c420b8009085608d487f815d039d012e279858d15aa15840de4049880e03ea01ed0a1112d00e601d815e801300e401e8659003e153404b8511001247d40dd8459041900f601c801f011e196404b84070e9600f401191510b8100f632c8009012e) (ReplayFast.packedGroup 6 0x8e0228016803f006412d401d803a006423e840f01f5007623e801d0dda008c012801300420e0c05884310856007c014823504aa42bc23984d90d4a082433b814f244600340fb4029a4220914009807c804b11f4354401f80460b640b2806d01190076011816315b207240a184310856007c3b7801d165200cc58187fb0079007e0068bad126e00fa00ec13d0e5a20243448125006e015455d401b803a0034218802b003e009400d8b170dca01ac1dd81d3061a1dbc3968278803f007400f801d005200ac3fd8b0c80530074014402b803a00ac4d28065086208ac4df40158082004c000803500a200549088f20802b0054009800109ce00d40208019005e01341168031005a36ec6628d98805b00b409584b90e4900c66f48e3d01ae3ae2017c00109ce00d402085b702ae38f4082829707950056009800109ce0c440208035002a07cc0308031064e1e0c38c804f0b6e055c7e3822903d21d1c00c8e3d00e230c41e5805f039601ec01780c5031a10240c54031806200b400c8d98809f010402740518b6e013a020c09d00a20104218821c8083010401a4051a42225fa008c0110195013e0088b08809b0044529404b80220142023c0110625011600880828087004405a4041802202b2010c011004100fe0088b38806f0044565403380222c9a015c011137900a60088b3a803700445a4400b8052001c1568302800f484401480c9242200a401586330036004c03082891d7a00640008f4b045e3c94019850709c6390415181870e42028c3bc877d06de16c47f780a9000e002c03d885d12f609843ab862b012d00ae00d8029002a018478c4029886e18ca00cc019003a094c01b80af038a170200cc00d0031009e00880688033004402080190756065c23f81df230d006e05e821705f5005e008801880070034001800f043a1034004897f08121aa40298b0c801f0034008802a8007004427580870012009c002858300de11cc5dc824506f208e2000cdeb003618e40008f17081a17dc00180151d7600040208e3f1e92003c7918a0b002e385a00dcf1700363c8c00080411c7e00a401d80031e92003c01f8f4d21d204fc10f80a31d7500fe00d80031e923c8c1b2877b0dfa1dfc3f78a0b001e16d475d80611e0e179c1548608805710c400c400f801e3c8c00dc40d0001003e1b08f49000710dc78b40019e2e000421b8f488003000c9088a0b0aca147c79183111e2e39e46f5802b21ba1de47f7800f1e0e018475d801503ca011c0518be70672005c38582af017e38fc0a9804304a6000437b80851dcd003e90885651e4639e401f9211141615947918e7921ba1de437c800306223c5c6f5802b001e087c139805d044a018471f80eb1e0e07a408386f70fca02047738f35184a006a007c5ff2422282c2b28f231cf243743c1870f0ef23fbc00183111bd600ac0078ebb03ca011c051809f17ce0ce400b80750dba0abc31180bf1c7e05440a980430c7e094c37b880d1dce0214039400f9e2e484450585651e4639e486e80031bd601840e68f071c7e03ac0f48107001e03c42038f44801f1e0c38c87790df2000c9088f23062239e46f5802b00b6003c3f286f717363b9c79a8bd70035000e90885651e463c5c73c804500c208b478380031c7e089401fc03f1e99000e6f592111e4639e40c38002808b484450585650a3e3c8c6f58ebb002a385a021c109020e3c1c0d18f408037020479a87d91e5d005e28380df01c6039c014804703ca282c7918565062218543fb8cb902c21b743bc8fef17ce07ec09d91990fe61fe43b280732126042c92440118036004416c82cf00860114377800d0036198c00b80630b3e015c1d4808f068e2a6a021c01120fd006e00880b302c90046908804300b201342d9800d0022006c54d823b095205e4026804300ee16cc00d823315360e5c04d81908023003402683a900ce16cc008804b253a006c2b28a1d02861a4415f8094809701342d9801b04662a6c04c842b0125010e0069211008616cc025801b046646241168fb080870034027804d075216cc00d80910dde0afc0218b350df6050a027d211001a16cc00d80990b1e013494e83a9009e028403f8089151203040a180cd0e361e5c055838c811302fc13087590e3e1dda03fc011003616cc13380671416169c2d790210fd61e046048ddc809f004402685b3253a006c13380671416169c1d485af0112013c05381b100fe40843f587171bba00a405240a7818e029c055c32f15350286050801a814f166488e91bf04c102560218b3700de1bec59a4067a42216cc05385af012a00340a18de915363c8403580670156287405d80b704cd02ee02c8691003d02de27380570b5e06c47728c2514063cca055c00d00ae117425480b6814f16cc008800d1e9101564138acc80971bcc025402f82a204940178054814301ac0a1406f8862003430b8087106601bc00c4083930a02aa03cc237010500fe019803e80df0044105406380221762025c011025101160088af2801f018c007402f805e011200bc01101f9001604380050022009c0258d3b0432484416a801700f213dc8e889f30b1a15840cf801115aa004c11a80cf03e600347f8806e809700140088679000a01e400880131efe012c01a80a702021814050404b804e10ac32b40178022107469d80270096036400b404b810e)) (q (ReplayFast.packedGroup 3 0x640244003800610dc002800d0029001600692110022002c003800f004e007451f4003802200343194001801a005c002840f0812000400e8b0d0026014a000c003000a005425780130002103c206803b08122a6c50e80c90d16006c460815f08560e5c1a44005881a000c7d88017003a2c342078409000a3132001c4090006021c00e80048007005c21b8009081a007c0018431043a313405c81d0800700740018047028612b425784f102460e441c9808b0d8601e406181370219007e01080028023007c008801d159d007e55d8039006e0a140d38142802300e40088285002d00460218023010e0afc008804b003d) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28264 : (runProg 6 (evenMask 217) (s28264,get4 s28264 0) p28264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h30 h32 h38 h68 h76 h82 h86 h88 h90 h96 h100 h102 h106 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z948,(R Z5152 u100 100),Z948,Z948⟩,⟨(R u106 Z2171 106),Z6143,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2966,(R (R Z6827 u28 28) u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z201 1),Z4340,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1200 32),(R Z5469 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2390,(R Z6352 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3166 127),(R Z7111 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,Z4756,Z406,Z406⟩,⟨(R u32 (R u30 Z1516 30) 32),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u49 Z2595 49),Z6538,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z7494 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u30 Z677 30),(R Z4922 u76 76),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1923,(R Z6000 u68 68),Z1923,Z1923⟩,⟨(R u86 Z2783 86),Z6700,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3639,(R Z7682 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3976 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,Z5191,Z976,Z976⟩,⟨(R u108 Z2217 108),(R Z6238 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3024 63),(R Z6881 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4420 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5503,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2476 u44 44),(R Z6387 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3224,Z7170,Z3224,Z3224⟩⟩,⟨⟨Z455,Z4783,Z455,Z455⟩,⟨Z1712,(R (R Z5795 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2656,Z6567,Z2656,Z2656⟩,⟨Z3399,(R Z7528 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2025,(R Z6028 u68 68),Z2025,Z2025⟩,⟨(R u127 Z2841 127),(R Z6724 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3690,Z7756,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4068 u76 76) u90 90),Z88,Z88⟩,⟨(R u86 Z1051 86),(R Z5234 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2326,Z6282,Z2326,Z2326⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6958 u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4576 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R (R Z5548 u90 90) u100 100),Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z6428,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z7330,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4823 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1809,Z5828,Z1809,Z1809⟩,⟨Z2688,Z6607,Z2688,Z2688⟩,⟨Z3501,(R Z7555 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z753 79),Z5058,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2052 u38 38),Z6072,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2882,(R Z6771 u68 68),Z2882,Z2882⟩,Z3746⟩⟩,⟨⟨⟨Z150,Z4176,Z150,Z150⟩,⟨(R Z1153 u31 31),(R Z5419 u90 90),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2352,Z6311,Z2352,Z2352⟩,⟨(R u108 Z3116 108),Z7035,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z359,Z4712,Z359,Z359⟩,⟨Z1490,(R Z5583 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R Z6466 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7404 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4871 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1834,(R Z5972 u68 68),Z1834,Z1834⟩,⟨(R u113 Z2731 113),Z6647,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3561,(R Z7643 u28 28),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2105 u42 42),Z6110,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2911 u88 88),(R (R Z6798 u68 68) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,(R (R Z5159 u38 38) u102 102),Z952,Z952⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6156,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z2989 u42 42),(R Z6844 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z221 65),Z4364,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R (R Z5473 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3189,Z7133,Z3189,Z3189⟩⟩,⟨⟨(R u1 Z415 1),Z4764,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6546,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,(R Z7500 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z689,(R Z4954 u76 76),Z689,Z689⟩,⟨Z1990,(R Z6008 u68 68),Z1990,Z1990⟩,⟨(R u86 Z2794 86),Z6706,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3645,(R Z7687 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3996 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5212 u100 100),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z2241,(R Z6246 u28 28),Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z6891,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4460,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u30 Z1295 30),Z5508,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u108 Z2491 108),(R Z6394 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R Z3228 u94 94),Z7304,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4803 u100 100),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1736 u42 42),(R (R Z5805 u38 38) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,Z6579,Z2665,Z2665⟩,⟨Z3420,(R Z7533 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2030,Z6040,Z2030,Z2030⟩,⟨(R u127 Z2850 127),(R (R Z6734 u68 68) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3696,Z7768,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4092 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),(R Z5273 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2331,Z6287,Z2331,Z2331⟩,⟨(R u108 Z3100 108),(R Z6975 u28 28),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4608 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1392,Z1392⟩,⟨(R u113 Z2526 113),Z6440,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z7336 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4837,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1813 u100 100),Z5872,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2696 u100 100),Z6618,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3510,(R Z7564 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z758,Z5070,Z758,Z758⟩,⟨Z2065,Z6088,Z2065,Z2065⟩,⟨Z2886,(R Z6777 u68 68),Z2886,Z2886⟩,Z3758⟩⟩,⟨⟨⟨Z158,(R Z4216 u100 100),Z158,Z158⟩,⟨(R Z1176 u88 88),(R Z5428 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6326,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3125 63),Z7081,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z369,Z4728,Z369,Z369⟩,⟨(R Z1495 u94 94),(R (R (R Z5608 u38 38) u100 100) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6478 u28 28),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z7422,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4875 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1891,(R Z5978 u68 68),Z1891,Z1891⟩,⟨(R u113 Z2739 113),Z6664,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,(R Z7650 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2110 106),(R Z6115 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2932 49),(R (R Z6803 u68 68) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,(R (R Z5163 u38 38) u102 102),Z962,Z962⟩,⟨(R u106 Z2179 106),Z6163,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2994 106),(R Z6849 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4381 u90 90) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1259,(R (R Z5479 u38 38) u102 102),Z1259,Z1259⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6368 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u30 Z3197 30),Z7142,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u65 Z437 65),Z4769,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5776 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6556,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,(R (R Z7505 u28 28) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z706,(R Z4963 u76 76),Z706,Z706⟩,⟨Z2006,(R Z6018 u68 68),Z2006,Z2006⟩,⟨(R u63 Z2814 63),Z6711,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3665,Z7738,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4020,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,Z5218,Z1005,Z1005⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6256,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6920 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4504,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5523 u38 38) u90 90) u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2504,(R Z6399 u88 88),Z2504,Z2504⟩,⟨(R u63 Z3235 63),(R Z7311 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4810,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1770,(R (R Z5810 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2669,Z6590,Z2669,Z2669⟩,⟨Z3437,(R Z7539 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2038,(R Z6048 u88 88),Z2038,Z2038⟩,⟨Z2860,(R Z6744 u68 68),Z2860,Z2860⟩,⟨Z3703,Z7795,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1075 u81 81),(R (R Z5281 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2341,Z6292,Z2341,Z2341⟩,⟨(R u108 Z3107 108),Z6992,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4636,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5562 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R Z6454 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z7380,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z567,Z4846,Z567,Z567⟩,⟨Z1819,(R Z5958 u68 68),Z1819,Z1819⟩,⟨Z2700,Z6624,Z2700,Z2700⟩,⟨Z3524,(R Z7577 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5093 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6095,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2897,(R Z6783 u68 68),Z2897,Z2897⟩,Z3763⟩⟩,⟨⟨⟨Z163,Z4240,Z163,Z163⟩,⟨Z1181,Z5441,Z1181,Z1181⟩,⟨(R u106 Z2375 106),Z6338,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3151 127),(R Z7087 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z378,(R Z4736 u76 76),Z378,Z378⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6486 u28 28),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3296 127),(R Z7430 u28 28),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4898,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1896 u38 38),(R Z5990 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2750,Z6672,Z2750,Z2750⟩,⟨Z3617,(R Z7656 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5123,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2125,(R Z6124 u28 28),Z2125,Z2125⟩,⟨(R u113 Z2947 113),(R Z6816 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u81 81),Z5171,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,⟨(R u106 Z3005 106),(R Z6866 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4400 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,Z5496,Z1277,Z1277⟩,⟨Z2454,(R Z6378 u88 88),Z2454,Z2454⟩,⟨Z3214,Z7155,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4775 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5790 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6562,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,(R (R Z7511 u28 28) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4976 u76 76) u90 90),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2015,(R Z6023 u68 68),Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R (R Z6717 u68 68) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3683,Z7748,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5226 u38 38) u90 90) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2302,Z6271,Z2302,Z2302⟩,⟨Z3071,(R Z6952 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1370,(R Z5531 u90 90),Z1370,Z1370⟩,⟨(R u49 Z2514 49),Z6410,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),(R Z7317 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4814 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1788,(R (R Z5814 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2680,Z6596,Z2680,Z2680⟩,⟨Z3465,(R Z7548 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),(R Z5043 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2048,Z6062,Z2048,Z2048⟩,⟨Z2872,(R Z6764 u68 68),Z2872,Z2872⟩,⟨Z3722,Z7849,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4144,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5300,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2345,Z6298,Z2345,Z2345⟩,⟨(R u108 Z3111 108),Z7006,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z346 79),Z4684,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5574 u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6459 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),Z7396,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4865 u100 100),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1825,(R Z5967 u68 68),Z1825,Z1825⟩,⟨(R u49 Z2712 49),Z6639,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3542,Z7629,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z767 15),Z5100,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6100,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2907 u88 88),(R (R Z6793 u68 68) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3773⟩⟩,⟨⟨⟨Z194,Z4320,Z194,Z194⟩,⟨(R u32 Z1190 32),Z5451,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2381 106),Z6346,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3162 127),(R Z7093 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4750 u76 76),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u30 Z1507 30),(R (R Z5678 u38 38) u102 102),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2575 113),(R Z6491 u28 28),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z7458,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z4906 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1918 u102 102),(R Z5995 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6695,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3632,(R Z7660 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z938,Z5134,Z938,Z938⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6135,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2956 113),(R (R Z6821 u28 28) u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,(R Z5153 u100 100),Z949,Z949⟩,⟨(R u106 Z2172 106),Z6144,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2976,(R (R Z6828 u28 28) u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z206 1),Z4348,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1201,(R Z5470 u100 100),Z1201,Z1201⟩,⟨(R u106 Z2393 106),(R (R Z6354 u28 28) u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3175,(R Z7114 u28 28),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z408 1),(R Z4758 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1519 30),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2596 49),Z6539,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R Z7497 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z678,(R (R (R Z4928 u38 38) u76 76) u102 102),Z678,Z678⟩,⟨Z1977,(R Z6003 u68 68),Z1977,Z1977⟩,⟨(R u86 Z2788 86),Z6702,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3641,(R Z7683 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3980,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R Z5208 u90 90),Z977,Z977⟩,⟨(R u108 Z2218 108),(R Z6240 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3025 63),(R Z6882 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4432 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5505,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2477 u44 44),(R Z6388 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3225 u94 94),Z7171,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z459,(R Z4799 u90 90),Z459,Z459⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5802 u38 38) u102 102),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2660,Z6568,Z2660,Z2660⟩,⟨Z3412,(R Z7529 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5017 u76 76) u100 100),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2027,Z6031,Z2027,Z2027⟩,⟨(R u127 Z2846 127),(R Z6727 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3691,Z7763,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4072 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1052 86),(R (R Z5238 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2327,Z6283,Z2327,Z2327⟩,⟨(R (R Z3096 u28 28) u44 44),Z6970,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4580 u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1388,(R (R Z5550 u90 90) u100 100),Z1388,Z1388⟩,⟨(R u49 Z2520 49),Z6434,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3253 127),Z7331,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4825 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1810,Z5853,Z1810,Z1810⟩,⟨Z2691,Z6608,Z2691,Z2691⟩,⟨Z3505,(R Z7561 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z754 79),(R Z5063 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2054 u38 38),Z6079,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2883,(R Z6773 u68 68),Z2883,Z2883⟩,Z3747⟩⟩,⟨⟨⟨Z152,Z4180,Z152,Z152⟩,⟨(R Z1154 u31 31),(R (R Z5421 u90 90) u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2358,Z6312,Z2358,Z2358⟩,⟨(R u108 Z3117 108),(R Z7054 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z364,Z4716,Z364,Z364⟩,⟨Z1491,(R Z5585 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2544 49),(R Z6467 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R Z7407 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4872 u38 38) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1837,(R (R Z5974 u68 68) u88 88),Z1837,Z1837⟩,⟨(R u113 Z2732 113),Z6659,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,(R Z7645 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5107 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z2107 u42 42),Z6111,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2912,(R (R Z6799 u68 68) u88 88),Z2912,Z2912⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z953,(R (R Z5160 u38 38) u102 102),Z953,Z953⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6158,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z2990 u42 42),(R Z6845 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),Z4368,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R (R Z5475 u38 38) u102 102),Z1236,Z1236⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,Z7134,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z423 1),Z4765,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 (R u30 Z1621 30) 32),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u32 (R u30 Z1621 30) 32),(R u32 (R u30 Z1621 30) 32)⟩,⟨(R u113 Z2621 113),Z6547,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R (R Z7502 u28 28) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4956 u76 76) u100 100),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z2001,(R Z6014 u68 68),Z2001,Z2001⟩,⟨(R u86 Z2797 86),Z6707,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3649,Z7734,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z995 u28 28),(R (R Z5213 u38 38) u102 102),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6248 u28 28),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3050 127),Z6898,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4468,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1298,(R Z5517 u90 90),Z1298,Z1298⟩,⟨(R u108 Z2492 108),(R Z6395 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R Z3229 u94 94),(R Z7307 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4804 u38 38) u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5806 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2666,Z6580,Z2666,Z2666⟩,⟨Z3432,(R Z7535 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R Z5024 u38 38) u76 76) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2035,Z6042,Z2035,Z2035⟩,⟨(R u127 Z2852 127),(R (R Z6736 u28 28) u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3697,Z7779,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4100 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1059 86),(R (R Z5277 u38 38) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2338,Z6288,Z2338,Z2338⟩,⟨Z3101,(R Z6978 u28 28),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4612 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1393,Z1393⟩,⟨(R u113 Z2527 113),Z6442,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z7340 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4839 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1814 u100 100),Z5951,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2697 u100 100),Z6619,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3517,(R Z7565 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z759 15),(R Z5088 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2066,Z6090,Z2066,Z2066⟩,⟨Z2888,(R Z6778 u68 68),Z2888,Z2888⟩,Z3760⟩⟩,⟨⟨⟨Z159,(R (R Z4219 u38 38) u102 102),Z159,Z159⟩,⟨(R Z1177 u88 88),(R Z5430 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2371 u42 42),Z6328,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3126 63),(R Z7082 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z372,Z4732,Z372,Z372⟩,⟨(R Z1496 u94 94),(R (R Z5619 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2568 113),(R Z6480 u28 28),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),(R Z7424 u28 28),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4889,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1892 u38 38),(R Z5980 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),Z6667,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7651 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5112 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u106 Z2112 106),(R Z6116 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2940 113),(R (R Z6804 u68 68) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z963,(R (R Z5164 u38 38) u102 102),Z963,Z963⟩,⟨(R u106 Z2181 106),Z6164,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z2997 106),(R Z6853 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4384 u90 90) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1260,(R (R Z5480 u38 38) u102 102),Z1260,Z1260⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6371 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,Z7144,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z440 65),(R Z4770 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5779 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6558,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3373,(R (R Z7508 u28 28) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z708,(R Z4964 u76 76),Z708,Z708⟩,⟨Z2007,(R Z6019 u68 68),Z2007,Z2007⟩,⟨(R u63 Z2815 63),Z6712,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3666,Z7739,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1011 82),Z5219,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6260,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3061 127),Z6929,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z284,Z4512,Z284,Z284⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5526 u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u49 Z2509 49),(R Z6400 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R Z7313 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4811,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1783,(R (R Z5811 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2670,Z6591,Z2670,Z2670⟩,⟨Z3439,(R Z7543 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2039,Z6052,Z2039,Z2039⟩,⟨Z2866,(R Z6745 u68 68),Z2866,Z2866⟩,⟨Z3704,Z7820,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4121,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5282 u38 38) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2342,(R Z6294 u88 88),Z2342,Z2342⟩,⟨Z3108,Z6994,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z341 79),Z4640,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5563 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6455 u28 28),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z7381,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z576,Z4848,Z576,Z576⟩,⟨Z1821,(R Z5959 u68 68),Z1821,Z1821⟩,⟨(R u49 Z2701 49),Z6628,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3525,Z7596,Z3525,Z3525⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5096,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6096,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2899,(R Z6784 u68 68),Z2899,Z2899⟩,Z3764⟩⟩,⟨⟨⟨Z164,Z4244,Z164,Z164⟩,⟨(R u32 Z1187 32),Z5442,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2377,Z6342,Z2377,Z2377⟩,⟨(R u127 Z3152 127),(R Z7088 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z383,(R (R Z4737 u76 76) u90 90),Z383,Z383⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5671 u100 100),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u113 Z2572 113),(R Z6487 u28 28),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3298 127),Z7444,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4901,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1897,(R Z5991 u68 68),Z1897,Z1897⟩,⟨Z2753,Z6690,Z2753,Z2753⟩,⟨Z3618,(R Z7657 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z917,Z5126,Z917,Z917⟩,⟨Z2135,Z6130,Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6817 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u81 81),Z5179,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2210 u44 44),Z6234,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z3008 106),(R Z6867 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z244,(R Z4404 u90 90),Z244,Z244⟩,⟨Z1280,Z5497,Z1280,Z1280⟩,⟨Z2468,(R Z6379 u88 88),Z2468,Z2468⟩,⟨Z3215,Z7156,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z449 65),Z4780,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5791 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6563,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R Z7522 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z719,(R (R Z4978 u76 76) u90 90),Z719,Z719⟩,⟨Z2016,(R Z6024 u68 68),Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R (R Z6719 u28 28) u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3684,Z7751,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4048,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1045 u22 22),(R Z5230 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2303,Z6272,Z2303,Z2303⟩,⟨Z3073,(R Z6955 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R Z295 u102 102),(R Z4560 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1371,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z1371,Z1371⟩,⟨(R u49 Z2515 49),Z6412,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),(R Z7318 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4816 u90 90) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1789,(R (R Z5815 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2682,Z6599,Z2682,Z2682⟩,⟨Z3467,(R Z7549 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R Z5052 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2049,Z6063,Z2049,Z2049⟩,⟨Z2875,(R (R Z6765 u68 68) u88 88),Z2875,Z2875⟩,⟨Z3724,Z7852,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z146,(R Z4152 u100 100),Z146,Z146⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5307,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2347,Z6300,Z2347,Z2347⟩,⟨Z3112,Z7019,Z3112,Z3112⟩⟩,⟨⟨Z349,Z4692,Z349,Z349⟩,⟨Z1447,(R Z5576 u90 90),Z1447,Z1447⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6460 u28 28),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7399 u28 28) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4867 u100 100),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1828,(R Z5968 u68 68),Z1828,Z1828⟩,⟨(R u49 Z2717 49),Z6640,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3547,Z7630,Z3547,Z3547⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5101,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R Z2908 u88 88),(R (R (R Z6794 u28 28) u68 68) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4324,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1191 32),Z5453,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2384,Z6347,Z2384,Z2384⟩,⟨(R u127 Z3163 127),(R Z7094 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4753,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u30 Z1510 30),(R (R Z5679 u38 38) u102 102),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6492 u28 28),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3319,Z7471,Z3319,Z3319⟩⟩,⟨⟨Z669,(R (R Z4907 u76 76) u90 90),Z669,Z669⟩,⟨(R Z1919 u102 102),(R Z5996 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6696,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3633,(R Z7670 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z940,Z5135,Z940,Z940⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6136,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2958 113),(R (R Z6822 u28 28) u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,(R Z5154 u100 100),Z950,Z950⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6148,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2978,(R Z6839 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z211 1),Z4356,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 Z1202 32),(R Z5471 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2398 u102 102),(R (R Z6355 u28 28) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3177,(R Z7117 u28 28),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4759 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6540,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z7498 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z686,(R Z4934 u76 76),Z686,Z686⟩,⟨Z1978,(R Z6004 u68 68),Z1978,Z1978⟩,⟨Z2790,Z6703,Z2790,Z2790⟩,⟨Z3642,(R Z7684 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3984,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z980,Z5209,Z980,Z980⟩,⟨(R u108 Z2223 108),Z6242,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3037 63),(R Z6887 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4436 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1287 u81 81),Z5506,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2478,(R Z6390 u88 88),Z2478,Z2478⟩,⟨(R Z3226 u94 94),Z7172,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z471,Z4800,Z471,Z471⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5803 u38 38) u102 102),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2661,Z6572,Z2661,Z2661⟩,⟨Z3417,(R Z7530 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5020 u76 76) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2028,Z6032,Z2028,Z2028⟩,⟨(R u127 Z2847 127),(R Z6728 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3692,Z7766,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4084 u76 76) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1053 86),(R (R Z5249 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2329,Z6284,Z2329,Z2329⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6972 u28 28),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4592 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1389,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1389,Z1389⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z7333 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4829 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1811,Z5855,Z1811,Z1811⟩,⟨(R Z2694 u100 100),Z6615,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3506,(R Z7562 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5064 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2055,Z6080,Z2055,Z2055⟩,⟨Z2884,(R Z6775 u68 68),Z2884,Z2884⟩,Z3749⟩⟩,⟨⟨⟨Z154,Z4188,Z154,Z154⟩,⟨(R Z1155 u31 31),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2364,Z6316,Z2364,Z2364⟩,⟨Z3119,Z7065,Z3119,Z3119⟩⟩,⟨⟨Z365,Z4720,Z365,Z365⟩,⟨Z1492,(R (R Z5589 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z6470 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7408 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4873 u38 38) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1885,(R (R Z5975 u68 68) u88 88),Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z6660,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,(R Z7648 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5109 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2108 u42 42),Z6112,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2920 49),(R (R Z6800 u68 68) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z960,(R (R Z5161 u38 38) u102 102),Z960,Z960⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6159,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2991 u42 42),(R Z6846 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4372 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1251,(R (R Z5477 u38 38) u102 102),Z1251,Z1251⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6364 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u30 Z3195 30),Z7135,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u1 Z426 1),Z4766,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u113 Z2622 113),Z6548,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3357,(R (R Z7503 u28 28) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u30 Z691 30),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z2002,(R Z6015 u68 68),Z2002,Z2002⟩,⟨(R Z2800 u102 102),Z6708,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3651,Z7735,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z998 82),Z5214,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6254,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3051 127),Z6900,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z275,(R Z4476 u100 100),Z275,Z275⟩,⟨(R u30 Z1307 30),(R Z5518 u90 90),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u108 Z2497 108),(R Z6396 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3233 63),(R (R Z7308 u28 28) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4807,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5807 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2667,Z6587,Z2667,Z2667⟩,⟨Z3434,(R Z7536 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2036,(R Z6046 u88 88),Z2036,Z2036⟩,⟨Z2855,(R Z6738 u68 68),Z2855,Z2855⟩,⟨Z3699,Z7791,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4108 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R (R Z5279 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2339,Z6290,Z2339,Z2339⟩,⟨(R u108 Z3105 108),(R Z6979 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4616 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1429,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1429,Z1429⟩,⟨(R u113 Z2528 113),Z6444,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z7341 u28 28),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4840 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1815 u100 100),(R Z5954 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2698 u100 100),Z6620,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3519,(R Z7566 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z760 15),Z5090,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2076,Z6092,Z2076,Z2076⟩,⟨Z2891,(R (R Z6779 u68 68) u88 88),Z2891,Z2891⟩,Z3761⟩⟩,⟨⟨⟨Z160,Z4224,Z160,Z160⟩,⟨(R Z1179 u88 88),(R Z5433 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6334,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z7083 u28 28) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z375,(R Z4733 u76 76),Z375,Z375⟩,⟨(R Z1497 u94 94),(R (R Z5621 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2569 113),(R Z6482 u28 28),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),(R Z7426 u28 28),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4891,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1893 u38 38),(R (R Z5982 u28 28) u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6668,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z7652 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z5114 u90 90),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u106 Z2113 106),Z6120,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2943 113),(R (R Z6805 u68 68) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u81 81),Z5166,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u106 Z2182 106),Z6166,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3002,(R Z6854 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,Z5486,Z1273,Z1273⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,Z7149,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z441 65),Z4771,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5785 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6559,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R (R Z7509 u28 28) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z712,(R Z4965 u76 76),Z712,Z712⟩,⟨Z2009,(R Z6020 u68 68),Z2009,Z2009⟩,⟨(R u63 Z2820 63),(R Z6713 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3668,Z7740,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5220,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2295,Z6264,Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R (R Z6947 u28 28) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5528 u90 90),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2510 49),(R Z6402 u28 28),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),(R Z7314 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4812,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1786,(R (R Z5812 u38 38) u102 102),Z1786,Z1786⟩,⟨Z2671,Z6592,Z2671,Z2671⟩,⟨Z3460,(R Z7544 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z746 79),(R Z5032 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2040,(R Z6054 u28 28),Z2040,Z2040⟩,⟨Z2870,(R Z6746 u68 68),Z2870,Z2870⟩,⟨Z3716,Z7830,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5283 u38 38) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2343,(R Z6295 u88 88),Z2343,Z2343⟩,⟨(R u108 Z3109 108),Z6997,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4648,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5565 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),(R Z6456 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z7392,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z586 u28 28),(R (R (R Z4859 u38 38) u100 100) u102 102),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1822,(R Z5960 u68 68),Z1822,Z1822⟩,⟨(R u49 Z2706 49),Z6631,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z7604,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z765 15),Z5098,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2080 u102 102),Z6098,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2902,(R Z6786 u68 68),Z2902,Z2902⟩,Z3765⟩⟩,⟨⟨⟨Z165,Z4252,Z165,Z165⟩,⟨Z1188,(R (R Z5445 u38 38) u102 102),Z1188,Z1188⟩,⟨Z2378,Z6343,Z2378,Z2378⟩,⟨(R u127 Z3153 127),(R Z7091 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z394,(R (R (R Z4742 u38 38) u76 76) u102 102),Z394,Z394⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R Z5676 u38 38) u102 102),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u113 Z2573 113),(R Z6488 u28 28),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R Z3316 u96 96),Z7446,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z658 79),Z4902,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1911,(R Z5992 u68 68),Z1911,Z1911⟩,⟨(R Z2775 u22 22),Z6691,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3619,(R Z7658 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z922,(R (R Z5129 u38 38) u102 102),Z922,Z922⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6131,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2953 113),(R (R Z6819 u28 28) u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u81 81),Z5189,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2212 u44 44),Z6235,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3013 u90 90),(R Z6868 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z247,(R Z4408 u90 90),Z247,Z247⟩,⟨(R (R Z1282 u81 81) u90 90),Z5498,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2469,(R Z6380 u88 88),Z2469,Z2469⟩,⟨Z3217,Z7157,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z450 65),Z4781,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5792 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6564,Z2645,Z2645⟩,⟨Z3395,(R Z7524 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z720 u94 94),(R Z4987 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2019,(R Z6026 u68 68),Z2019,Z2019⟩,⟨(R u127 Z2837 127),(R Z6721 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,Z7752,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4056 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R Z5231 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2304,Z6278,Z2304,Z2304⟩,⟨Z3082,(R Z6956 u88 88),Z3082,Z3082⟩⟩,⟨⟨Z300,(R Z4568 u100 100),Z300,Z300⟩,⟨Z1375,(R (R Z5543 u90 90) u100 100),Z1375,Z1375⟩,⟨(R u49 Z2516 49),Z6416,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3250 127),(R Z7319 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1791,(R (R Z5816 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2684,Z6600,Z2684,Z2684⟩,⟨Z3498,(R Z7550 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),(R Z5055 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2050,Z6064,Z2050,Z2050⟩,⟨Z2878,(R (R Z6767 u28 28) u68 68),Z2878,Z2878⟩,Z3742⟩⟩,⟨⟨⟨Z147,Z4169,Z147,Z147⟩,⟨Z1130,Z5311,Z1130,Z1130⟩,⟨Z2348,(R Z6302 u28 28),Z2348,Z2348⟩,⟨(R u108 Z3113 108),Z7020,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z353,Z4696,Z353,Z353⟩,⟨(R u30 Z1452 30),(R Z5577 u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2541,(R Z6462 u28 28),Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R Z7401 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z618,(R (R Z4868 u38 38) u102 102),Z618,Z618⟩,⟨Z1830,(R Z5970 u68 68),Z1830,Z1830⟩,⟨(R u49 Z2719 49),Z6643,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3551,Z7631,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z786 79),(R Z5103 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2096,Z6107,Z2096,Z2096⟩,⟨(R Z2909 u88 88),(R (R Z6796 u68 68) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4332 u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1192,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1192,Z1192⟩,⟨(R u106 Z2386 106),Z6348,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3164 127),(R Z7095 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4754 u90 90),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5704,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6535,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3320,(R (R Z7489 u28 28) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z671,(R (R (R Z4912 u38 38) u76 76) u102 102),Z671,Z671⟩,⟨(R Z1920 u102 102),(R Z5998 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6698,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3635,(R Z7671 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z941,Z5137,Z941,Z941⟩,⟨(R u106 Z2168 106),Z6139,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2961,(R (R Z6825 u28 28) u68 68),Z2961,Z2961⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z951,(R (R Z5157 u38 38) u102 102),Z951,Z951⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6155,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z2986 u42 42),(R Z6841 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z213 1),Z4360,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1205 u22 22),(R Z5472 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2401,(R (R Z6356 u28 28) u88 88),Z2401,Z2401⟩,⟨Z3183,Z7128,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z414 1),Z4760,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6543,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R Z7499 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4952 u76 76) u90 90),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1989,(R Z6007 u68 68),Z1989,Z1989⟩,⟨(R u86 Z2792 86),Z6704,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3644,(R Z7685 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3992,Z35,Z35⟩,⟨Z989,Z5210,Z989,Z989⟩,⟨(R u108 Z2224 108),Z6244,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3045 127),(R Z6889 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4456,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u30 Z1294 30),Z5507,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2479 u44 44),(R Z6391 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3227 u94 94),(R Z7293 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z481 u42 42),Z4801,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1735 u38 38),(R (R Z5804 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,Z6575,Z2664,Z2664⟩,⟨Z3418,(R Z7532 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,Z6038,Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R Z6732 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3694,Z7767,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2330,Z6286,Z2330,Z2330⟩,⟨Z3099,(R Z6974 u28 28),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4600 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1390,Z1390⟩,⟨(R u113 Z2525 113),Z6438,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),(R Z7335 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4835,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1812 u100 100),Z5867,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2695,Z6616,Z2695,Z2695⟩,⟨Z3508,(R Z7563 u88 88),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z757 79),Z5069,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2064,Z6087,Z2064,Z2064⟩,⟨Z2885,(R Z6776 u68 68),Z2885,Z2885⟩,Z3756⟩⟩,⟨⟨⟨Z156,Z4196,Z156,Z156⟩,⟨Z1167,(R Z5427 u90 90),Z1167,Z1167⟩,⟨(R (R Z2369 u38 38) u42 42),Z6320,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3124,Z7067,Z3124,Z3124⟩⟩,⟨⟨Z366,Z4724,Z366,Z366⟩,⟨(R Z1494 u94 94),Z5595,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6472 u28 28),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7409 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4874 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1886,(R (R Z5976 u68 68) u88 88),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6663,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,(R Z7649 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5110 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2109,(R Z6114 u88 88),Z2109,Z2109⟩,⟨(R u49 Z2921 49),(R (R Z6802 u68 68) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R (R Z5162 u38 38) u102 102),Z961,Z961⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6160,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2992,(R Z6847 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z227 65),(R Z4376 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R (R Z5478 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u30 Z3196 30),Z7136,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u65 Z434 65),Z4767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1659,(R Z5774 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2623 113),Z6555,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3359,(R (R Z7504 u28 28) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z702,(R Z4962 u76 76),Z702,Z702⟩,⟨Z2004,(R Z6016 u68 68),Z2004,Z2004⟩,⟨Z2806,Z6710,Z2806,Z2806⟩,⟨Z3661,Z7737,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1000 82),Z5216,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u108 Z2274 108),Z6255,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3056 127),(R Z6918 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4500,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1341,(R (R Z5522 u90 90) u100 100),Z1341,Z1341⟩,⟨(R u108 Z2498 108),(R Z6398 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3234 63),(R Z7310 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4809,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1765,(R (R Z5808 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2668,Z6588,Z2668,Z2668⟩,⟨Z3436,(R Z7537 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2037,(R Z6047 u88 88),Z2037,Z2037⟩,⟨Z2859,(R Z6739 u68 68),Z2859,Z2859⟩,⟨Z3701,Z7794,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4112 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1069,(R (R Z5280 u38 38) u102 102),Z1069,Z1069⟩,⟨Z2340,Z6291,Z2340,Z2340⟩,⟨Z3106,(R Z6980 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4617 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5558 u38 38) u90 90) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z6448,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z7359,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4843,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1817,(R Z5956 u68 68),Z1817,Z1817⟩,⟨(R Z2699 u100 100),Z6623,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3521,(R Z7571 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5092 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6094,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2896,(R (R Z6781 u28 28) u68 68),Z2896,Z2896⟩,Z3762⟩⟩,⟨⟨⟨Z161,Z4232,Z161,Z161⟩,⟨(R Z1180 u88 88),Z5440,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6336,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3140 63),(R Z7085 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z377,(R Z4734 u76 76),Z377,Z377⟩,⟨Z1499,(R (R Z5622 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2570 113),(R Z6484 u28 28),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),(R Z7427 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4893,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1894 u38 38),(R (R Z5984 u28 28) u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6671,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,(R Z7653 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R (R Z5118 u38 38) u102 102),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u106 Z2115 106),(R Z6122 u28 28),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2946 113),(R Z6815 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z965 u81 81),Z5168,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u106 Z2187 106),Z6167,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3003 106),(R Z6855 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4392 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,Z5487,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6375 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3211,Z7151,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z446 65),(R Z4774 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5788 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6560,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,(R (R Z7510 u28 28) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z715,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z715,Z715⟩,⟨Z2010,(R Z6022 u68 68),Z2010,Z2010⟩,⟨(R u63 Z2823 63),(R Z6715 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3680,Z7745,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4040,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1023,(R Z5222 u90 90),Z1023,Z1023⟩,⟨Z2300,Z6268,Z2300,Z2300⟩,⟨(R u127 Z3063 127),(R Z6949 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4555 u38 38) u100 100) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1369,(R Z5529 u90 90),Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R Z6404 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7316 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z512,(R Z4813 u90 90),Z512,Z512⟩,⟨Z1787,(R (R Z5813 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2678,Z6595,Z2678,Z2678⟩,⟨Z3463,(R Z7546 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),(R Z5042 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2047,(R Z6056 u28 28),Z2047,Z2047⟩,⟨Z2871,(R Z6747 u68 68),Z2871,Z2871⟩,⟨Z3719,Z7831,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4136 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1112 86),(R (R Z5284 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2344,(R Z6296 u88 88),Z2344,Z2344⟩,⟨Z3110,Z6998,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z344 79),Z4680,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5573 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2535 113),(R Z6458 u28 28),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),Z7395,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4860 u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1824,(R Z5966 u68 68),Z1824,Z1824⟩,⟨(R u49 Z2707 49),Z6632,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3539,Z7617,Z3539,Z3539⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5099,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z2081 u100 100),Z6099,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2906,(R Z6790 u68 68),Z2906,Z2906⟩,Z3767⟩⟩,⟨⟨⟨Z167,(R Z4316 u90 90),Z167,Z167⟩,⟨Z1189,Z5448,Z1189,Z1189⟩,⟨(R u106 Z2380 106),Z6344,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3154 127),(R Z7092 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4748 u76 76),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u30 Z1506 30),(R (R Z5677 u38 38) u102 102),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6490 u28 28),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3317,Z7450,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4903,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1912,(R Z5994 u68 68),Z1912,Z1912⟩,⟨(R (R Z2776 u22 22) u38 38),Z6692,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3620,(R Z7659 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z935,Z5133,Z935,Z935⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6132,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2955 113),(R (R Z6820 u28 28) u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3918 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z5190,Z970,Z970⟩,⟨(R Z2214 u44 44),Z6236,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3018,(R Z6878 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z249,(R Z4412 u90 90),Z249,Z249⟩,⟨(R (R Z1283 u81 81) u90 90),Z5502,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2470,(R Z6386 u88 88),Z2470,Z2470⟩,⟨Z3220,Z7167,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z452 65),Z4782,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5793 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6566,Z2647,Z2647⟩,⟨Z3397,(R Z7527 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z721 u94 94),(R Z4999 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2024,(R Z6027 u68 68),Z2024,Z2024⟩,⟨(R u127 Z2840 127),(R Z6722 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3689,Z7753,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4064 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1048 u22 22),(R Z5232 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2315,Z6280,Z2315,Z2315⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6957 u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4572 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,(R (R Z5547 u90 90) u100 100),Z1381,Z1381⟩,⟨(R u49 Z2517 49),Z6420,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3251 127),Z7329,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4822 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1808,Z5824,Z1808,Z1808⟩,⟨Z2686,Z6604,Z2686,Z2686⟩,⟨Z3500,(R Z7551 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z751 79),(R Z5056 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2051 u38 38),Z6068,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2880,(R Z6769 u68 68),Z2880,Z2880⟩,Z3745⟩⟩,⟨⟨⟨Z149,Z4172,Z149,Z149⟩,⟨Z1136,(R Z5418 u90 90),Z1136,Z1136⟩,⟨Z2351,Z6310,Z2351,Z2351⟩,⟨(R u108 Z3114 108),Z7031,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z354,Z4708,Z354,Z354⟩,⟨(R u30 Z1453 30),(R Z5581 u90 90),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u49 Z2542 49),(R Z6464 u28 28),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R Z7402 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4870 u38 38) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1831,(R Z5971 u68 68),Z1831,Z1831⟩,⟨(R u113 Z2727 113),Z6644,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,Z7632,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5105 u90 90) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2104 u42 42),Z6108,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2910 u88 88),(R (R Z6797 u68 68) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4336 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1199 32),(R Z5467 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u106 Z2387 106),(R Z6350 u88 88),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3165 127),Z7106,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4755,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5706,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2594,Z6536,Z2594,Z2594⟩,⟨Z3323,(R Z7491 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z676,(R Z4917 u76 76),Z676,Z676⟩,⟨(R Z1922 u102 102),(R Z5999 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2781,Z6699,Z2781,Z2781⟩,⟨Z3637,(R Z7672 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z943,(R (R (R Z5148 u38 38) u100 100) u102 102),Z943,Z943⟩,⟨(R u106 Z2170 106),Z6140,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2965,(R (R Z6826 u28 28) u68 68),Z2965,Z2965⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28264 ok28264)
