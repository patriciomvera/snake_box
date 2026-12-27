import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29975 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 1098959680723877908) (lf 90117)) (node (lf 270361) (lf 7822176171160722800656) (lf 9003074071839315427408) (lf 270361)) (node (lf 61028331806791) (lf 16643981408) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 909834889686761540) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3342701) (lf 120952453562404) (lf 5033517067)) (node (lf 12349415590) (lf 1135007169977434136) (lf 12349415590) (lf 12349415590)) (node (lf 51132995510293) (lf 12818645000) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 1062970471157170268) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422724115) (lf 116553870237720) (lf 9002812842170206535722) (lf 3422724115)) (node (lf 12349489300) (lf 138548935098396) (lf 12349489300) (lf 12349489300)) (node (lf 51133398294557) (lf 1004418175557320724) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 1062942977795899400) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 12483584058) (lf 936849884542795832) (lf 12550643867)) (node (lf 1564847) (lf 11677728814) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 105014769451050) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 8707529812508821061644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3293509) (lf 9002893894868871446548) (lf 1204363)) (node (lf 10773348921001831055364) (lf 102264245534736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125297806) (lf 1080981565830070358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 1098986074036666436) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1206980094371930116) (lf 3539321) (lf 114356189265956) (lf 1206980094371930116)) (node (lf 8633913991695749628042) (lf 1135020364117164056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295802005) (lf 105012756086796) (lf 14295802005) (lf 14295802005)) (node (lf 16712130803) (lf 76969840574472) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 927831143905607708) (lf 108856349261872) (lf 1220629)) (node (lf 101717107859607) (lf 100066832859176) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 105015708942372) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606975708) (lf 936849882931986440) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569877) (lf 16107462768) (lf 1062963868517138492) (lf 51131384569877)) (node (lf 1728707) (lf 9298276001523035996206) (lf 1728707) (lf 1728707)) (node (lf 8121032807) (lf 114362027737136) (lf 8121032807) (lf 8121032807)) (node (lf 3522833) (lf 9002812825677532119052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 9002956945263654748180) (lf 4630814725)) (node (lf 127005875314855) (lf 1080943082923098128) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027440272) (lf 76972189384712) (lf 14027440272) (lf 14027440272)) (node (lf 8255332403) (lf 1062958370959122502) (lf 8255332403) (lf 8255332403))) (node (node (lf 81605370723237347941498886) (lf 107212852977692) (lf 828753594659766310) (lf 81605370723237347941498886)) (node (lf 131403384971431) (lf 6862945485923151052828) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 945832893937762316) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164280) (lf 909808493555515400) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14295408773) (lf 837761900606865448) (lf 945866977925742640) (lf 14295408773)) (node (lf 8120639513) (lf 138549740404776) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450596896) (lf 122610311200804) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 107759119400968) (lf 2105567) (lf 2105567))) (node (node (lf 990878240020267148) (lf 1117012567442522202) (lf 8117477227315245695044) (lf 990878240020267148)) (node (lf 127008023044231) (lf 9150666024534118629430) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726059) (lf 1004411580500721714) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 9002947933666353479692) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 4026925092) (lf 13355901063)) (node (lf 26940786663433) (lf 92365419511832) (lf 26940786663433) (lf 26940786663433)) (node (lf 133604958691475) (lf 107764957872136) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187077582389332) (lf 1004423677142073424) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 44531361882121) (lf 1080971122617221136) (lf 7748542329347709157414) (lf 44531361882121)) (node (lf 32439284424723) (lf 7822239228152575868956) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439131) (lf 81370236190740) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 114354578292744) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 107214061436974) (lf 9002902918560800620594) (lf 31337759285257)) (node (lf 102816351084699) (lf 6863008546213539004462) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 882796792805621798) (lf 1990891) (lf 1990891)) (node (lf 1056893) (lf 990907372917112840) (lf 1056893) (lf 1056893))) (node (node (lf 1269911) (lf 79171279847440) (lf 945866979402203210) (lf 1269911)) (node (lf 1663051) (lf 119860592590926) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 107764957872188) (lf 16980484331) (lf 16980484331)) (node (lf 3244331) (lf 990873288056274964) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 891794094777925652) (lf 155655)) (node (lf 794657) (lf 9297915697060171284496) (lf 1098993765584797778) (lf 794657)) (node (lf 100949364644900102929432590) (lf 138555109113976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 945863686705791044) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 3506545) (lf 936856480001851428) (lf 13624254603)) (node (lf 12349415590) (lf 1080966172666970136) (lf 12349415590) (lf 12349415590)) (node (lf 14295916741) (lf 129749620613128) (lf 14295916741) (lf 14295916741)) (node (lf 16980549845) (lf 129755190755432) (lf 16980549845) (lf 16980549845))) (node (node (lf 5570256915) (lf 131954482479128) (lf 8117504234619358806058) (lf 5570256915)) (node (lf 16376070292) (lf 1080949679992864796) (lf 16376070292) (lf 16376070292)) (node (lf 68725987057693) (lf 81370840555540) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 108856349163528) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 107214866743354) (lf 945863679390810172) (lf 12550627467)) (node (lf 1441222253529727024) (lf 927837187193028654) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1892455) (lf 105014769811498) (lf 1892455) (lf 1892455)) (node (lf 3408135) (lf 909804095509135372) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1597587) (lf 3162443) (lf 7748542319452104507412) (lf 1597587)) (node (lf 30239724216359) (lf 113259361976336) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510223439) (lf 1135026961187078234) (lf 6510223439) (lf 6510223439)) (node (lf 1153054011731837136) (lf 1004413780866187334) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 86321394720901) (lf 3391869) (lf 115455700910116) (lf 86321394720901)) (node (lf 15839084684) (lf 1135023662652096536) (lf 15839084684) (lf 15839084684)) (node (lf 134704470204565) (lf 105012756185100) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 936825693675814920) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 981874339434151964) (lf 129749620326448) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 102265856147496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 122608700391460) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 107756703416328) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 16912769148) (lf 1062964968028782652) (lf 85837127663781805736280076)) (node (lf 116561454579844) (lf 117659958689846) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642281) (lf 120959097602096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 936825693676208140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 107762072780933) (lf 3490135) (lf 1062930883168501780) (lf 107762072780933)) (node (lf 127005338427527) (lf 783712100156669976) (lf 127005338427527) (lf 127005338427527)) (node (lf 16107839632) (lf 122605478772744) (lf 16107839632) (lf 16107839632)) (node (lf 16443662547) (lf 945866978798223434) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 878294295977984016) (lf 91266444820518) (lf 13892722831)) (node (lf 1071961176664227982) (lf 9150341751067296202780) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644751572) (lf 105012756545548) (lf 16644751572) (lf 16644751572)) (node (lf 136905775554745) (lf 81370839941128) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 981877088682983464) (lf 1098992666072973360) (lf 5838675991)) (node (lf 16711622839) (lf 7896161319033439420456) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 129755190755364) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 990900775847247880) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 131954482479200) (lf 8707854102468317904964) (lf 221207)) (node (lf 1035945575395639430) (lf 12483035194) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 1004423675128807474) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 9002956940865608237068) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 115454224236580) (lf 22541666230281)) (node (lf 57727112241161) (lf 837765192095219736) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043744303020015894674) (lf 108858027065352) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 990907379560972370) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907429036952849072140) (lf 89620666875928) (lf 8117504232420335550502) (lf 82209907429036952849072140)) (node (lf 12550856883) (lf 102265050841116) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855771) (lf 882810540257738772) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 134148203511816) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 1135014320159031342) (lf 9002956961756329164850) (lf 10330428896601853558792)) (node (lf 855786745484361882) (lf 9150404811357684154414) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 1004413778718703654) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 1062970465587003400) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 6198808649475800924176) (lf 9003002010946742485066) (lf 1237135)) (node (lf 12175256455500754599946) (lf 119860995244116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 111063492804668) (lf 16980484325) (lf 16980484325)) (node (lf 3359023) (lf 7231871355800711905300) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 990873288056471572) (lf 1138821)) (node (lf 319523) (lf 783705506442493968) (lf 1099008059235991656) (lf 319523)) (node (lf 131405666967751) (lf 1135020364117311566) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946225) (lf 990899676537126980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624500363) (lf 3277173) (lf 1062957271447273508) (lf 13624500363)) (node (lf 10994736881380318601250) (lf 14227767320) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 134705007206611) (lf 860268902083624972) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147507) (lf 134148204068959) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 756694358065217564) (lf 97860561813552) (lf 12013707411)) (node (lf 65424633258023) (lf 9298239962830412316700) (lf 65424633258023) (lf 65424633258023)) (node (lf 105181121531399715726983196) (lf 1062972117538930708) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067245789) (lf 120952453464072) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 1116999922454822970) (lf 936857579513495612) (lf 1286173)) (node (lf 1597507) (lf 8855392014166615818286) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 12818284592) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 76972793561100) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 7748569341049868779540) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 9664462864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750412305) (lf 9298276037806919712880) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541456) (lf 1004418178912763974) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 702640716170477700) (lf 3539325) (lf 1098999263142838308) (lf 702640716170477700)) (node (lf 26941189349415) (lf 1135026961187029016) (lf 26941189349415) (lf 26941189349415)) (node (lf 47834326425623) (lf 1004410478438940684) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 1062926485121237000) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 1080971123422527516) (lf 936856480001851440) (lf 10182981046450943836164)) (node (lf 1515577) (lf 9150422822457658785832) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 111063492804644) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 120952453562376) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 1080977171206242382) (lf 1098999263142838332) (lf 88521223348365)) (node (lf 1630279) (lf 138550679928886) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 6980100144) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 7305793435686459179020) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 828753594659684388) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 981870486713761816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020456222141603906) (lf 105014500835336) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 111063493050442) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 10939924496) (lf 9002812839971183280166) (lf 13892706439)) (node (lf 3288719377) (lf 95667980976156) (lf 3288719377) (lf 3288719377)) (node (lf 2031830) (lf 1062926485121916940) (lf 2031830) (lf 2031830)) (node (lf 16712114361) (lf 93461307228168) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282159251) (lf 1080956280485314600) (lf 1098993765584617520) (lf 12282159251)) (node (lf 1531963) (lf 9298113868637915480104) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 105014500917286) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 945866977925742600) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 1135043456478969976) (lf 8117504250012521594950) (lf 778263)) (node (lf 4765294601) (lf 954865382027067450) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314408036) (lf 1099000916571226162) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309861) (lf 1062926485121990668) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 134148203610148) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 1080959575597105176) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 122609103093768) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 115455701016658) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170764) (lf 95662008287256) (lf 990883184466690086) (lf 87970662170764)) (node (lf 16308986035) (lf 9150422815860589019164) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 891794096455729172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 936839987327189000) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 882806686598266936) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 837765194645454894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1004423674323501094) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 1099008059235991560) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826959) (lf 702640713149677584) (lf 8117513262709334491216) (lf 1826959)) (node (lf 129207314800843) (lf 138552693194836) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 12818645052) (lf 7584210991) (lf 7584210991)) (node (lf 3277107) (lf 81367887380500) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 7305793440084505690132) (lf 1138823)) (node (lf 1400995) (lf 100065222246416) (lf 1400995) (lf 1400995)) (node (lf 131405532717199) (lf 1080980466318442580) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129454063665) (lf 122608700686404) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 990902974870536228) (lf 9887580933094851559428)) (node (lf 11745452171) (lf 16107044888) (lf 11745452171) (lf 11745452171)) (node (lf 14832804037) (lf 76972189581324) (lf 14832804037) (lf 14832804037)) (node (lf 7986896951) (lf 76968229961736) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 101159096746032) (lf 12013756563)) (node (lf 11437512781245968597014) (lf 783718700582027304) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103053766813) (lf 105014769303588) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 945853783786012680) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143888187405) (lf 14631067738) (lf 1098989367538040892) (lf 18143888187405)) (node (lf 680003) (lf 1116988373153349678) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 108858027065392) (lf 16577781959) (lf 16577781959)) (node (lf 3162383) (lf 76969840869388) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 9002947938064399990804) (lf 2483134469)) (node (lf 100617059377319) (lf 927820694518611984) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965201) (lf 120959097626716) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 108864469794886) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 3441023) (lf 765703199339659302) (lf 5301723147)) (node (lf 61026049777679) (lf 1117024657037197336) (lf 61026049777679) (lf 61026049777679)) (node (lf 16577650899) (lf 909832137485139980) (lf 16577650899) (lf 16577650899)) (node (lf 70926621122665) (lf 801722100888010760) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14295408787) (lf 1135014318951071772) (lf 1062957271447273520) (lf 14295408787)) (node (lf 31339772715033) (lf 119858042454056) (lf 31339772715033) (lf 31339772715033)) (node (lf 70925010313297) (lf 115461539381284) (lf 70925010313297) (lf 70925010313297)) (node (lf 14093889000144529899614) (lf 891820483057057800) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 720662262378037388) (lf 117660831187030) (lf 7674737355146901635140) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 9298122883533751631926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 134148203995184) (lf 7181262891) (lf 7181262891)) (node (lf 3440925) (lf 8117477196528920117260) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79187223900077411688054791) (lf 3244381) (lf 990883183660941348) (lf 79187223900077411688054791)) (node (lf 26940786663461) (lf 1134992876326060056) (lf 26940786663461) (lf 26940786663461)) (node (lf 102158438020456222074355730) (lf 6375735304) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 1062960569982378058) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 963877532305375248) (lf 7748515307749944885286) (lf 9346855575561)) (node (lf 7583703081) (lf 9150368772665060474908) (lf 7583703081) (lf 7583703081)) (node (lf 104576584825608357357961242) (lf 1004393986301149204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 4026826760) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 11678277678) (lf 129749620686896) (lf 14429905047)) (node (lf 11584825526706189451290) (lf 1134999473396383784) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1925351) (lf 1004403883113906214) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 945870276460675080) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 819734300642705424) (lf 8117504252211544850506) (lf 1319063)) (node (lf 7047094341) (lf 1116994970223116346) (lf 7047094341) (lf 7047094341)) (node (lf 1639378441399517284) (lf 945860937456959544) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227943) (lf 882786895388770324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 5033271307) (lf 3211625) (lf 101162049536036) (lf 5033271307)) (node (lf 57728186064937) (lf 954863182198259736) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158341) (lf 122609640030216) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 1098993770618060882) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114359947894926) (lf 286744) (lf 93462515286058) (lf 114359947894926)) (node (lf 12416606357) (lf 119857237147676) (lf 12416606357) (lf 12416606357)) (node (lf 53332555817045) (lf 1004413777510744084) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019261) (lf 882798990016725000) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 1062950674377441336) (lf 6107389979)) (node (lf 8389107741) (lf 113261375242286) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 1098983323579875366) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 6420223621556246741008) (lf 990906274210873424) (lf 2214830097)) (node (lf 1053955576127045770) (lf 14630518874) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 134153237332028) (lf 16175194347) (lf 16175194347)) (node (lf 3424567) (lf 945837291111579668) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 9002812830075578630164) (lf 155653)) (node (lf 6509830169) (lf 756683908678221840) (lf 990907373722501202) (lf 6509830169)) (node (lf 61028197556295) (lf 16912449632) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 909834883244310596) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3285391) (lf 6979813412) (lf 9597722763)) (node (lf 12349415590) (lf 12482723864) (lf 12349415590) (lf 12349415590)) (node (lf 64327672045589) (lf 6980100104) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114389) (lf 1062970465587028060) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570207763) (lf 119859854393368) (lf 7305793452179133595690) (lf 5570207763)) (node (lf 16376070322) (lf 954848889352650780) (lf 16376070322) (lf 16376070322)) (node (lf 68725718605853) (lf 990873288258060308) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 101158828245000) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 990893080071340088) (lf 14698127515)) (node (lf 4094107697) (lf 131953073193006) (lf 4094107697) (lf 4094107697)) (node (lf 15906676933) (lf 882810541734133802) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 9002677717688710758412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3342661) (lf 7748524305053594992660) (lf 1335435)) (node (lf 10773348921001831055364) (lf 837748701971038224) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125265038) (lf 1135024762163822678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 1099000917779185732) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86321394720907) (lf 3187075) (lf 1062963868517138468) (lf 86321394720907)) (node (lf 15906201741) (lf 981901273039798296) (lf 15906201741) (lf 15906201741)) (node (lf 16443416725) (lf 76972189679628) (lf 16443416725) (lf 16443416725)) (node (lf 16712130791) (lf 882782497342062600) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944596496403) (lf 927848736091652124) (lf 114354578489392) (lf 15944596496403)) (node (lf 135802102669479) (lf 7896026211044618059816) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944732) (lf 12818284580) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606910172) (lf 990893079265738760) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569869) (lf 16643981347) (lf 1098992666072973372) (lf 51131384569869)) (node (lf 1613893) (lf 102266795671606) (lf 1613893) (lf 1613893)) (node (lf 7047274537) (lf 114355585286192) (lf 7047274537) (lf 7047274537)) (node (lf 3178773) (lf 7231952416195958210572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 990873288862040084) (lf 10000375941)) (node (lf 127004935774343) (lf 1134986279256850448) (lf 127004935774343) (lf 127004935774343)) (node (lf 131955422773392) (lf 122604941836296) (lf 131955422773392) (lf 131955422773392)) (node (lf 7718199347) (lf 1098987173548294214) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 107214597963811) (lf 91263492030502) (lf 9731956875)) (node (lf 855780147877691534) (lf 92369446043676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 990896930777956364) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259417144) (lf 936830091722391560) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 954848892909928580) (lf 11275624488) (lf 1098989367538040880) (lf 954848892909928580)) (node (lf 66524279021593) (lf 7822347321140702724136) (lf 66524279021593) (lf 66524279021593)) (node (lf 843877) (lf 12818645028) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 1098986069003108360) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489035404) (lf 1135026963804553306) (lf 936856481612562500) (lf 990879889489035404)) (node (lf 1035945575865442498) (lf 9298239977124063477814) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 909832140035276850) (lf 16040943819) (lf 16040943819)) (node (lf 3473695) (lf 8117513225325939146764) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 107756703318052) (lf 13356032135)) (node (lf 57727649128487) (lf 1080956277062172696) (lf 57727649128487) (lf 57727649128487)) (node (lf 133605361377491) (lf 107758515421192) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 114356189388880) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44533509398541) (lf 1116982327450206224) (lf 8117477210822571278374) (lf 44533509398541)) (node (lf 11289668611578869858322) (lf 819740900531290140) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139083) (lf 1004400583371014164) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 120952453365768) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 1080971124630487086) (lf 9002920932959310135346) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 100067235512366) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 1004410480183771174) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 1062964968028782600) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 1080943082922508304) (lf 9002956974950468698186) (lf 1269903)) (node (lf 58829979639883) (lf 13825212494) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 107758515421244) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260715) (lf 1062930883167944724) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 909808493555843092) (lf 155659)) (node (lf 10805813393) (lf 6715398548333900709904) (lf 1062970465587101788) (lf 10805813393)) (node (lf 114912858300615) (lf 954876377143345230) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 945863680263340100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 3539313) (lf 945863679390810148) (lf 13624270987)) (node (lf 1507497) (lf 1116994970222805016) (lf 1507497) (lf 1507497)) (node (lf 16443416787) (lf 134153237331976) (lf 16443416787) (lf 16443416787)) (node (lf 16443547861) (lf 129749620686943) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570453523) (lf 136350381572120) (lf 936842187961401386) (lf 5570453523)) (node (lf 1499191) (lf 1116978477548699676) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 122605479460884) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 111055640854536) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 990899676335603772) (lf 14698111115)) (node (lf 1441222253529727008) (lf 9150512897748741242926) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7449944167) (lf 1098983323848310826) (lf 7449944167) (lf 7449944167)) (node (lf 3457287) (lf 936825693676011532) (lf 3457287) (lf 3457287)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 8117477200926966628372) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 116557896908816) (lf 30239724199943) (lf 30239724199943)) (node (lf 7583965263) (lf 1117024657037197408) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541484) (lf 936857580520210502) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940485) (lf 3416479) (lf 1098993765584617508) (lf 9731940485)) (node (lf 15839084684) (lf 117654187327512) (lf 15839084684) (lf 15839084684)) (node (lf 9003002017000365523092) (lf 76972189777932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 945832893064773640) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980732527781374738436) (lf 981891931620196380) (lf 134148203708464) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 7822257249148155150376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 108864469516324) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 108856349261832) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 16913031292) (lf 1098993765584617532) (lf 86322065875085)) (node (lf 125357547602052) (lf 12214599734) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584161833) (lf 120952655151152) (lf 7584161833) (lf 7584161833)) (node (lf 3326229) (lf 945832893065166860) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3539287) (lf 1098959680724336660) (lf 1105927)) (node (lf 127005875298439) (lf 837755296490422296) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728595) (lf 12818087944) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1004418179181199434) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 1098969576328527910) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 9297915703657241051164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1753300) (lf 76972794044428) (lf 1753300) (lf 1753300)) (node (lf 16712130745) (lf 1062930883167813640) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691175955) (lf 92365419511843) (lf 990907372917112880) (lf 3691175955)) (node (lf 136901614297257) (lf 8043735271623384268840) (lf 136901614297257) (lf 136901614297257)) (node (lf 942183) (lf 129749620613156) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 108858631045128) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 138549404860512) (lf 1098986069003403332) (lf 221199)) (node (lf 8486466157489704943750) (lf 131953878499386) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 105015306682418) (lf 15772246187) (lf 15772246187)) (node (lf 3195173) (lf 990868890815528972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677860873) (lf 3514795) (lf 120952453464100) (lf 1677860873)) (node (lf 31339370061861) (lf 11677319192) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929188018558074372242) (lf 122608834625544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 990907373118521426) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 82209907429036952849072136) (lf 107212852920344) (lf 936839988938145830) (lf 82209907429036952849072136)) (node (lf 12282388627) (lf 7822257242551085383708) (lf 12282388627) (lf 12282388627)) (node (lf 138003407790235) (lf 882786897200971796) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 91262686642184) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 837769597188259894) (lf 9003001997752602951730) (lf 10330428900450345598984)) (node (lf 1126004372998078634) (lf 9297978763947629002798) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 945860936248999974) (lf 1876069) (lf 1876069)) (node (lf 1056881) (lf 1098999263142838280) (lf 1056881) (lf 1056881))) (node (node (lf 1564823) (lf 6715317483540607893520) (lf 1062960569982451786) (lf 1564823)) (node (lf 12175328513094792527882) (lf 14227865684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399416036) (lf 114362027737148) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162419) (lf 7748380189865518874644) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 81370840268820) (lf 1204357)) (node (lf 352291) (lf 8855220860888101011472) (lf 352291) (lf 352291)) (node (lf 114912858267791) (lf 8043744303011894837332) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 1004423676336767044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 1098986069003108388) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 14362001432) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330785941) (lf 666609717040283660) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 134155384815720) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 936846584397054000) (lf 14161191059)) (node (lf 11437233557518980268054) (lf 9298275991627431346204) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12839492372788973043740) (lf 1099000914557960212) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180253) (lf 6979715080) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15944730714125) (lf 1135009371618508858) (lf 990900775847247932) (lf 15944730714125)) (node (lf 565315) (lf 8855401021365870575662) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 6375833648) (lf 6912794663) (lf 6912794663)) (node (lf 3260685) (lf 1062926485121433612) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 8117504222524730900500) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 131951059927056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 62127843434513) (lf 105012756471820) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663525072) (lf 990900782491205702) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1171471) (lf 3359103) (lf 129749620686884) (lf 1171471)) (node (lf 26941189349391) (lf 131948912312344) (lf 26941189349391) (lf 26941189349391)) (node (lf 12618104422856248672278) (lf 891817738975625228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 1098955282677071880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046451145187332) (lf 1116982328255512604) (lf 945863679390810160) (lf 10182981046451145187332)) (node (lf 3825655849) (lf 9297996775047603634216) (lf 3825655849) (lf 3825655849)) (node (lf 1827035) (lf 111057050353700) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 6979813384) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682645) (lf 1080977173353726030) (lf 129749620686908) (lf 121506840682645)) (node (lf 5839118407) (lf 954863183003811894) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 129755190755376) (lf 7315742795) (lf 7315742795)) (node (lf 3277083) (lf 7674728317161321299980) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 91263491948580) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 85768349646872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102157552558725185994768402) (lf 122606686879752) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 111057654505546) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 13087408144) (lf 828753597881057318) (lf 13892968591)) (node (lf 7583703087) (lf 7600842270470639566876) (lf 7583703087) (lf 7583703087)) (node (lf 2031828) (lf 105013292859412) (lf 2031828) (lf 2031828)) (node (lf 17249018041) (lf 3221520392) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642899) (lf 1080971124227833896) (lf 120953259130928) (lf 14429642899)) (node (lf 33539064487979) (lf 981877084186689576) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 860285396503117862) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 990902974870536200) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 702640708586242064) (lf 936857581124190278) (lf 778255)) (node (lf 7047094343) (lf 9298113878533520130106) (lf 7047094343) (lf 7047094343)) (node (lf 13429788193594314408036) (lf 882810542673657912) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326245) (lf 1098955282677825548) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1138699) (lf 3260771) (lf 1098976173398310948) (lf 1138699)) (node (lf 57728185999397) (lf 1116988373152940056) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995625029) (lf 114355585286152) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 122609640210514) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936836693155233932) (lf 107214061027352) (lf 8707854085975643488294) (lf 936836693155233932)) (node (lf 16308920467) (lf 113260167282716) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029609626) (lf 1004411578487455764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 990883183660941320) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 981891933365026870) (lf 891813885987225656) (lf 6107144219)) (node (lf 4094124061) (lf 8855274920576303972398) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 105014501376038) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 666609713080860684) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 8855139796094808195088) (lf 945870277937086544) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 119861129461846) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960495) (lf 14966128700) (lf 7449960495) (lf 7449960495)) (node (lf 3309875) (lf 882786895388868628) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 7748515297854340235284) (lf 1204359)) (node (lf 1466531) (lf 819734303461523472) (lf 1466531) (lf 1466531)) (node (lf 131405532684431) (lf 1135023662652194900) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184976) (lf 1062957277017636932) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1206973497100812292) (lf 3424633) (lf 1062960569982205988) (lf 1206973497100812292)) (node (lf 15772016811) (lf 16643981336) (lf 15772016811) (lf 15772016811)) (node (lf 16443482325) (lf 1004393985764278284) (lf 16443482325) (lf 16443482325)) (node (lf 7986798679) (lf 747674506507681800) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 878304192388087836) (lf 882806686598234160) (lf 14161240211)) (node (lf 101717107957927) (lf 8855220874082240544808) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053717661) (lf 12818186276) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527069) (lf 1098976173398310920) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537319477269) (lf 14631329882) (lf 945870276460675132) (lf 33537319477269)) (node (lf 1614019) (lf 1135002771931267118) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 111063492804656) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 945832893065068556) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630618117) (lf 3227987) (lf 8117513229723985657876) (lf 4630618117)) (node (lf 96218610196615) (lf 8855391997673941401616) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192721) (lf 12818645087) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 108858631249990) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 3473791) (lf 765703200144965670) (lf 3154239495)) (node (lf 11142328842871013457934) (lf 1135039055815114776) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14430134423) (lf 909804096918732812) (lf 14430134423) (lf 14430134423)) (node (lf 66528306077753) (lf 81367887151112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312389) (lf 878297596123529256) (lf 1098986069003108400) (lf 10537312389)) (node (lf 66524279136281) (lf 11275075624) (lf 66524279136281) (lf 66524279136281)) (node (lf 12986944728738600452128) (lf 115455096930340) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105595) (lf 936856480001851400) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 1080981571400237142) (lf 7748524331441874059332) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 981884780768084022) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 882810542271004722) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 909804097522712588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 91266444738596) (lf 11208351879)) (node (lf 31338833174565) (lf 783718697226534936) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953392339) (lf 105015306240008) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867123) (lf 1099000918181838922) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26939175854093) (lf 89619862126608) (lf 882796793409601574) (lf 26939175854093)) (node (lf 62125695639569) (lf 9297942725255005323292) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357895706) (lf 860280997248581652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 107756703219720) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 13087653934) (lf 134148204068912) (lf 963870385950048390)) (node (lf 11585104750433446281258) (lf 9150666016837537234984) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1990887) (lf 105014501015590) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 990906273405468680) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 837748699420622864) (lf 936859780147445834) (lf 1319055)) (node (lf 5436383241) (lf 1135009369001033786) (lf 5436383241) (lf 5436383241)) (node (lf 1639378441600868452) (lf 105015709335608) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309863) (lf 909808493555646484) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2885804043) (lf 3178861) (lf 107756703416356) (lf 2885804043)) (node (lf 57727649128457) (lf 100062001020952) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 120959097602056) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 120959097700444) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114359947894924) (lf 1335320) (lf 936842186350526506) (lf 114359947894924)) (node (lf 16443187379) (lf 10469769244) (lf 16443187379) (lf 16443187379)) (node (lf 68725987057755) (lf 936830092729516052) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 891806189405683720) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85232590957988797898440714) (lf 1116992774085738550) (lf 7674728341350577111096) (lf 85232590957988797898440714)) (node (lf 1423205656064114716) (lf 116559910174766) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 7674512144379207122956) (lf 3219847) (lf 3219847))) (node (node (lf 270365) (lf 6715371526736136437776) (lf 8707854109065387671632) (lf 270365)) (node (lf 1053962173196812426) (lf 131956025983066) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 891820491177246788) (lf 16175194343) (lf 16175194343)) (node (lf 3506487) (lf 990873288056373268) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 8707691946493453205524) (lf 286725)) (node (lf 270353) (lf 8855193839290336739344) (lf 8707854110164899299410) (lf 270353)) (node (lf 43435743043599) (lf 136355548954736) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 1004413780731969604) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 3457393) (lf 129749620326436) (lf 10403029131)) (node (lf 1384614) (lf 954865381221548056) (lf 1384614) (lf 1384614)) (node (lf 64327135043605) (lf 14966128648) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 1098999268176199772) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570224147) (lf 13087014936) (lf 882798992432857130) (lf 5570224147)) (node (lf 134152768077972) (lf 8855392004271011168284) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725987057749) (lf 1004423673115541524) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 4026925064) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 963877535123947578) (lf 891820483057057852) (lf 12550627475)) (node (lf 4094042145) (lf 136351119769646) (lf 4094042145) (lf 4094042145)) (node (lf 16443547845) (lf 909832139498405930) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 747674506507878412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3162439) (lf 891794097059708948) (lf 1597579)) (node (lf 1315106069256880132) (lf 8855274904083629555728) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 1080983764853325914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 909835989198389318) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731940491) (lf 3219847) (lf 1098992666072973348) (lf 9731940491)) (node (lf 1392780) (lf 116554675683352) (lf 1392780) (lf 1392780)) (node (lf 134705007206597) (lf 860285394758287372) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130775) (lf 891789696731021320) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496389) (lf 963877533110681628) (lf 120952453562416) (lf 15944596496389)) (node (lf 135801968418983) (lf 819747497601056808) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135028616763703452) (lf 107764957872164) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054703836) (lf 101162049536008) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85835946946058649289785356) (lf 16643981379) (lf 990907372917112892) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 7822257256844736544822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032805) (lf 115461539381296) (lf 8121032805) (lf 8121032805)) (node (lf 3227925) (lf 828739304229896204) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 8707854076080038838292) (lf 13221601413)) (node (lf 100617059360903) (lf 9150666003643397701648) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955422773392) (lf 105013292728328) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577896691) (lf 1099000917913403462) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 89619861536784) (lf 909818389160394790) (lf 9731956871)) (node (lf 1071961176664260774) (lf 756690505747988508) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 990868890211549196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 945837291111350280) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1237015) (lf 13087604776) (lf 945870276460675120) (lf 1237015)) (node (lf 11511308765289750265880) (lf 8855364989270316662824) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 876645) (lf 6980100132) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 909835981346619400) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 1135026965952036954) (lf 945863680867319876) (lf 270359)) (node (lf 963883583311200390) (lf 116560715481146) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 936846585403932722) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 945832894541742092) (lf 3490079) (lf 3490079)))) (node (node (node (lf 891803995751956615) (lf 3440993) (lf 111055640854564) (lf 891803995751956615)) (node (lf 31338833174537) (lf 1116985074618007576) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953375891) (lf 122608700391432) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681428) (lf 122609505992784) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 44533509398537) (lf 1116999919636250640) (lf 8707773021182350671910) (lf 44533509398537)) (node (lf 11289920813158002606098) (lf 8855256896282189807644) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733373595) (lf 105013293056020) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 6979616776) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 1116988376039227438) (lf 8117504239017405317170) (lf 10330320810210796666888)) (node (lf 138001260109979) (lf 819750796135940142) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 891817740720455718) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1098993765584617480) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 1116971880478343184) (lf 990902975675990090) (lf 1564827)) (node (lf 58829979607051) (lf 131955220676686) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175177957) (lf 108864469516348) (lf 16175177957) (lf 16175177957)) (node (lf 3309867) (lf 1098959680723779604) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 936830091722719252) (lf 77978150488493595035746308)) (node (lf 10805805200) (lf 95667175669776) (lf 1098999263142936668) (lf 10805805200)) (node (lf 131405666967755) (lf 963883576398102606) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 1004418178778546244) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3178869) (lf 990899676335603748) (lf 11476885643)) (node (lf 1400875) (lf 1135009369000722456) (lf 1400875) (lf 1400875)) (node (lf 14295916693) (lf 134148203995144) (lf 14295916693) (lf 14295916693)) (node (lf 9298276040563618513108) (lf 129757338239080) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 136352529055768) (lf 9002947950159027896362) (lf 10134659219)) (node (lf 31339772796967) (lf 1134992876326617116) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861204) (lf 1062954525352886292) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 114354578391048) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 107759119401020) (lf 14698373275)) (node (lf 1441222253529661472) (lf 9298086850338686091310) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7986815079) (lf 105015306240048) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 945832893064970252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3260747) (lf 8707773011286746021908) (lf 1089541)) (node (lf 56628540203047) (lf 117657408552976) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465169) (lf 1135039055815114848) (lf 5436465169) (lf 5436465169)) (node (lf 132507124990160) (lf 945864786217418822) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10537279629) (lf 3441021) (lf 120953259130916) (lf 10537279629)) (node (lf 1933452) (lf 119853210615832) (lf 1933452) (lf 1933452)) (node (lf 1761367) (lf 882810539720867852) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 990868890009567240) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046451145187346) (lf 89620667432988) (lf 891820483057057840) (lf 10182981046451145187346)) (node (lf 9076653869361651826838) (lf 837761896110571560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 108858027065380) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 114354578489352) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 113260637192270) (lf 120953259130940) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 131953610063926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032745) (lf 122610311200816) (lf 8121032745) (lf 8121032745)) (node (lf 3375385) (lf 76972793757708) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 10469212184) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033618231379) (lf 6375637000) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 990902975072010314) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 819744752043212816) (lf 801731997163995174) (lf 13892706443)) (node (lf 3288719401) (lf 6715398554930970476572) (lf 3288719401) (lf 3288719401)) (node (lf 16644751572) (lf 122604942589964) (lf 16644751572) (lf 16644751572)) (node (lf 17249018101) (lf 1098959680723648520) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838659591) (lf 92369916264488) (lf 115455700910128) (lf 5838659591)) (node (lf 16711622825) (lf 954855486422417448) (lf 16711622825) (lf 16711622825)) (node (lf 942187) (lf 134153237332004) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 1062958370958917640) (lf 2023663) (lf 2023663))) (node (node (lf 778267) (lf 138551552344160) (lf 9003074065242245660740) (lf 778267)) (node (lf 5436399685) (lf 136351925076026) (lf 5436399685) (lf 5436399685)) (node (lf 1941613) (lf 97863514972210) (lf 1941613) (lf 1941613)) (node (lf 3227941) (lf 8707854071681992327180) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751602697) (lf 3539297) (lf 6979715108) (lf 2751602697)) (node (lf 26940786647049) (lf 927837185984806936) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206032956583854226) (lf 111063492804616) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 1004423677276291154) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114908697059469) (lf 107213658325016) (lf 9002947947960004640806) (lf 114908697059469)) (node (lf 16308953267) (lf 837755299040804892) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675210) (lf 1004410478975811604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 828753594659684360) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 12215148598) (lf 1098976173398753330) (lf 10330428900450345582600)) (node (lf 1126004372998078618) (lf 102266258800686) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 1004418176765280294) (lf 7315726437) (lf 7315726437)) (node (lf 1056865) (lf 129749620686856) (lf 1056865) (lf 1056865))) (node (node (lf 1826967) (lf 6862891436130552741904) (lf 1098989367538286666) (lf 1826967)) (node (lf 12175328519691862294538) (lf 131955623329876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 115461539381308) (lf 1957999) (lf 1957999)) (node (lf 3195187) (lf 9002758786880050085908) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1062930883168141332) (lf 1335429)) (node (lf 417827) (lf 9150368766067990708240) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 963886874932985940) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 107764958167108) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 3342709) (lf 108858631045156) (lf 1155085)) (node (lf 10994736881380117200906) (lf 14630469656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 117112149942421) (lf 1004384090159480844) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 1099008064269221996) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 97863514603568) (lf 12013723795)) (node (lf 11437512781245968695334) (lf 6862972514117985091624) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 139103053766869) (lf 105014500835364) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 129749620228104) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537051025429) (lf 13826023502) (lf 108858631045180) (lf 33537051025429)) (node (lf 581699) (lf 9150548926545760272430) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 107764957872176) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 1098955282677268492) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3440975) (lf 936830093333495828) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 136349106503696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7584096337) (lf 12818571312) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 990900776048754758) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 3383707) (lf 134148204068900) (lf 3154255887)) (node (lf 25841409253391) (lf 136347495694360) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 891789698409218060) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 81366276538376) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 1116999920441557020) (lf 990899676335603760) (lf 10537312403)) (node (lf 3825655833) (lf 113260972589096) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 122609103093796) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 129749620326408) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 1135020366734786638) (lf 134148204068924) (lf 121506840682637)) (node (lf 6912925767) (lf 8855392018564662329398) (lf 6912925767) (lf 6912925767)) (node (lf 7315742763) (lf 129749620613168) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 882782499758440460) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 909818389160312868) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 1080949679992307736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 105014769303560) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 122609103339594) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 91266444918822) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 783712103512260636) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 122605478903828) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 97859890610184) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 1116985074618228776) (lf 1062970465587003440) (lf 12282159239)) (node (lf 32439015923739) (lf 1080956277062631464) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 1004400584578973734) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 111057654333448) (lf 1958079) (lf 1958079))) (node (node (lf 10551960966120767406094) (lf 756683904919994384) (lf 9002947965552190685254) (lf 10551960966120767406094)) (node (lf 5436399625) (lf 981886979791339578) (lf 5436399625) (lf 5436399625)) (node (lf 1639371844329750628) (lf 882806688410271800) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162407) (lf 9003074034455920082956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3309923) (lf 101159096746020) (lf 1006739467)) (node (lf 57727112224777) (lf 1135002771930857496) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 115461539381256) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549875) (lf 1062964973599031378) (lf 16980549875) (lf 16980549875))) (node (node (lf 114358941237388) (lf 107214597963800) (lf 9003001991155533185062) (lf 114358941237388)) (node (lf 133602945163411) (lf 116558702215196) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 909832138022010900) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 91266444738568) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959644171) (lf 100066497658934) (lf 936849882932019256) (lf 3959644171)) (node (lf 8389107771) (lf 9150422825756193669166) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 91266445205542) (lf 7852630117) (lf 7852630117)) (node (lf 141304157634800) (lf 666609713886167052) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1318945) (lf 9150287701274697891856) (lf 8707809073069113884752) (lf 1318945)) (node (lf 1053962173398212802) (lf 14362083414) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449927727) (lf 129755190755388) (lf 7449927727) (lf 7449927727)) (node (lf 3326259) (lf 909808493555744788) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 8117450179329202356244) (lf 1335431)) (node (lf 1315073083908046852) (lf 8855256889685120040976) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8781650092566125297862) (lf 9298239993616737894484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 1062957271447494724) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1206980094371930122) (lf 3449251) (lf 945870276460675108) (lf 1206980094371930122)) (node (lf 12550758539) (lf 16912449560) (lf 12550758539) (lf 12550758539)) (node (lf 14832803989) (lf 860280996711710732) (lf 14832803989) (lf 14832803989)) (node (lf 7986798647) (lf 76969035268104) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161436819) (lf 10940022812) (lf 101162049536048) (lf 14161436819)) (node (lf 101717107957911) (lf 9150368779262130241576) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944788) (lf 6375735332) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445872513900345131228) (lf 101159096745992) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537050976269) (lf 1335392) (lf 990906273405468732) (lf 33537050976269)) (node (lf 1630403) (lf 9150666020136072118318) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 111057050353712) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 990868890009862156) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 945837292588253204) (lf 2483200005)) (node (lf 127005338443943) (lf 8855401004873196158992) (lf 127005338443943) (lf 127005338443943)) (node (lf 132505178595473) (lf 129755190755423) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986896979) (lf 122608834904134) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 3506559) (lf 7453250308979743342630) (lf 5301723143)) (node (lf 11142328842871013425166) (lf 1135043453861691416) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16577650887) (lf 936825694683004940) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955258445950943288) (lf 882786895388639240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 117108525670533) (lf 819747502097350696) (lf 936857579513495600) (lf 117108525670533)) (node (lf 3825541145) (lf 131952670539816) (lf 3825541145) (lf 3825541145)) (node (lf 12987084341976450695200) (lf 120959097602084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 945863679390810120) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084564) (lf 119857706958938) (lf 891820485338775620) (lf 990879889489084564)) (node (lf 118211393151111) (lf 1080963973644025910) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 882803389875388466) (lf 16846266603) (lf 16846266603)) (node (lf 3522845) (lf 8117504218126684389388) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 1062940778772611108) (lf 13355835527)) (node (lf 22542605918217) (lf 819747494782369816) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092925651) (lf 105015708942344) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867109) (lf 945870277333106768) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 26939175854089) (lf 107212048171024) (lf 9002893904764476096550) (lf 26939175854089)) (node (lf 7583703057) (lf 6863008536317934354460) (lf 7583703057) (lf 7583703057)) (node (lf 121510733439179) (lf 1004396185324437524) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 108856349065224) (lf 8255135803) (lf 8255135803))) (node (node (lf 13745439023113) (lf 927848737299611694) (lf 1099008059235991600) (lf 13745439023113)) (node (lf 11585104750433446281242) (lf 9298239969427482083368) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892547) (lf 122606687060006) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 114356189265928) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 9663873040) (lf 9002947967751213940810) (lf 1564833)) (node (lf 7046995977) (lf 9298239979323086733370) (lf 7046995977) (lf 7046995977)) (node (lf 139104396091627) (lf 101162049855544) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424553) (lf 936830091722522644) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5033287691) (lf 3244397) (lf 111055640952868) (lf 5033287691)) (node (lf 57728185999369) (lf 1080963973643681816) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158293) (lf 120952655151112) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980582645) (lf 120953259155548) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 548888) (lf 93465468076074) (lf 1204243)) (node (lf 16443138197) (lf 131951865233436) (lf 16443138197) (lf 16443138197)) (node (lf 53332555816989) (lf 1004417076045676564) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492541) (lf 990885382684229640) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537361555) (lf 1116999922186387510) (lf 8117450199120411656248) (lf 10537361555)) (node (lf 1564859) (lf 117659421818926) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 105014769352746) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 8117234002149041668108) (lf 3227907) (lf 3227907))) (node (node (lf 6509830173) (lf 6862945479326081286160) (lf 9003002014245277368400) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 138553095848026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319)) (node (lf 3522871) (lf 81370840170516) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 882786895388966932) (lf 90119)) (node (lf 6509830161) (lf 9150341744470226436112) (lf 9003002015344788996178) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 138554572243056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 936856481008582724) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 3482023) (lf 891820483057057828) (lf 11476770955)) (node (lf 12349415590) (lf 981886979388424216) (lf 12349415590) (lf 12349415590)) (node (lf 14832804051) (lf 129755190755336) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 1099000919389798492) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422773267) (lf 131952334995480) (lf 891806191687614506) (lf 3422773267)) (node (lf 16376021140) (lf 9298113862040845713436) (lf 16376021140) (lf 16376021140)) (node (lf 53332555767837) (lf 105013293416468) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 107756703318024) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 102265520914490) (lf 936856480001851452) (lf 14698111123)) (node (lf 8657543217) (lf 138550143057966) (lf 8657543217) (lf 8657543217)) (node (lf 134156258156740) (lf 945860936517435434) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326211) (lf 76969840771084) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3293511) (lf 9002902902068126203924) (lf 1335443)) (node (lf 1368103) (lf 9297996761853464100880) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1117012562409160794) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 909835982755938374) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10537246859) (lf 3375485) (lf 990907372917112868) (lf 10537246859)) (node (lf 1933482) (lf 1080980466318344216) (lf 1933482) (lf 1933482)) (node (lf 121510330671253) (lf 801717705861644300) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 909804095508938760) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 981870486713819164) (lf 6979813424) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 9150404808059149271080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297895580) (lf 107758515421220) (lf 138553297895580) (lf 138553297895580)) (node (lf 1153060609204256988) (lf 1098979471933243400) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736280084) (lf 16644595832) (lf 115455700910140) (lf 85837127663781805736280084)) (node (lf 125358554259650) (lf 116560447045686) (lf 125358554259650) (lf 125358554259650)) (node (lf 8121098345) (lf 115455096930352) (lf 8121098345) (lf 8121098345)) (node (lf 3277077) (lf 882782497342455820) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 9003001981259928535060) (lf 13221666949)) (node (lf 127005875364007) (lf 9298239956233342550032) (lf 127005875364007) (lf 127005875364007)) (node (lf 131955422773392) (lf 81370235961352) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846332147) (lf 936859779543466058) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 107212047581200) (lf 936839987327270950) (lf 11745239183)) (node (lf 1071961176664260750) (lf 8855193845887406506012) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711868629) (lf 1004423672578670604) (lf 16711868629) (lf 16711868629)) (node (lf 16712130805) (lf 990873288056143880) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691192343) (lf 927848736896958504) (lf 114356189265968) (lf 3691192343)) (node (lf 12416639145) (lf 9298086847040151207976) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 14966128676) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 936857579513495560) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 131952334995552) (lf 990899677141106756) (lf 778273)) (node (lf 1035941177349128326) (lf 117660227125306) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 945860937054306354) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 8707809035685718540300) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1677795335) (lf 3473761) (lf 114354578391076) (lf 1677795335)) (node (lf 57728185999399) (lf 1134999473395925016) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056162730178) (lf 108864469516296) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316500) (lf 1062963868517261392) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82209907356971112272592904) (lf 1134996725959720976) (lf 9002920926362240368678) (lf 82209907356971112272592904)) (node (lf 11289920815357025861650) (lf 9150404801462079504412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 122605479100436) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 129749620129800) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 1116999921649516590) (lf 9002947954557074407474) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 8855256906177794457646) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 909832139229970470) (lf 1990819) (lf 1990819)) (node (lf 1056889) (lf 120953259130888) (lf 1056889) (lf 1056889))) (node (node (lf 1826971) (lf 1134986279256260624) (lf 8707854105766852788298) (lf 1826971)) (node (lf 12175328519692063694914) (lf 138552290541646) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 122608834625596) (lf 16980517101) (lf 16980517101)) (node (lf 3326251) (lf 747678905225494548) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 945837291111677972) (lf 1106053)) (node (lf 303139) (lf 7895990169053459496976) (lf 9003074078436385194076) (lf 303139)) (node (lf 114912858300559) (lf 981897974907617358) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 990899682979577924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 3228021) (lf 107759119400996) (lf 13624369291)) (node (lf 10994520702000933650442) (lf 13825064984) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510330785989) (lf 134155384815624) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 134153237332072) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 138549404860440) (lf 8707854088174666743850) (lf 10403094675)) (node (lf 30239992635415) (lf 9150666010240467468316) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839366271999406669852) (lf 1062930883168428052) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245805) (lf 115454224236552) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 1116994973108994106) (lf 1098986069003108412) (lf 8043618171440365453450)) (node (lf 1441222253261226016) (lf 954858784957300782) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7047274567) (lf 105015708942384) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 990868890009763852) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3293515) (lf 9002920916466635718676) (lf 872488965)) (node (lf 56628003266567) (lf 119856431841296) (lf 56628003266567) (lf 56628003266567)) (node (lf 62128917192783) (lf 1135043453861691488) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837136) (lf 945864779774967878) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537246853) (lf 3506557) (lf 1062970465587003428) (lf 10537246853)) (node (lf 1433647) (lf 1117012562409111576) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 882782499154460684) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 76972793364488) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981044251920580612) (lf 107212853477404) (lf 909834881834975280) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 8855274917277769089064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 122608834625572) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 115454224334856) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 113262784675918) (lf 1062970465587003452) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 136351656640566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 12818645040) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424537) (lf 1098955282677465100) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 91262686642212) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 954848888546885656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 63228026216531) (lf 14965571592) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 1004423676739420234) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 7453286337776762372134) (lf 11745222791)) (node (lf 62125695688745) (lf 6862972507520915324956) (lf 62125695688745) (lf 62125695688745)) (node (lf 16644751572) (lf 1062954524816015372) (lf 16644751572) (lf 16644751572)) (node (lf 141303956283577) (lf 91262015537160) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838921751) (lf 107213658783784) (lf 1062964968028782640) (lf 5838921751)) (node (lf 136351858475176) (lf 8855392010868080934952) (lf 136351858475176) (lf 136351858475176)) (node (lf 106994141370981130044981282) (lf 860280998456541222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 1098987168514752520) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 1117024659922944112) (lf 8117477228414757322822) (lf 188431)) (node (lf 7047012421) (lf 138550948364346) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930667) (lf 122607492726834) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260709) (lf 9003001976861882023948) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2751668233) (lf 3162467) (lf 129749620228132) (lf 2751668233)) (node (lf 57727649128485) (lf 95663954444312) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929206034056095482002) (lf 111057050353672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 115461539561554) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114909770817677) (lf 95660598911000) (lf 9002956955159259398182) (lf 114909770817677)) (node (lf 12550824083) (lf 8855274910680699322396) (lf 12550824083) (lf 12550824083)) (node (lf 8191345281055680184474) (lf 891817739512496148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 91263491948552) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 13087719478) (lf 9003074055346641010738) (lf 1269787)) (node (lf 1126004372998013082) (lf 7822257252446690033710) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 990896932522786854) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 134148204068872) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 85771570872336) (lf 9003074068540780544074) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 136353669906516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 120959097602108) (lf 7584211023) (lf 7584211023)) (node (lf 3227955) (lf 8117333085738890510356) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1098959680723976212) (lf 1597573)) (node (lf 1368227) (lf 9297942718657935556624) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 981901273442500692) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 107759119622212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 945866977925742628) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 786456) (lf 12550791339) (lf 12550791339)) (node (lf 134704470319253) (lf 105012755988492) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147447) (lf 666609712007053320) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 1098976173398310960) (lf 14161207443)) (node (lf 11437512781245968695318) (lf 95668786282536) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510733455517) (lf 122606686879780) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 134148203610120) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237069845) (lf 14228414548) (lf 990902974870536252) (lf 51129237069845)) (node (lf 614467) (lf 1080959575597514798) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 107758515421232) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 747674510937079820) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 8707800032884510294036) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 138548129792016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223377) (lf 107764958093380) (lf 6510223377) (lf 6510223377)) (node (lf 8255348851) (lf 1004423676470984774) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301739535) (lf 3408255) (lf 1099008059235991588) (lf 5301739535)) (node (lf 61026049810471) (lf 138546787385368) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134471) (lf 1004411577950584844) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 765693303332175880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117108525670547) (lf 1134996726765027356) (lf 107759119401008) (lf 117108525670547)) (node (lf 8120639543) (lf 116559507521576) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 114355585286180) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 134148203708424) (lf 974943) (lf 974943))) (node (node (lf 121506572181645) (lf 116554675683395) (lf 1099008059235991612) (lf 121506572181645)) (node (lf 56630687883271) (lf 9298113876334496874550) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960491) (lf 134153237332016) (lf 7449960491) (lf 7449960491)) (node (lf 3391773) (lf 891789699013197836) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3178845) (lf 936839987327189028) (lf 4765048839)) (node (lf 1384489) (lf 1116978477548142616) (lf 1384489) (lf 1384489)) (node (lf 102158438020455122562727954) (lf 12818186248) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 1062960575552520266) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 963859940119330832) (lf 7305793449980110340134) (lf 1187857)) (node (lf 3288670225) (lf 8855220867485170778140) (lf 3288670225) (lf 3288670225)) (node (lf 51133398278219) (lf 860278798225293332) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 101158828146696) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1134999476013858856) (lf 1098999263142838320) (lf 14429642887)) (node (lf 67623924949035) (lf 1116985074618466344) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 860288695038050342) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 1098989367538040840) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 783705503086870544) (lf 1098987168515031110) (lf 1319067)) (node (lf 7047012361) (lf 1080966172667281466) (lf 7047012361) (lf 7047012361)) (node (lf 1639378441600868458) (lf 1004411580903374904) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211559) (lf 81367887282196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885787659) (lf 3342691) (lf 990893079265738788) (lf 2885787659)) (node (lf 31339370061833) (lf 12214255640) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995624981) (lf 115455096930312) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662549) (lf 1062964968028889170) (lf 16443662549) (lf 16443662549))) (node (node (lf 936836693155233932) (lf 102265520603160) (lf 1062940778773151782) (lf 936836693155233932)) (node (lf 8929061901273685835922) (lf 117658213859356) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 909808494965243924) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 1062940778772611080) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107127819) (lf 107214598307894) (lf 101162049568824) (lf 6107127819)) (node (lf 68723570860061) (lf 9297996778346138517550) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 1062954526560845862) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 666609714691473420) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 9297861653864642740240) (lf 9002956978249003581520) (lf 2214830105)) (node (lf 981897982089117834) (lf 131955757547606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 129749620613180) (lf 7449731119) (lf 7449731119)) (node (lf 3359031) (lf 936830091722620948) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 882786897804951572) (lf 1597575)) (node (lf 1315106069458231330) (lf 9150404794865009737744) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8191291231262545068174) (lf 981902372954128470) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 1062972120760156228) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1206980094170578948) (lf 3506553) (lf 990906273405468708) (lf 1206980094170578948)) (node (lf 15772115115) (lf 113256140750872) (lf 15772115115) (lf 15772115115)) (node (lf 16443416773) (lf 765688908842614796) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 828739301008310280) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 107756703416368) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 9297942731852075089960) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510666338460) (lf 105015306240036) (lf 121510666338460) (lf 121510666338460)) (node (lf 1153060609606975724) (lf 882806686598234120) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129237020685) (lf 1597536) (lf 114356189265980) (lf 51129237020685)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 1108016365720617126) (lf 122609103093808) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490065) (lf 1098955282677366796) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3293523) (lf 8707809040083765051412) (lf 4630683653)) (node (lf 100616656707719) (lf 981863890047156240) (lf 100616656707719) (lf 100616656707719)) (node (lf 16107839694) (lf 105012755791880) (lf 16107839694) (lf 16107839694)) (node (lf 7986896947) (lf 1062958376529264710) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 3539327) (lf 801731996492890150) (lf 5301985295)) (node (lf 96218744414351) (lf 6420223628153316507676) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430036119) (lf 945860934504169484) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 891794094777597960) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14295474325) (lf 878301994170105896) (lf 108858631045168) (lf 14295474325)) (node (lf 8120639529) (lf 136350717116456) (lf 8120639529) (lf 8120639529)) (node (lf 106390194929471084095471648) (lf 120952655151140) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 990899676335603720) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084556) (lf 119859854442586) (lf 9002902928456405270596) (lf 990879889489084556)) (node (lf 127007486173319) (lf 1135007169977778230) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726091) (lf 1004410480989077554) (lf 15906726091) (lf 15906726091)) (node (lf 3359007) (lf 936825695286984716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 101158828245028) (lf 11208417415)) (node (lf 57727112241189) (lf 11274616856) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211795902611) (lf 12818284552) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 990906273606893648) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 1080953530431176720) (lf 891803992664358950) (lf 26939175837705)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 105013292957716) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 111055640756232) (lf 16980599027) (lf 16980599027))) (node (node (lf 18143619751945) (lf 963877534318641198) (lf 9002893911361545863218) (lf 18143619751945)) (node (lf 11585104750433446215706) (lf 9298275998224501112872) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892515) (lf 882810541465698342) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 1098992666072973320) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 927820693310210064) (lf 8117513259410799607882) (lf 1826977)) (node (lf 7047094281) (lf 9298276008120105762874) (lf 7047094281) (lf 7047094281)) (node (lf 16175177963) (lf 122607895380024) (lf 16175177963) (lf 16175177963)) (node (lf 3162411) (lf 945837291111481364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2885902347) (lf 3260781) (lf 114354578489380) (lf 2885902347)) (node (lf 89464347826477860678582280) (lf 1116992771199516696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 64327672045637) (lf 122610311200776) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 122610311299164) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1812111379) (lf 1597464) (lf 801734196187250730) (lf 1812111379)) (node (lf 16443187349) (lf 136349911810076) (lf 16443187349) (lf 16443187349)) (node (lf 68725718605909) (lf 945837291984273428) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 93465468026888) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 882806689014251576) (lf 10537361547)) (node (lf 1564855) (lf 119858445107246) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 93464864096298) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 666609717644263436) (lf 3260675) (lf 3260675))) (node (node (lf 2214797329) (lf 92368640737296) (lf 1098992666073170000) (lf 2214797329)) (node (lf 1695823) (lf 16107044960) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287)) (node (lf 3277113) (lf 1062930883168043028) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p29975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c1fe43f7873e0fda1fac39f07e9107e29b841e883b14dc20e44238a6e108a194c37f06510cb61bf832c865f0dfc19744678742119a1b8c37d06e10dae1be836a86d30df41b44253842e094a127c217049d095610b825488df0e842374469874211a2126c21704990f261ce83c8898b14d4262432786fe0c9a195c37f065548ae065922a85ef086c17b42a184320a821e5c39d07950f1e1ce83c687870e741e143c5873a0f121fcc39f07f10fee1cf83fa88db0e8423644f58a6613d2278c53309e113be29984ee89e714cc2795227873e489a977c39d25dd4b4e1d092d2a4cb0dfc93243ad808e0eb2980c5ff0c614bfe0b392fd90ca1ebe44e87ae8fbb22743ee52fb8ff6212643588488ff322743fc52f98bfe18aa86ec29706d13fa67f490dca5ef1ea444952f58b361b521d7c583075d4bce2ee85e30ad14bc60c58632a5df018c2ce83caa5d7086c37286df05ed4a4606780cb00554366295876d0a793e767fd9125033a3e727f5c76d0a0e049c970929125d511ae1d0846a9fd33fa47f5848521b13fa623e84791fd14bb61c080c724894bae0fd837325d305c40d347bd902e1ef296cc20925b14b9e372836a8a8314ac2a052e58bf617e42b452e390ca226e44e889aa5c314ac0fe85070a794b7e19f8341066e297253fc0ad038111ae32a846a94cb29fc53252dd82fe029c0dc50ef8ee2179c38f50dd9fda43bc23d90dca5b744ec800847b22a111ae08e846aa5b314ac3b6853d25060e321b6c37d06d91f9e2da80770a9e0a4c43b88090fcd29fe19e8335164d299653f833314c94b5e089846ca5ab14d426652d38a6614d423352d18b36165c3ab52cf852e0daa172c21505c94b361d0811308d54b2e23d91a4a5931b941b652c795fe0dcc5e6527b8ee249ea962c3a108d54b0e19e88fea39b1dbc94791cd0ad216ec38f52c1816a0af21b7c37d06dd4afe1be86e506dd4af610580ad01ed0b261c082c8a577084c03b828ea5730b1495bc6070c0615a295ac21300ee0a52959c7df0f1d4ac65fd8c0709f62ffa3c2c3970b721e1495652af86fa191c325836aa55b084c0408294a45b15dc1d2482190be208279fc103007a11f492c9253025d1ea642f87a88f5720243d547e99ec23dac23c8f3e8fc315642ad86f08fb3154c2aa86f08f3b1674916414b8876081c3b4852b0be202d41a8886110ce22d444387bf0fd222cc3ce888525560af407480eb0c3e18841468591009e01dc01785b50ada0a543f287e110be225c3c188710fb200342a7823702961a640ea873902de1b5c1b752ab8be20b5405a82baa5531d841c552a78a561da421d853e8e4f02b4053872700b600aa952c575006649a2951c5750e021762950c5790b6a084c03b822505264a7e3ef87c8a39b4a3c3b787568fd7020414940fb91461faa07ac0fb03b603d2079c0c901e54246848857d0af24732848d0910aea424a94ec5690cda17aa40dc11d08dd1e363c6881aa5370c6c916529981120fda94bc18302fe0fda94ac53502a600ac0be81f2a52722d43f4529190c61ede45587b6a51f1b8436f8568a51b031c07c4251842e0942945c08907f148b610b922c859f17c41678620884314dc0698420a51302241fd5287818e03d2942c52b04124a0429f9283902621a64358868a50308241c7527f8dba05e41ae527d86fa1bb493dc5f90ead0eae299837d0dde1d5a0e1c047075507060e081d7038549e624281010261088e2b98222914b1f2c3c6c8a50f1949de2ff862ea4eb21f43e6527384ea0882938c6ff0bb149be1378220a4db1bfc2418668844b083c01c8224a4d716cc2ea5269841e089243ec89710f9499e3808668a4cb1ac40ac832a905320a44518818a4c7183422152619052228c3e4525f804a00441d5525d8af600fc24283a4a4b711f40818130a4b315f41125257873218e40818456a4ab04c4929c7cf0f4f220c3d346638de6178433186350ad149460cf80a0a49f052434a924d82d6492e36192498f6221ac44f524783b60764164874d065949162ff82c8a487051c34b83190d8648fe3fb88b5113118ce37184f08bb70e7c91f45d78bb615142eb462d8c5a1cfc31952418b66176291fc5cb01220fe290cc6ed06d521e6087810d03e510863048420858f0e04163483d8a6e18242124727835606c405381f3021a20f2392c7250e761c9a41ec217016200ac0d581b1243120be29b8420904f217c4134825914620a23bcc779104900160028003105d0eb61cd83ac8fbf228c3ef47818f0220f23bdc77b10f120be1a9863b05cd1fc63c087f08fdb0e6c25083a88faf1f5c45287ec8f0b0fac3c287e48953176441488a310f50eb62c284a907590b0e1c082c28f0b1e14417523d87360eb23eac8a30fa948ee1cd83aaa4731fbc91bc8970fc148d64339233910e1e720a9c15302ae00aa918c15502a200aa917c6e3030613c2916c06304a5229e40088b5114d48ae3a1873f05320b1a914c1d903c206fa913c17f03060fea912c217003e157412a522383b6078c0df4221841e0882465c8cb12c60b444705221a442185c3099126a44344a430c91b2a43b487490fc43508562f8a90ecbff086e28ca465c2d305ba232a90dc05b2433017c0f94a1585a60b7450a5217808a0eba90ad215242e00bc0198f72a42f485475a80391d2d48560188037007a3a62909c2090715) (ReplayFast.packedGroup 6 0x1414101927ba60e49ec38553cd816e02d45c5529d8ebe4a729e5d29105914f261d0839f09dd072e2f681caa6df034c1644835a6de20d29e3c1e3105d4f163de81a8a4db013c2c8926ca7870a6416353c190021e241ae814505be0caa9dfc1e309e54c36069930ca4ef17fc16382a324ed4ef602283aea77749ec98353b983c603e29dbc7af101e0e3a9dac42701e918be2f3862ea63b082498e53b3831a0db29d8c84710c94ebe7ae8ee104be3bc29d6c38d03521eec40953ab816e03a23d0c5ef016e1e829d4c74726854e9e42188610a814a560549294a6f705c49bd417f82fa05fc01553a5844e0a229bdc37726f54e8e0a3816aa74305f409b81bca5fb150497e816ca73f1cf43a28722a73b1e5c440539b8d521d5a203c5f7080d4e663278756857717dc15d538183024e029cbc5c905414e563bb93938f9249a29c8c0b50be21e829c7c2972686078c95f538d82e20dcc0d4538b86f21d841c6538983f24e149a7c377269d4e1e05a82d101d14e16284875f0a7d4e0e14b873b0e7e0dbc0f19342a583219c442923310c24a4c16d80b50be20b3c960826901d5052e16a814aa7030a5c9a1937f8e8e0dba9bec17126f71b6c1af537984121db42a053778ec24dd61c6870d26e7220c406537190de4dbe42384b48c4701ac07541cb8166072c311536d840e01ac9b5c54125fa05aa9b4c045075122c63b588b0a6cf089c142479b8f5e1e6a9b2c17103521edc431853aa6c71f4c4115361a46a15029afc0ab01e94d76989816aa6b748c41965359817e10229abc6ef09e94d562f28568a6a702ac052802aa6a31a7c0a784b4a69f1b6c0b885090ebe07f4295886110c620043db888306be0d740d381a90e1a1c2c53280770b6a18ec08085d510f61f7c07d87c305260b9434e85f50f8d4d3616880b526914d2e02180b0a6930e3499280e8a68f17c416988b0a68b031c9a1c297058d22c6996888b0c3d1ef63de88b0a68305e436e835ea67f05e426d533d851a0aa299dc0c725794a7694e853ea673160c1d35337830613ca99ac59d07914cce0b9850326631b6426d532fa4ea176298ad3150c3d1cae0c686ef09e5188e1af828d058d1876311872b0c394cb60fd9326a6574c84994c81310d21502993c76b07194c963cf8812a647031c16353218eda0e3298fc0c7261d4c763b6838d26374a0c29f5319910a188298bc6e309e5222e40a888aa62b22242a053138f62204a444c86911114c460638297261f17fc163530d8c120b1a15ec5f705794c2e04a85cd05514c263c0881ea59f1b6426c52b9a60e4a76386927b9106218a93cc26920d949c6441870ca4df204c43490d88f7f20843df526d8f061efa92cc1d510e11e86074861f0f42222a928c5fd0845491e2fe8630a4871d7c916c509260d3fce23c8ff2a1bb17fc1624f3f900a21b2532c70b0aea1c320a5c37d0295198e2f486628e4f010c39347e784261f9a45fc581253922f61c092b88a7b1d9429e48bb806e494245cc57524d922de2be9266916b15d493848b38676490a455c37d21b922a6370927a8f0b02043c248a387024b3a44ed2df14c9225e1078f3e91230e4c91647eb8b721faa443c1dd248d21ae01e925890bf15f49344223841e088a429c03f24f1205e2b9926e85c70854171421d841e0872148c21305210a5610982948527084c14943ef872e0fba29fc52b0a7d08de1088236846708441194235842208d2118c21104610fae1cb83ea843f083c10f428f84260a3a173c21505cd0e961c983a488ab0e6422a43b9872a0ee2228c39908a111661cc845888a70e6422944db8a5a136a203c531080d1e6640b8798902b205c40a4805902e20123fec8170ff91e8640b87a083ab21ac0ea47bb90d61eea404c86b10a51e7e435879e8f6321ac3d8400d901200323e9c8090fa51e5e40487968feb20243fa478390be1e0a3cac85f0f2920fe42f883e8f0f221c3c34885910e221241bc887106d211e44e8846910722ac454484f9156213a401c8ab10051f1e45a87c68f1322d43c4484d916a2132421c8b5108520ce45a8832900322d440047f7916a1fda0bdc88302f521de441889090b7220c42d48079106201a3ffc8830ffd216644b88589057225c4154791912e1e423e1c8a30f85030645180c08eef228c3bb4839914620e239cc8bb0e7121d645f873890e722dc39c4871917a1ce2437c8b90e711f1e45987388a9f21cc2a747c590e2153a3e1c86f0a9d1f0643b854e8f7f21d42a741d58f8a07523d9c7c303a91e663e381d48f171f040ea47898f7e07520bdc7b302f503063cc80c080b31e2402c47878f160162006c78700191e0e3c1800c8eff1dfc006477d8efa00323bbc7770019136629684d8896714bc25944b58a5e12d2204c53108110fa61cb83e887db0e5c1f643e7872e0f9a22bc39908ad4c1e295853c8a7714ac29d43af87360eba978c53325e1436610490d8a5cf0df497346338a6618ca90bc39b242d4b261be92c8a5af0e8496b529b8b3a4a6a953c207254d4a063b69280a55b16e49565297873e4a5a94cc39f2531206e32a881aa5130e7c944525d87264972982c57904494a2e1cf928a83870e6c0e1524587024912981c045247548661be9218a45f146491747ed808e1fb2162c38105890b2e1c082ca884b14dc21244ed8a6613b21d4c39b07510e9e1cd83a687fb)) (q (ReplayFast.packedGroup 6 0x3492a44ce150afe350a633c5590bd51296a43889483d712940f58c66a90f1f4c10f548586fa0dfca41c11105ed52060a493f528ff49240b3547b8b7e4a2aa3bc5810e361a32a3acc8b0d76317271cc37d06fe0e04126824f003651fa640c6151b29319e6338e151c723202a31c087054138e6a3a83d11c7137ee03b809a98cf37ec6309475079e319a6fdd47507ae0f746fd4e438ab2095271fc37d070238962e5809105410e56019822283d71294a3a81eb0ad616142c1838106fe1544127825704aa0df42a980190542155400d82f7072a003c1d4946307ae34ac7218e3f093251dc0198e3307f61bfca348e24a8c7350c7478dcb0912128473794631a0d0e566458c8718ce32046258c5518b616d41ca858f041e18ec3e187c9043d30fe007923a83d712940f5837f0702070c981923b074e003c0168471091212641268c81188a30fc6258c7518f6095c1118103033e4952716ca9b066a2eba677c013247932ce50682d3146531b62ac83f883d707ac252947506fa1d540f7837f0702070c981923b074e003c0088013005a122424c9477049a095412b85590ab60a841fd82f728f610946368cef03ba07940dd8e331c5a32cc26b8af899df0ecc1eb8be11cde135c73d41eb874e1294a3a81eb03de07743a88489098a2a4c981806b01e228b2659ccb319de067c719547f8ab60bdaa3ec1030c721152931c57d0441494e29880bf03a9276619b89d89b8704049294d8587fe035c9314cf5907e1f42636ccf51c4a36146368d311b860e54109807700a20404a3c942ea8f733246488cb3194a32e461f8c97193a0e5410a810100a2020411194798f061f42a3bc74b03ca122424c84f0a8eb0dfc1c094738b3a018c12a5471807a0584929546b8b7e4a22a34c57924d249d49205465803202c2a24c0410afe511e1d28823267b1f4c9344d79808e129c1d44d738f921f443e688250f2a21f41f5809b08661752252c4a51ae535de26284c89ad712dc2654d658de6149a6a9c4b70791335e03c946a894b129466b87ed1aa5357e33e84d29aaf102c2ed4d15869a0a0a628c1b70285129625284711a2a35e4242847d1abe35ac6b98d570aaa0ea40098c511aca4b126adc4dd2511355e2528d15289235e26a9cd5f07ba31426a8c079013d353e2c283a69a2b35cc6288d15094a11c41ee94469a2b16146b983dd1abd1296a328d510f9e21dc68a803d0fa21ea409884a51aae35e46a98d771a9e1f3443e8d5b1adf0de42ec4d57a67a19a41bc8d5a9aa751a46b785810e36314468a803d28ca51a46b78d510fa21ea409781310f9203ec0b08d5705f6126c3688d5b1aa61a341b9946f8c6a0b9a252cd1528d235bc2b5857f0afa357c2528d78a8d3519468a803d1aa21f443d49469026135466288d151aa250baa36c8210749519e2c294668ff71fec3d88166a8d71f443ca809e894b12941d354698342356aa33c4a5242d4cf631d933d1aa5519608181011ad651846a954638c7600f493487c901f6040417287cf10ee11f444b86690cce1d6c459546186fa0dfca2fc11d0caa0bdaa2ec5bf0bd54cf61be837f0c6a18e417b811d1ad5359e04a933c9a9f16d46b38d4ea8b721f42e954598f22026aa2bc00100060a5491c82e6a8ab15b4a29c6150ba9359e1be83810b6216cc15080911acd51462da92b48f231e443e65443a8860882929c12f24a6088a6b2c4b707ae3592a27c03d025e494c110544d896e4b32a25c64302161152a24c471090a511e1d38d5ea88b49a4a21c667288321dc3e7543f8c76199a6a8c26d1aa14bee97d84b4a87b192496b543b887a4942a1cc6db0f8d50de3fb880aa6931dac10282dd269150d610c8217058950ce3b9862aa733194c9cc54318db61c329e1c02b25224f0aa17c03d043950b62c29302a8570b1c164829b047a15a2203c0bf080d50a639e874d0c55509e34a8149096922964528220a84b063437784f0a4f71d7c93d5423818603140155325a64a0e3aa10c1710db60d72a0fc76d28394eae10384312755507610384370a81506e34f814f0631506628481a88967052434a84b2a82f1f4c3e05415a27e0f4489b541385be19641835411a2b23db413690b2a81f09c4836540d891a050aa05d40b281a41e4136911ca81b09ec13a905ea8173c0c792826f1dad502643288671136221436187350c351ff62a094050ffa21b2a03d23100560bac1955403891613125dfcc2d156e500c5df53eb86764faaa02c33b028e1a5c18c54038b4e22caa00c5a716bd4ffe36d85ef0f8d4ff60ac84c4a7f713ec52c53f98db24a729fbc20302d54fd634a86bea7d7051c9f541178236045c0f953f388b613429f8ca9d0a1229329f7c425087d4fb60a3814917514fae3b2936b84064daa9f4c18103714f9e0c0836ea7cb1cec31853e380d64e8a557cabd09f62aba9f0c60901a6108a9efc35f267f200c406532184124c8236ec6dd267d4aae95585e727be300421b8a34a7bf02b415652ab980210d460247b5840a4aac3b5929310160e3a3d0d23501d107e63b482070f41058e067824505910376103936101d5036e0b881f901ba069406d80df0f161ebc0b140dd8f721ed43d7878901ba058a9eec04f046d4dbe304936ea7b70b0c0f4832ea7b301ac0b553d78db21c329eac16b0f621fea9e9cc010a122bfa9e8c151064d20de41b8866a79f) (ReplayFast.packedGroup 6 0x1f3c3e687df01f6201c43e87f51b06322c2d88d950ba6185470a47f5820207ac1a985b505220a54173837b05c6174c15b82b500fe18fc320876b03360c3c92c417b86020c1c0bd8dcb07ba316a0bdc0410afe49a43e6887d0f9203ec3ef94490fea05ec66d92df191634342d88cdf28a6341a0bdc35302f60a44147854d1143002c173417b914207aa083c35304021d841c78813101607543e3810700fe1b640bd47f5808215fc93487cd10fa1f3c40387d10f521f2407d87df066207ac1be810108f6120462a835305c64ab4173830f0a9a18d4148829505620ad403f87f5187230f437e812904020e3c40788130f5e07540b583dd187504a61bc8128987b0dec0938a8c98731bcc2ec47f598721b443fa868c9873154c2c08e811cae356c73a47f586621bcc1bd812703361fd461c871b18793156020857f24d21f3443e8c55191616c42a9856118a24b7c74483dd190d31462ec86f318a1315662a8d8898a31b4434648a18562337a447c041288d1fce40a88a080f7153c6928c97291a348c6908d1f00f6334c17f8d4d0af618ec62887f31a324b7c6458d490b62223a63ac87710fd1fce69082ff1a9a31442bd80431a461d2c1be874306a61fcc07e810b1a7231d4a0681b7027e1c845e94c7586fa1c0c69e81b709260de457547f386a618ec17387f30fde03ec41f9237111a31d2628c04308e2314263ac6690e021c0c6a48d3d255a34c4a3584d509ba115c69c407b9a42347c0ee81e502420c1c03d81bd0da22dbe24d84d280f7348403d847115171b4426947f583d60df418781d510262a2c3b3838e80f7040469181eb06fa0e0463a8d1906a601ec3218d391a360ac45b78acf0922068469e422d8b9a0a9a03dcd23020231d468c8353007e0e4c0f5821106fa0dfc1c082e70fe61fbc3fa87a9246e01ec09892ad1a7206846988d3d09ba1244a359289174a2dbc6a485b1045a15dc3e04c75a5be322c6a485b10aee31d203dcd231046210422b807b249e22446a4524f89aa1c6ca358d3d09ae34c203dc1eb06fa0e044488d4925be346468d835305622ddc1bc8ace801b084403d805300193a3e089814298a311e423f8d391a7a044c6284e6f86fa0dfc6b7cadf06e62e8a695c4d708ad29760b08a5c986b08cc2a582e48a9f30d42a78d4d05f652a263ac03f074a208c40e87ab10fa35bc098454f986a31d464b94611a723494927948519a6153c68c92df1a4635249338e8f1125153e61a94611a7218e463a8c971a4a11e4927948519a60df41bf82f701fa006c2a78669007e34ac7378d4928d6135422b88410f5604c41bc8d229cdf30d4a308d3918ea325c692924f290a334c1be837f05ee03f400d854f24ce348a695cd3908f218e42a786690e96079427a8d2b0de600fc3d387810262115c0c885030a4634f2695c81f24b9153e23c8639072607ac108888d10ee1f7c41c845508ae12b426a854f251234c473787ea8a9f07ac10885b10ab2153c1e485931a55493ea308d3908f218e42b08c8b1a32493c6a49493295a19a4446883908ae13549448d31010216e4a3654ada8c234e423c8561191634640f5837d0702346c1588d230e0634f4a5680811a6251ac1ba837916de145c56754ad83d60ac41c1837506f2348414782f90fca334c3d4803f026152ae1be838106ea2db2a49d49319a60be4a54cd21291b348c1c18d1aa8db1f7c6458d1903d639bc149524f8ac2322c68c85b528c234e423c86391a46223e3808669111e21f49514e6f8562346a6ecc2b11b2132063ea823498eb30d469285711a8530d6a448c34988b004c01080b0986b31d46228d07186a52346229461190211ec7374c8183d601046404c35a91a31d46228c351bb13a3e410925c9bb3341c02094611d1e376423d946c9d1f0104a3082fb187639bc747924f044130d60f5825919be07ac12c8c351b6e0bec6c74c3583d60964020946124d2369461a924ea91b311470a547584b23652927c63908fa040c1cc81eb04221f243e887cf10721ea443b845508ae496c09786670cd21a540a486d90a0605cc0fb875b0d86493c44f804f101207543bb807d09b5499e23e863924cd31d662282f918ea374c6ca83831bc131d617c81eb008231d444a87d30442096412d8d8e98eb332417c948502220bf4a308c751d1e37c431a86690e0651d41c18ddaa8eb010ca468da899170df41c094629903096ca364c75808611c463a8471008611e423f8c511cd131d673c847318a23a12622d46103d6097c6408041188a0bf4a42863505f2088c3e7887707ba31d4645947508f2199a62fc6bb0ccd31166408c5f07ba311262fcc81008207ac12f82230fa2208492e8c5e98ab0f7462a4c5f87ba322c17d8c5d18be0e0c62b4c8183d6097c10f8c610f921f5465681eb0b22097c02782351902386c96f8d83294f0ac46ca52df86fa0e042e09462990307ac12f85910f961dec3e7887725be32042d752df83d6089c1bf94a71c420bec14392df1ba5529ea308e090d7618e46e982f91bc233a423e88b6a94b135c1f654a38ab60952a50c21f293f49d42ea545786a6515a65ccc9d1c7e32e2a4ec6150b5d526e32492c4a933127c91e54978e0a51a2a4ac5610541524e08081031a3e518469c54918d6a199aa47c04128db0884a3687d0a91b06dc24e8142a9170ab415285c105415226a4485730ae2))) (q (q (ReplayFast.packedGroup 6 0x16405d81031d6a3b0442f87c9104a0ed4084c4991d8d02ee6f48e0f00b218e42388047005a003c05d8eb51d82083c2be8079272615642d8839910721f0c3bb8455095a0edc6f540bb9c1e37a405d822f06ba31441ae857d017608bc02c85b10c7211c4016839910821f0422a81090b1e0edc43587c90eee01e47aa4109801e156425683c900b211c40168f45249e04221aec0590b6218e476f835d107620ac3d283b580f252921aec47108ae135c3d2422f841e084c77385c11da102ee02c8471005a02ec107822e817715d42d8863907320d7405d87c286bb00b402c84710f9221ac117cedf029b493c3d240bb805a01642ac863908e2003c1cc883908aa12b41e480bb0eee0edc7a28df5021312647a440bb80f20ed47a240598b6218e42388047005a003c1cc85bf0b961ce416f81091d6a3b9c76881030aea084c03b8ca50fca4ad414980bb00b21f0a05dc87b0f6501661cc88390eee115c22a814d017608bc1db927f10060162084c73905be00b402384710b9616fc2d886390732083c2be869b24d2040c08487c90f9e311c7658eb70fbe1f0c43b88b725424ad433486670bea1b6c3ad869310e6200c1ae4739808e1df434d810b02063ae234dc4710afa003c01686390b7e172c93487cf10ee199c334875b0f9a21f410785b107321f243e188390ab2115c22a852d095a1b641e4883f116a1a6c24c8efc8d371a6c107807725421ddc2fa814d017608bc1db87870e7120fe7808f4d00ee0edc3bb477d801e00b402384710b9616fc2d88639189a3ad47738ed11daa040c2ba821300ee3ba41aa87e505261df443e87b3916a1e9624c8ee28efb040c31c839910761e943e2877d08aa496c0a680bb045e0edc0cc87b28fcb15642d883990fca48dc41f87830f8a115425683b71ce93ba6173923928a139d61e48edc9c1f00b40238ecd02063ba46f484711c1e3dc473a8e089c1f383c7ab8ee9008e3b340818de908e200b400885bf07f61354929883908ae151c6e58f36a4a737a40238ecd020600b43d184711cea04c2707c0471d9a37a4238802d1c1e493e03c8103033e135c09887a3104a20e41f68e898a9a115a73ac19f1c1f12647b54d7380f216cc6b9479382621e9c3c94def9bde04c23d9c7870f65382692a93049beb11f431c8103033e135c92d8def88ae20e43d14deb87923afa6f4cd4d074d37960ce925a9bb31b8c2764dcb833a49549344d858b7e0fe26c0c5cb07f535360228583055934e61a684d29a47183422445d58b6632a46908d850ba9348603c809a9a3f134c66d87730ead34661ef90389a1b14740c185269a0f14742938ce5830613d266dc4d30d4a132a669c2750729330e1eb9026997f1bfc2864ca980f216cc1f54ca5a4ce067444987a924b5327618d8252992316449ee4c8787be480262dd37d0ec24cfc1c54c55841e2104628c7d310d530f64208c398f5604ba61ac6870e3d30ce35893fc96eb154c2a8840b078e201e00c83f8895301e42d984a907d51fd601c80331d451fbe14e818906d11be608582e70df249a23ebc03d06a6040414a87e30fbe1fc43e482e70a8e49a22a2d30907490a4612c822080ff01ec148854500fd1bf63b3838b0fe61afa2a2c57f008211c4a23429180fe01ec2a78cad1b7607ac67486fd020200f46f087d724d215142a385791c364b7c6c18353285e0b9c11487ef246e0a423ebcde11b7633a4080803d08e21f443d481310342383c24d83068dfb07aca3a8101007a1bf47108de1043a040423887c90fa203ec3d482e50262190c0d08e090922383a37ec57d0c76088417286f981f61f22119c6f90f9208842a3854305ca1f5c11946f98faa03ec61a463f80420a821bdd32f04410b8e0fd93ac820f042c083422b8afe010493441078c86115a03fc07b0a9e01fc6f08ca9008215fc08387d110420b8c6fa889105c637d4020857f19ca041c3e6887d08f612146f68df90c9208ac6c08c8b0b62154c6288300845733942428df908f637b432482e31bea01042bf81070f9a21f43e487df03d608442da85d90de60c04368868d0aa608ac6f48dd90fd50d16929887085c701042bf81070f924b7c6c087d50fbe07ac1088df104be16446c882b10fd608d46f48057011216fc6f283f908160f646f5422b88f612046f68d5b1bdd041e0f5822104b2364203fc07b0a9e041c6568ca5192201042bf810124d21f243e887cf0f9a03ec3d4880710fa0c04183834505ce18d403f8ccf0da21604a3b868d19861bcc0d0837a80ff03ec08082e70c6a153417187df072630cc0f5821106fa0e0403f8c9d197249042ea86f30da21a342a982a1199201cc2d3877704562dd21a2c10106a632e41b9813108f6120465f8cc30c921b44a3b8ccf06ea49020bdc0730541041e03d854f02f6041a094c30d0689041e674803d1b7630dc0f58301060e30e461e8e1b0af249a43e487d10f9e1f343e587df01f61ea443e877b00fe360c64585530ac2365434682590d6a38542c8949c80ff201c198810103d60d4c2da87f505ce0b8c14882950dfa1be431f830f05620adc15a807f10e204a40ea81f7020d30f696f85811b060d4c6ca810103d60df41c08259056250bc58a87c9069a03eca37868c987333a40f5837d03ba07941c086f31872386c96f871b1b06383c0de83530342529c5674c39807a30dc2bc92690f92) (ReplayFast.packedGroup 6 0x1284709856f08e23bf2543c53509a1249e01d84a11c250ebe02383ae90ab35c49778e3690a7214c09545018a66140442a48899112187a42ac50717f1214e00684a31a0a33e403c8cd5007208943e88795013e068c67342258ae60892083c4d7020d00360068851825614d434184d0900b14cc29b929880b318e4652925a801b003470c8059104639fc09584891ce607c473285330a6e4a6472a84d71009208e0228499075e3ad20f8c7530e8214dc22081f1087d2016299853717c210a45fc4059801a386402c8e55150e126473f8ccd03be079c2508d0b0376067c29a853715e62bdc65b83b31c7901666668c85005e003470c844d1d2601640ef81e70a660e5c03c88051cfe04ac24484a11ce6342c0dd863909ae040c0cf892708ae019c3bfc7810efd20160068e190a6a1264265444d88e204ae29a84ca801b3a4c00684710255003600680411a8d065e36a84d0801b3a4c2bd83a5103e21dc00686390cce3a4c00681970242112c1d186b525aa1134255477da5c61b0a226c6390af60e9440f887710461eac299925b080b19a41dbc1910809065e749800d0c72065c2bd83a5103e21dc685844d0d6a19a41db8f451cfd1136749800d0c72065c2bd83a5103e21dc33083b71a161bcc73f8533093a14721dbc4d70dfe113472a400d832e3a4c2bd83a5103e21dc40c80fb1046016429a85290a6639cc1d0881b1b9e003475c8d0a801b18ec3d5857b0726214c08086690cce07dc0b983b705ce0b9428184d906ee051c42888550ff220143cc9405001a4df20cbce930af60e9440f887710461eac40c80fb0726016429a85331e0239cc1d0881b1b9e085431d877d1cfe3ae468588530202199c0fb819705ca3d3428486689e9b14d429485330a6e307c607814f096602e4423878a8efb3a4c40f887710461eac2bd8f4d0de6121c29a85330742206c6e7877d0a42342c0c888529e9b3a4c29a85330742206c6e78f498c7619a27a2c49d25a93c06749857b1dfb0e9431c8ee9903e21dc76ac53511593b462d9883b0f0220ac40f83ed0002224275cc48d0ef93ade02787768257121423c812b1a153ad63a487410a661c7c28e4e8d8b66135c1f34e75891214cc29a8e0f88d24b4c677c55519dd37ce36892d49bd7160c9814c3983be079c29981b90a3d2ac62c1889389320e9a258cc39104512be29985370122172c1fe444d8d363a32202c6f30a45100e25884af080a100c92c412b8efa39ca02cc53300b211343798523032214742388535093a1264243849b1a1638647398e93007e15ec081863902561ea444988ada9221342226c44d115a01643a48741153a22d624d871e889b22b402c88b50e921d04299851d152a2a442268e7325a6192438f4a878a6614dc1fb83f50022154c91e40bd885e2a6205cc0b9017a1dda456c8ad00b214cc5438ab10e363a4c3f6849d1c321df455184791ce52a1e4568059093a22d43be8a91089a39ca456ca9d1a16016438d8e93115a2a1c9de8e19090a2a42543c4711d26016454384991c312a1e29a8533007e15ec92e8823103e1eac43b812f0cd203f4081863508de39ca456cdf31a16077c0f38ccd0372067452641ed85ba22b202ccdeb1cfe14cc543805903da077c0f382ff037937d69b987089bd737ac6858e931cfe14cc5438059027e1df46f98e730e0611d45544deb9cfe14cc543805903be079c09081bc9bbf1ad42684d738a6a14cc39c4cb78a6a14cc29b83c3078a156400c83fc950f1d243a08a870e41329697b8668955f04fc0de41ed8e8207b455787490e41326e195832d05da31461208568955f39fc5578a97156f13ec54e4aaf8a662a520f6ce7f0a6607b4543805980b22abc556850915612abe27e8503156d2a1e29a8a818d122a1a0f6cddf1cfe1d240f6853503be079c3a78df3037a04fc17e832b06da2a04543c67d09992a062998a81150e0dd45584a818a662a0455b8a7b09fe0cdc552868315692a0627d84f915022aa419b8683155d0aee05f82ba94a31ce425548b58a6a2a4a0f8c62b03e2077c2c188afa60603c2456c76b0bde081421987e58fca0e3a41fc8890c411f9698c88108f670f141e187a5801e154491d477d8a6a14cc3be47878c924b4a3bec11308d11ce61d0881a8e1b32dc9778c9a8d3714cc29b86418b7e0fd22fac69502921d9c1a0838f101e1ebc423889b02d612d41eb86c28a7b1bbc0c6836e89b71d8436c9374876f190436d82e6829b085c141410980c64cd205dc52b0a0a197c29e92e30d7d016652893fb14a501566f48e0f00b201540238eb5020618e4238802d0022042476f83fb09aa115c42087ab017504260238eb508e200b40a640bba4b6067c3d2405580b2383c6f480bb021201542be863908e200b400893051c121f243e887cd033e209441c879510fa115c26a83fb09323d4c2ea8d731eb5015601680bb1c1e15f46f484710212372c1078639073221ac44b87c90fa21f3c41c87a910ee115c22a925b0cd2199c29681490332064c0cf875b0db21a5438688ad115e211c40484b509b601e43c1805503a90d7602b8234821302ec707857d00b218e46f48471008e00b400892690f9220e422b84d507f63b0426b8108845f4cf442040bb9c1e37a402381030afa18e4238802d24d21f3c43b866901761c0c08440bb808e040c75d40599c1e37a4023802d0b62)) (q (ReplayFast.packedGroup 6 0x7e2707c1fd283137fe3af93ce9be707fc9f14de78ed64d1a6f2c2052699375e21b936c8f43081c3d04dd1807208826e7c03d0441113e23b844e9b8700dc6f24dc180760e923dac2dd0f69367e102938699b3055466c4b498d622d22411d467104532461348c908feb01043fa4d7186ee50826b6c48d289935760fd938a9ab307f49c2486b841e21aa6aac76d2425125e24b943c93270324a1d49378a6648ba48cc0ad0a85223e88582b121d5150e2a1899306e624da2a1c37506f22462240c57f0902223a13cc47d0a8509aea05826b04f23b926a3c0770b6a0a4a695c4dd07f504a612d81289a23145c6884d178d2e0c5a689c08701060b1a688c45b1a013416010801301de06d40584d01830613c219cc06f06724fda67ec5ad0b4e25420ddc1e103b206ea67cc595078d33be02e81f2945328a4518842d17c528a621b84291451339e6738437086a28ca673ca3108722ffa66cc23f0659333613b827d281d32de6738cb719b20f5c6664cb799ce32dc79d83d31e81339e6778cd919ce3332677ccb71e71339e66c83df2371338e1a4834d049d333666691c299b30f6c66c4cdd8b2208d266cc3dd07a2474a666c3df07aa46f265bccb71eba0f3c7a34cb787b20f347a54ca587ba0f4486f48a5914a01c264ac1eb04ba096462b4c858a6e03240f94c538402059a5a5c217073a16749474b4989164ff25a2c1fb040a08044e9492790b220ea456c5cb012214641fd48518c0215a23d0c2d5016a10ec3d092a6904f1db494247eb8c961a32272c08f09ca0fea3e2c73f0e8e1c723c3c1fb271902e605b80b90f1e026a3a7c76527e91c3686c82d910da20549404543807a0162172c63b05c912be3b28203274e12ca227c1031a55113601e925504410ed626b8e8907690ff6107886b253e1faa1f1c8270fa10e561ca85350a6e345a1cac12b072a1d3c1f18c850c72314c01982750ae614d423882210f9e21dc45643e3872a1d3c62982750ae6065c2a1869b03e21134386839918a600cc10785350a6614dc25184af0f8a0a2c5a58b431692088422787c910a21f0c1c185b107c60ff46cf4543889a1e1c1ca874f18a600cc13a857328e22d142a18dc3044205743e480fb1072249a5a2cc5304ea1e1ca3882fb0f89206e94f92ac872b0e546b88c84872b14d429983a11036150c64a839508e2121423492d319de2d121cacc5304ea0e543e788770c7615cc76a4c959d7207c25a2c5350a6e32da543c585242d249e32182e508aa506c34f92fa8f0f040c08087870e9e19542a148518a6a14dc64a47878a6a14cc07e810308de1d3a39cc5ad0ccd168623e86668b1f2d542148b448a8714d429b8850832f163c2c885a1199a314c0cb892703e1065e2c78591032e32142d08ccd0b1a162c2a1854b0a6a14a429980310e7249cc3e487d10f9e20e43d488770f0e32943a74787820611f422a812f08ae199c33481490d721b649b845a383421c0c02c41978b4233340cb849f1be516862c785910b461684238848508f632143c3874e8b43065c2c785910b4232143688a868b43168c01f85a10e71168e2c78591032e07c439c8eb9095e01043a78c8508f216862a1854b0b42168ca214cd5a882088264acde725de3572428cdc125de35523a7c5350a6e35b49778e30832f1d0429a874f10a2065a635c6830995314e29a853718d64bbc62947c58a6a14dc6eb92ef1ab11c3629a85370e191ce629a85371a8d132610982b10fd512be3688535094613220f8c69b001a32540f88d1119ce37ac67641f18d363254299853719c633746898739095e003466a8573041e336434d8c95072e1f1443e8ce719da208c0f88d0519fa1bfc30985d099bb1a6c64a800d19ce34042c28cec87fb14cc29b808907f912be2d985b519f212bc66e4d0199ce33b4022949899c74a6467c47398a6a14cc31c863b1a021ce46714d7b836e14cc24e851e9ae3122c3c3485389221e1a330c6ff0cc11a6e429869b10a612bc679c0950551205e01c881690a7214c679849d025535a64128ca89ac7164402782690469351e2c8858f1a2f345c9778d2e9a6b08243b6926f071d342e24c8c3899e733cc4294c3f8a6a14dc61f83c499e7077c0f38095037200346248cf307ba33b2679c53317e7126428f4853801a214c6828cf917e633b4673c3dd1891336629a85370b22163c66c92ef19e52fce29a85330a6e39d468084d70f6633cc5f983b317c11ece29a85370f6532962448e0e90a7214c493c4a10255214e4938853001a3ae465283930ae200ec6738d0b1c96396c2398639074a20646a387c3041e34d26a3c5350a6e16442c78d6925de38a2685c00d0ae2351c1ee8d0a9a8f00ec23983b510520e92685ceb918f1339e4938853194a003475c8ce707ba31e2673c8531a16396c4938ca5001a153401d857108e6339a685c92710a6329401d800d0ae211cc1d2881910721d0429a874f020e342c6e884d105f21b5206ec431016e0372685c54d10a6249c6528473007600342b88ce79dd20e92652cca51c09333629a85370b22163c65bcd6325de37fa652ce231d72383423a800d0e821d3c54386d5194a37fc1eb8c64994b3ae470680790a6a14dc97783c51ac6012c1088c65005e329417c8dbe994b0e5c083810b0efd321629a85371af64bbc7224927924e3ae4736492790a604ac0068e87124e) (ReplayFast.packedGroup 6 0x516e3a3873f28b60a9c0b6871f043219d4a74801f10a153c610580ad01e153be2ca83c29e9707647a54a7394e62ae2a75c49108d9516ea6c85c5054d29ce1698a72a8071d3426884d328060294a2d8601019253aca7794af083e131422d83faa9df53aca2d86052806029405684d309a21d5407794510976122c22f845b091a32140c782a729db0d8418354519866514414254eba8b613441de94e9850a0a2c1a394caa8b7500ca2d94d9087e15642a99213a606484aa72c06319f11ca63a68728a807134c268945b0e9a03d4a6d82a90b8a5364064841129ca03c40ec9403098a12242c354e795320b4c53554e3a9c62acaa72c0f50e9a032420880f103b21ca6262872907422142a71c2d314dd521633a90eea8b7516ca4254e18682269a17ac21b0ad20bd49a954dfa9ba1342a57c1d9295d53763a684c50e520e84972545b814a02ac268945b050a0a2c10b94df042e13441908c3307425372a6fd22502a65372a2dc62d0bf6516aa42d4db01ea1d3426894df01e20764a4294db0bf6516ca6ec4d309a21d34394940329ba1312a6fc4d309a217ec2fe874d03d253343949403098a0e84a6ec4890b0e4b92a6dc21905515366305859705092b6656c82d3161d535e58482d315a9158e2ae8562a9971d543a387530e7e532aa6acf4d1855534e2e183f8a9a330ac1698b98a99f021404181f2a99b01741e354cba5a209529dcc1d7277153260f0832aa6e34dc42685403a8061342a63c02102855316a3f830688bb117426854c383c60dc2a60c34127c903de0ec80f6a97f0d04a5848a7914e50c2a5ec145065d52ee3398656a97314c4a1c47298e52131277ec2f11df952de33a86568efb50ac34a877ca7b7086410b821b27b5485e10d832e906f165490b43b388520ecc2a0883726b1007600e83c6a96b03d49de8cb6a967118c32b41c983ee07241c554b1824e08041bc850b2552072640788130f5e1eec0e4543d828e1a5ca1e53b385e24eca0aac32b0652055412854af83d203e207bc1e901ed1ef628587bc8ac7158c30554ad840602eaa54c1272879529e0c094a585d20db2a50c21704360ca2971d2e30d8107260e48166a93b1d1c39f871e90a31814428549985e20db2204c42d08114b260c092c8a92719649fa54918e8e1d3422e86770cad02762d3809ca91b010c0a1548587420e74262547f84360e8432a8568a5ff0bb419552e18406049c97f92e0a12b42541e8908e8e53117426946c58432085c76a46c18d8a1ca4360426b84d609dca055477a87618b25f3c42917cd51d627a81e109890ce60a38338a8e302fc204c14f08111ef638587bd034d4eee2148a8e86b71b6c1ad50dfa77650c234fc34121bd10261d9869f08115136268944d09a5436e65290daa8df09bc12c8ef4a8db040c226545ba42e0a12a29c489098951463a6921704aa017c262544d88b630caa23c27b04c209b482d5213996e484c1424dff840602ec32f872f1bfd510e1a3941aa883146499b543da8fe1afaa1dc5fd088150de198828aa8571d942a05421a5fe14eaa0dc2e924c950660ac832ea81f13d42438526a81b051c0a48b22a7fb08e41414fb39d523efc1ee8fb2a7f710d49c653f98ebe1414983483585d20c1a204c83508112f061a0833517814fce1058c84a7cb14241bc8f46a7c70d1c184409d866e02729eec23927af0d1c14153cf85d24b2298dd31b04f609bc77053c583c20cba9e1c1471a2d4c6e850826d1eb93ae62d382091d7135563b6931b1aa94eb63b293a784061ff29c9c7690a814cf62d3933ca72310fc65b508787ba0f5c84350899dc242241ee90a0a71b169c75c538b88523d329c3c04107494e1634b833b0d853ae63b48eb90a814df63458586a6d71db49b55375823207ca924d24902d54dce9f984d2a6e3123426245938b260ee29b6c18d030a11b29a6c16b24921afa9a3c15906594cf63b188b2a66b01041104c8199021f2298cd45b0f994bf61038541246a039a1aec59306b94bee0fd837925514bde21f80f4a5df213c40652d3807237ec3c88220986b05cc9e293d6838b49841f6416d8e8e1cfc61a416982da07140b441c98392069a95ac3c7019e0b0a950d26f00c6182467c452189ea148294fc4ad09a14a1626984d1090e131293fc499075149ce1a684d0a4df018c12852679d9e098c772523780be48da925c697249637ca8e9c7670402474a7b7cf4715653d3e7a78f6f079e3d0a7a2cf4516a949563b2925384061502927c14726d548de1908252a45f12649b452178822484e03183c6a3a75014a1b838aa37b122461951b9897607ca79cc7651e71437e1008f449eab4bfc2a04f4d84123d127a5c1e901e13d1e86c92831aa93d163b693291aa93cee0a38c529e731df42a040a188e2148204ec6970d850006050800101391efe3df925c9e034b8c2a04efd83020db2774c411087d3b5606382c29d73219c442861a9d6b0b043054e9383ae078c0784e89841606e273fc40d251539d631d810105cd39ce098800b013d399610580f085cb04041724e5b8aaa154418d8c9d1cab006c17b4727842e1c9a02cc47d00b1392e2bc94a08df3190c37c4e0980723822722d435278538f695b942a9c63080c97e4e298e8e4f9216ac2d52721317e2b78c5e8b4711dc2d146618aea19826e5c0391b9502ee3ad80ba9c3313ec9fc41f98866)))) (q (q (q (ReplayFast.packedGroup 6 0x36c4ed85e508120bd4a6c89e711a64b924f3c74713af3bf44eb49db88120ab2477c40911de036c2f382ac93b31fcc36049d7854a29cca7949d385a22e1a478c15d0f1123be4e988ef2a0e274c47789d901b617f45c889d70e9a07fca87834105a22b545b88b8906f205c436d85312552204c40581d5028e2d941a393c091df036c5c889d313ae17f430687650412276ca8982d1149223bc4788a6914da14249a784310a7d276e5c880db13a6275c2fe89da93bf0d1c14549db86820b444ef93e5159e2b4c1ba89da93bf2b6c5bb8b8d06e6276e218869e93af17f45ca828b0662275ca8649d985a22e6a4ebc76504122de44eb93f10a7e21b440a8b8a93af2da44eb82d127ca2b324ebc2d116d5274e5c880db0bfa0bd42f6874d13b2274c4f08a11148627c45118a39168a0d044f6951102e21b6c29880bf25520d1c9c649d393b22e4406d85fd05ea1d343b282091436274c4eb89db13ce277c4f680bf0db605c4284852b144a4f9250dca37068248b24eccb9105ea2e544ec92491436278452189f1267f0de49d95249946e48b69f289ee972b0d1ca644b91a9f22e52512d307066227649e088608b27052492493f481b7102415685bb054a0bd45ce8a152a0a164c51280db054229ce00c94e8948f127426940db81b60bd4a828a150b2607fc3a38181294e0db45058a7305be051c5b493c301ca4f52512c1ff0bda0ab42e693fa943f04fc0e049f38aaa534206dca4708120bd44658a1f05ea54144f98a4705ea285420482dd01b65392507c75b2459036e1a394c903fe232c3a6834105a22b5c5b994bf06f22e44954880b100235c49eb82df024249941958a0f028a14bc06d49f385ea232c523840913e6287e3a68347055a0a94a5094c90b7617a415080110042287a4f9c2f52a0a291c50b82f5040228543b38347299227b4a7f89f3142628941a092a9267e05c436d85ed0e9a35c49bd82df056649941958a0f028a14bc34a9258a9ff0bd4a7f53d78e9a0d1ca508d7126f60b7c1468329060a0aa4120868b0cee16ec2b448a7914e4dea9d9c33b27ad291e17a8a15173a5414505876516d2542430c8a4714652d9e33a830694172d9c5054ad98e8e1cfc33a87210e9a4ecc1788ad90cad544e1688a74aa231d9c51c8a431436288c10085310d2e0dd4a1c880b1edd102620485fd0bf6544431285e52425544617a94770811543e05b80b5171154361688b80aa170a2c190828493db0dd41bc89ec88130bd42048b9caa134d9c45954ff85a628329ebd36723a5287e1a393d7048215a41768a1ea9cb0b445cf54d18b7617aaa15c20728552de621882d116f1287e18083030cee050a204c28b068e10242fe82f50882535c50f82848813102414554038b764e9e2f4856888130bd4a828409012a0cc45c985928e0f220c3834b6785ba2d9a5b4c76526ce4e9a4b2d403005510261458b95068e53fc05780a716d2259417a8a150bfa17b4220840929ae5344a728284a9ff0bd4a7f54f985a22e12a42c747290a179c0b692e48efb1d943be54df823a11b2a64c7470e9a4f3617494c906d92e5617a8a348b270bd4659405780ae164a50fc5fd042e5394a7c94de9417282c50e49d9943e0d044ec4a1f93ca0cd450f4b8b85a208147b78a4906f229d25b4c2d112cd102616893cd16d22e2c2048b9492cb0b444b2550385a6237a5b3c2d116cd282e1698a0aa5fb0ef40324b938eca01ac21b8dd7039e4bf2523c43b147b0b445c14a17942e0b4c5234a0f972628f45074b9d973a540a5c9c2d117252e7616e8b9c97270b745c95503aa06290251ec2d31479541e1688a6e973b0b445cb4a15aa0e28541688b9caa0f28545225505aa0a0b7416989d6aa0b278c1688a70aa070b4c5085501802a008c05854ffa9d251960079464a9fb04d40dc54dd933e10a44ca54d984320a92a3ac7470e9a51d29ddd3bb152d535e2f2862ca9ab0cdc47a497d866a25f2a68c15329b952ee28d84d2a1bf142486f54518b0217aaa01c7550ea604549ba4093853a024a9e9c76b07154e369e0880aa6e3273c16989649edf1d9c1c54563873a158a5dfcbbf16022f0e1ba8ae8977f4f941b98bce97434f4c6044ad98e36147c249830694fb1d1c39f85150ffb1a2439042f589a2500c17a80f50c4a109c7a585bb0b9a17b4a6c828b050a03242088217044e53c439485e906620d1c3fe42f5a8062b64a5782f50bfa1794142821729ca537a17ad4030e8e0a8c56c93b906de52bc2dd94d9050a13442698ba1042e18142dd85e90e520e741de885129960bd453e9352974317ac2aa858109a60a14145874d29d20d1c00d806305ee4dc41834ad9a80602b42dd85cd0eaa1d1c3a9873f0bda109c31280ed01de5364302841105160a1426884d30662085c113945109160e8424381170e424d4c11f87fd8ffa5344a6b8767177e0de4a5d8f6e8ffb2b6410494d517861d9c3fe8a5527ca2aea56cc209271a2e8456c4313828e0c4a5c7c2d3171d0f2e2ca83caa9f70b4c5c24bc397862b949f28bbca9770b4c7a68a6f1732474c5b24563873e158c5e0c0c9083d29f63a3874d08c252ea539cbc114e60cdc53e54f980be532aa7acc070a122bf2a71c43529e95356a688ad927ca30c25d0c2d327ca2e827b7d4d51ede3d348e98bbc9edf538c9f88f6ea9ef3364a0354f585a62e02a79c5c50541) (ReplayFast.packedGroup 6 0x286c2f48331018a1d543a9874d01ea3a4c7a594d9084e10fc7748c850c1218140fa820b0e5219f44588ad9239a0e6c49d8f0891631d1c39f867d0e4213dc2e685ed172222c2394c72909a103de07b874d0c0a0d3c19782ed043615a2458c8b11a6a43aa75ac5971d6943de52f833516413db609381c89def3c5413a906e966b2cec2178b349ddb3bb487b90b304ba3db2776ceed1dce097c77b4eed84ea3bb27d1c5950822182a7a2c20328413c0e44593269d3f3a7c1ee8fa29d5f447488d83dd1e0505ae037816a916322c47a24ea59d4a0f3c757518787ba0f448eb45f5840217d2445c88b0c3d46069b1822a962711fc2398f64916322c45898ac49de73bcc771825f1ecd44de06280f49f2f3e4412e8f96a25b11fca244e9b9d36097c7574f859f2209a47c2510da15a09a482c510b84320a9a876d44728de499a86ac245069d3b3e767834ea0b715ec85a4ef594be0d0459f4eeda0ba09a48594b6b86122dac1814ed786123b3e18d830684cb099412d8ee51d9e099c76b425b9dda09cc12d8ef49ddb3bb47924265a1aa09f4132827120b54356869905104d241e2869c27504ba434a776c25f1dd943262468e8ea0a717a40b64f198c7218ec78c4fd99fb23af476284791d993f667ec848508f63d927eccf4308fa3cf2780c47b21553bbe02184931d1d33f67778f1319fa3b4a777ceef24f2413a777c27504ba4322775cf1304e63b4a6afd2db08fa12148994cfd84ea097c7754ce390ee2e6e31c8668972b2e547998ed904be3bba5cacb95210609a48294b9584ba09d486a4a71a1163f6423e9092818b03143a3873f0cc7223c38f44818b522762062c5e70b76286c2e687470e7e17b4062842701da03bc21f8e7f0c1210442f480ab014a02b49818f091276198c39086750cfa21449b8821719fa29c4135944705fe1202538c94d17362542331ca1b0cc63c022b1c4870ac5198e38d84f70c1224ec302866315aa338c198849d060e086c4b2885100ca2b640a28b91288e0b641668a7126d62e5a5c8ca231e8e29f41698abf06e62c5253ecb2f06e62b1a511cb5505a62c6249dc93b05b20b344b1493b92a60b4c49d488f8d12357a331c49d090e0c242b1c34f099330cc26840c58b76286c2f482a3260603145c88cb6818b17a498182a3014a02ac3a3873f018a1a243908a7d28d652bc50d86090c0a3fcc2b192a114461ad424e830704363c1c8858b952112223c2b9821f0f921f3c3ef88770cc6443487684c923b9442ea718b83967a0b345c1488fa112476c81a910b23fe223c1fe4f079e0e3c348a383dd22613c1e89683d907be3c1a896cf1307b644da511c60525421d34896821b14460ef4268512d86063d06197834e818b16ec50d82a3018a52d45c8c59525424602062ca1b0156029405693b9018a076ca5787470e7e18242b18f41083e44b430286090bd216ec38d8d5b230e21445118b9105da093c0325187804e086c0a183069e8318142f485bb0e8e1cfc20a8f41225b357c3904f418e36147c7a084f502865312062d4af27721d5407c8c85018a33e4a5a4f418e36147c27a8113023a0c1a240cee51ece3d042408ec89e1344b47898f09079e3c1a896d41507ae0f7489651819daa182a8bdc7470e7e1c7c0b6867525c943ae5628373165942864ce9057886a26827f9c60125122f025cacb95275d3c868bd8f2107ba46025cacb9504d209d482b4b95a14209748754b7796ee3ccc79483d91e592dde5bb83df07ba461a5bbd18d07b6467a4b2c21b12c9195632a94de94db15e411045778aee424250dca1b0bfe17e453682ad014a0a9c10c82a1290a2e549128284943729b47f986c51436180c30482ad251602b43a3873f0e3e19f4344839d07422ddc391513f8d0e161a780c7550ea61d34265851f1e0246e4a3a4b69a45a2da489b83cd227d48b6898913d079e451a909c341152d3fce536945a9f6f07f49b24f3f89fa2fa2780c1e10996147c27084c49d73134ca2984d09937049c0fb8c51867650f25efcbed0a0e2bf24ecc76713b20e3a41fd3930b4e20fa5c5c5a70c4124365c5890c97b715f40cf8278973710d475c4b918e8e1d34a5b4b898ed60e3a536ca6d171217fc30492f6971b0cdc1a08a7697170d04a6a4b7796ee13325c4ca6d0c1217fc21f8b888c3f1dac30f4b8994da182430385e9242529b62f38a6c96f33fcc7fc4b6987a60f648964a6d96d229b25bbd4750a3d29b62f48a6c96e34ca49404a6d8b7653a4142805f047e29b42684b6b8222050a5b4c73f0e9a0d345694b6587a23eda589c76926292226444853a8f73211c3dc4af184122bb63b6932a95ab1cfc3a68ad38cfa1b52397c72f06bd2b361a394a1193529ce1a394a102b24d1c97f8c5094db085c2cb94cb0c16018c3944a53841208040fd8a5294d329a41ba837915d929a65ed83731619117e269845f09a1292614b93e694870a5c17892e69473025415244d98db205cc28184d8944b0a5c1534a238e8e1d3401594030cea0bcc18381130cad286e3a3873f0e3e05b433a92b692fb356479f937a921b25f44864a1194220dd41bc8af094232c4c1b98bde93cf53e451a49db884e18b23a7c7651e021d3a4ebc5c3081a0fd2477c2dd29c9102628a871c85eb197c282927a81b723bc06d89db0bca0bd4168840912b653642fd85f90e8e275c2b442f591de)) (q (ReplayFast.packedGroup 6 0x272a39bc34326e6134c4de88bb0a561d1c276851518050d0e45d8d4d0a6214b4297852b084e307c6078c170842131c5568c2706861cdc5a9882f01b636c24dec8bb1a9a1ce4298852d0a56109ca838c8d181e305c2638aad184e0d0c5a98737083e12dc4de47378a5614b42988c0f019228fc03583410e6d26f6295852d137a14c460789bf0e5a107c41784bd0e8e18044288a730cae2eec16f9385247e43b2646d4e5084e1ce445d95070a56323420e839d1da32674a7c4c8d8e7222eca8386f31a9a323429687470bfa53a422d84ed1ca639c424c946f1c2e53447688e8aa9f7118c42854f9883a20bc25b83bb03c61b9c27a54e3a8ea1072373c6e70dd615a269dd4fb180922ee6a688bb29f2385a45dcd4d0e72544ca718d4d1cfa1ce4646852b117639c42448beb247a120c0238d08917714aca718d4d1cfa1ce4646847517d651bc2508841152e34ec684879700d622eaa8ac57d08ea1c0c5cd5513a606332a1e6ce3b079a385a1a1c06f068554460648422aa1f12dc6785509808e48f21a1c3430e6d541e297852b17e9493604783fa8e6f1cdc0e381d10e5a4932a7fc74d082a1312a71d4e329bd53e66a683db1905538e64694e308e253fca378781103e12746a694f924ba3422a7fc4dd1a9a39c2a71cc8d1a9a53e426e94e329d153f606492bca9f3353439c88931c2d531e00894c6a9d314ac5f554e58a6214ac5f154e388f239c2a6fc52d0a562fe2a6ac4b717e953362de85bf09d9516e6698d3ea88316fc2b44d538a6214b404085b907dd353639c83d907be318c69dd23b26060e9c620805529891ce6646945b0b061ce474583df19111ce639c85551a7639c46a6892724fe39f269dc4890752004c64192c507aa12dc71d4c6987ce510465f473987be0f4c2a88739298a0ea40078c691aa631da39cc56b1a9a0ea469d927f0e7153162448c768e7311c431c946f108220e43e9888d124e1ce42508d028e7300f439c4d3ba4fe122469f89271a7552fe00d8142a96f35b473b54b58fa64c12748c5310a5a3a4296bc49325ad32fe296852b197d51be296852f0c721142a2dd45b07b60f64641545b9c2e0f7c63147398e72088a493c52d0a5e18e423a945b124e1142a2dc52d0a561bfc23a850ca8ab11f462a9446a61314b429784790c722244984845087cf14c429685b307cd514e1398dce9d2301e41f44c8d9d223232287c19f0a1d511e296852f0206114aa22c3e92883209442b43af89420eba748c3df1d210fb62d983ec852315fc148543d8fa6334a9d8d393276212d2a10c7690a7d4d5638085750ba535561048d54a48b0dfc3538756a437177c9aa4d8181223602882c43d018e4914881c0632841425635286d4a10f486c12a4ef9a20644141eb8ef89dbb3b748439094a84316741e34edd9dca3b6c1e78edca82b15f4a225403819e094a326c6510c9a1d5a9fdc6a90eae1944262508b88ea422a9fac479214d4f9e2c1923a819736142ed80cb058d4f6624793388c8b191c3228756a7af04d409d9290857b02fc15e4b8b97161cd436153c38bce18b25b8c76b041210d45b853658d461a842b441cf871e073c40787af26c94f0638f93a78bc24e9a992c34d05154bce3b992f30d4219b436a40eb840a4c9407553af85ba2e229c6c76d1bad4d960ff93d8a6274c4c5c4536396520b645e553598bce4be258dc769040e10ec2a04a0586824a02011c02307f527e64fc8b1b05a228129a4c3c329de16662cc875693f30b7416989f8a68f0424164860929dd4cae239847f24114ca650382dd16b50b2e10b82ca871b08141c65189a3da483426b920897171d8c5c54f2fa312469c1ee8f2ea64f1924233401d8abe007298ac55b29994bfe2199348a5b744d41ee8f10a543076c0f180ad1d1253f409d9422a4f3011c1d4526f8a361c92933c74724931cec315483f8ec610d441f522da8c60a9a912c67d0e49487e3b391dd84122dc28edc7730c6104ce2bf847b0206513a096c133000604b212ec20f04ba013c8ebd479043947361368f00a37316cca2a4abf957e0b4c563513786ea2b0288ec19f03463fc2886c5830bd52c461ba8b109447182c51142798afa09e275ac5c51d693bbe0db8eee8aef17342bb50f18d564bfa876c33b278543ae2fb93589e0315e46e84efd8dd23bf277ac6e328813bce35893469cff167493745c38b8639fa201c531080502e603a80b88b2f165c9504ee98e360c226afc2d905a62c5a3eecef5067e0cf454d427f84fe1f744074c85990a2b0a67ecbcb06e62bf2642c37316512f96642921f08522f92521ca43256d321690f8bfe972f143440ec85910392de65bc8f011fc92de623c84851fbd2cd60cf81310016026256acd5f16f24b6a07bc0f7224d163e59a858e81ef418412f90c2818b031407b82ad156b189407a4a1b867e2ad2394c0c701e1198e1b98bc88ac73bcc886827504ba43c207bc7470e7e198c06287470e7e1d34447872101ee2b5407a8f4b1dd24a1207bca1b0e5203dc1a49137087e18245c8893a81ef1d1c39f888f0e4217a42dd80c51436134c2b1839d0b2a4a84774928701ed2e462cb824e95b30a5c1b74a8986e62a22305c2cd05b22e5a07bc0f70c1522263b48888927743b467e48b186e63d32394c0c5055a22c456a85e9018a03d47a594d91dd21ca421f488b91162e22458c0c5055a) (ReplayFast.packedGroup 6 0x384e2f382a69c1f1c6ca2843cb8bfa0f2a700c0c7059137a66f483a89bdf03242fe843d105d378635894189ba7137432a4dc9853622f26ddc5c709c60fea636c40b22052dd66c0930d07ed022e045840f07ed0f1e5ba840b2476003c0088c6d078d36b631c94149b2b210422a4d8389ba11b2445c33505a6222a6b5c17106ee06a261ac503186935962fe83bd0845357e19a93a29a9b0b6416e8a089a8306f4a3381b89a4b0eb410e4cf380f2068c04f4ce988fe370266ac5352735290e9cc82f68fcf15542f5469da0a6290a34cc8010a121b6c0b8937b06ee50e4a188a651c1e1a6434e87e6998f15fc6e04cad8206372c2a38dee97171d8c4078811113622145c54c8d85b22dc2625c1470f3102f654b80bd151d09860f58c4b04c2346a640c1e106d90b8e3b081730a060b8a63fc0b725fd318635582ed065d30fe1b9932d02e24f7a61dc6e9293130de5c88630984f195461948ff91fe23ec0154c0f82d208049db4c0b8b7e0fea45dc2cd11752e0e1698bac96c31d142624adb9abe2e0a567c57120b52ae601c92690f22025a450c33d157117662b285570bd50b2e10c82ca89030dfc0a8937507071a9c19542e185d60c9a147c2d9090108c6972862a843b0a3c2a78dbb1b2a08c46058d83043a386c1be87550e860e0470a862b0c2a2dcc1a98de0851f08c410e8cf2846715e4a4f8f008463087470d838106fa389470085b31a4a08c46ca81eb04b2087470d82d31c9508c66ca81eb1a4a09646f0821d1c3615e410f87cd10fa0e041be8e251c0216cca5585d8843b36541188c0b054632b46ca81eb1a4a096401c821d0fa21e541be83811816389470080790136365406f8c60846336546928de106fa0e041478d831c4a17041518e01054232b41cb8079046608c41c18dd2846700e40f5825906fa07741c08ce925ba067410e8acf06ea2d8456d82dd0bce2b5a118ccad007236540f5825905f236ec170821d04661f2400487d504610b8665680391b2a07ac12c821d0f921f5407d82e111420bfc31d8e2085c307ac01c82e104ba31825b0c7d10f2a0dcc04b48a183d60b9c0048cdd1c290a3e6ca81eb1a4a09641be837f07020a3415280950a9e01fc6dd835316c20c346e982ff1c4215f431d821f0f921f7c07d88a1051d302e0f582b11b052eee100820513c12c6e2fb947091770ccc11490c090ab44747ba81a11f311d4e57a8bf10a122faa1fac3f51a81084e10980770eed0fd629b83f50ea600341ef8c7e8ea710fc73043f587ea215470980450ea521564e58c7e87eb31fc42a8e4f177614cc29b83f507ee154c92f485596363a1c2be8cc710aa09b46d6485580f20e5c42a8039041e08843e4877711761a6a58dcb1b1c6e0f5c0064b1b96362eee4e58e129637161461f48558a6a14dc027805110a9272e1ee800c937b15f466a8b9a9177040c0808dc91ae639b23a9c7530e824f9c315484f820611f431c84568d7b160ca2e4187830e047a33fcc81044119be73f80d32205191e28481fd24f518a658d9283275d14a64278844898319fc337856888330e043038756837f082c05681be882f4b943184343a5424af20c5c18b18150056298852b17c614ac2138343002a1cf439d873f0832537c366852f17ea134c4ce899f0916105c20a83f107761a2c2b44419802a0d0c20c86cd09a5106633b8342882f107420b882e882b1ce421140158a5600541a1841509362faa20ac52b1176541c2138415137a12dc5564415aa0e13040f18419082a1d1425c84f089830fc4a838015068614ac2138c1f0982191c4ce839f068614ac2b4868b17d5130600a852b17d6541c294842708b613c40f081e529fe1d5c25e84228837191c3248d0087a70634377836c802b541c1e98427002a491c4e543cd8fe61af200ac01507a6105420d84710686353c1e6441b8e8a130420b4415819207bc0f48529084e1d5c20a839d07760d0c2958427133a1b9c2c0862919cd105626284e7083900563a683d303d2106c26283430c920e84300860508e200541e643d3a9be109c60f8471068614a429583d3096e12f420a882f133a353c5dd8c371c2e191460786291c3a184c5ff4bbb8a520f647388c3b08e61d5c2718e7c882b11c4a6f83d3096e109c3a385fd082a33945dd89bc87a70d0c213841f0846353c1e940158b0a48f400a8568983f18141dd842287a710541e6c3cd07b20f4c6fe4c0f873e1604a204c0b830e00aa20bc1e3082e13d25f0c20b01e52d4e19d924a8047008c2b449cb939614c4296843917c2032451749cb8a5a2fea1a1c52b068622ee2968bf88e7307a42624343a9ca22ec1a189cb0bfa0e8439c9507214253ea4e5c52f0a56109ca6a841c86872d4ca7288bb0e7214ac213950729c60e741a1882f29f2078c4e586e309e90d0e45d874719ca109ca7289bd0bfa0d0c2388bbb8a4e03146734b53868611c426588bb1776109c39c94e50a56538c1ce8ed10686539421388bb16a62eec3a38ce508e235925ddc4270e7222ec1a194e508e214ac1d084cb096e118c20e8bc10bfa214446d8439138d2d4e23889bd1ad62ab620e841f0e8e4efa4dec4ed09de1d1c9e34737831a4d5a1a1c8bb0a6214bc29589bd06861cdc6068c0b1822116c28a8dd88e6f541c2958beb098e109c39c88bb068626f429584d326e61cdc417841d03c60e7427794f90a2a))) (q (q (ReplayFast.packedGroup 6 0x534c1ad896f24aa219444d87f90eca0e6c1ce83a106761a5c9c290ed0d7e16941eb83dd0c7619a48dd888d1072512a1adc025073a0e842688c33017e534c21393eb12dd02fe00b93c3017e0e6c1ce8cb682f3080c7aa40bf802e112406294fa804b4a7c00b839d074226e46198977120a009405f839d002e0e6c0628403272102fe100839f1bde26bc19d8147072226fc296835b0fee501411392ed12c202fc3c4817302f224bc4c4851b254d0d6e40583b3131217cc1ad892e8be70dcc7b743b38dca1a248774025920a0e741d08c3312ee0cec0a38391137e23740ff80250f5a37ca012c8dd004a14b43fb87890766345c0bc82df25922622264c5fd0c55100e1ce839f29d110064468b9a876724bc46e8173004a1e221c8c51528cd0d6e28d839b07421a24a204235841602b43944215851a0b7c1ad417785d20c020bac5f7076503fe19f93e4802f005c4cf40e78b4e2d4a05bc34125f5009605b80b529c5005ea6989ab004a005a014c37725d10096a7093e4802f00a400f8025002e23fc4d3820313561d7c073852b07360e741cf83a101fe1eb43d7884310ca4954983842709ee12ac09f840312561cdc9e484ed155a246c0f08745124650e42628401284e249207fc9ab01ce0e741d084c9121a080c3af839b074205d425584f7260e219444d80ff20b625ba0bac121027e059c0a3891681ff080c3af852b07220e6c1d087f901fe05d44b781470d2e43b49c2940502ce1afc10a81010ade09a42c8804f024200c492d84ab0f4613dc3ea80fb0f864c1c66e870b10c217cca1c41758c7a196c35f40ff8ff2080c1cd839d074203fc0b38147122e04fc80d83d1204503fe101875f0a5611c41c8839b0742048401884ab09ee4c1c430886d046a03fc09887a301f605d4323817902ee1c2c46180670eed1c2e34b90ed1cc21afa0bac391073e0e8439b85171236230448b81751d6e501211ac84d09ee00c4238839f07424b3c32387370a2e246c201891728721b0c8768c4b280a0ae42c58101009a09a411a81310f521f6a323c39b073a0e844b9938507ae0f748dd441f806215bc02c40e793561964073849b083e247c1cf83a106f24f94284864706821b5c36c84ed1205107e1cf83a1126a0de428486470dae1b6427689c088070e741d086950d2e51c21a2c5f70689039e201865909364efc4758029003e009400b88ff02420e741cf80e7084e1c2c0f1841e8e17109c1ce839f037a076c20fc41f29b9039e3af8203260e21b440a88672466218c4418865113604840e0809514fe4efc07381bd11a6076c4e088e50e16367c1ba896727022642469c2030382025453f93df0ebe0e741d081bd03b60d047b7874f0d7e0dd434784c5130a23649c08d9f12bd039e3af8203260e219c91988610242070404a8a7f0a5605bc469895b11e2039a201c4710936100c09f89388e0f1c1c4314939a77e5124475c4fb1335100e23884a30805191e323927b040623aa201c75f073a0e7c1d089392016402480790110a1224ac47593c909da080c0b781e103c61d1436b8747098a10944928403124524e61cd951312724072a24c39b203b4074a248fe0aa270e7c1d0873706ea0de448d54ff85b2209aa7dc39d073e53e621f844929d3032421254e58ed60b4c31054e3935e4fdc4b0495b816e02d44ad4dad807236b2a69c029003e009400b88fe8e171b643b0870aa66b079c3ab4107808215fc2a28106a47315fc99a4ce38d4e0ca2173c10b06a60b9c91c92ac90ff338c43f54ab83020da2a47c52f0a5a1162094c6b502514e56107803900f24e52a0bc20f0af216cca0b9268a58315fca47414b829610ec9604c81806615e4a4f8220932b0314991432785d20ca419387451901256e4ad93f713294b0e9618944a9331d1438f52a7830206fa7cbc6890e4927161ce839f278d24e649589c512713e167c282751f2d48d691a92a6939b4fdc1cd839d088e32da4e2c9c5139951c648b8c331249271627e89c4a8cf0e7c1d08dd8925724ac2818509137d24ae49784fb1255510609f84aaa8630ba4181541986ee50c29fbc609073a0e7c0698424a7bf07840ec81bca78f17f420e53bf83064f2270cc20906ea386241ec0d310794ede2a8855b046105f60be8135037948fe91f8b3aa7471e749b7466f8cde0b1a9cdc2d7146d4dd616b8a2aa6af0b5c518532d8a162bea17ac37505e944163b9910526013dd67ba8b3ca6534dbc67c82c8a5ff1d5c2739246a5bb1c643898756914f0ddc453525f86920e0a925c40b1b09491e326846ca0a7414c4ff4b1985a22c6291fcac327ca2d0288ec2e9065d062621e862c8127062404950eb86ea50c219ccb63067229aa860c50903fa4a7283cc4e7095516ee2dd85bd0ead416e0a3833b27ed414e1688b16a0a34f944f44c678aa2319a7bac2dd13fd307614b82a497bb4adc2b485c1058d2c165828c1927ca3072588c5bb0b824c8a577cb1115de0de45ee4b1186e62c425a7d36f29a62d3a519c2d905ae28ca768c83321d52d3e2ed82c48cf31924236466d8cda19e42b44a45a6520b6416b8a44947728ec16b8b4e9d0f4dbc2ed4a3d947a28ca736c773082d37262b08dc894270b641668a12941b0b5c1668a0c94270b5c5094e618c760b9a727c4ad08a938de828826320f138861568087054d386e0ca80ff0261385639e874d0c61) (ReplayFast.packedGroup 6 0x247215ec0b3043243e416989a084bb086c10c800525ce2602116d47919a505be408888510261e7c05982190c3e4c2c6cf40f780660972002c005029a0cc410c82a729b202cc10d8347069a03dc1c4876106f208b4217854311d224cc48a884306d60da40a3869728d624a436b816f0a5a0d1415e8920885f536410c82a707120de411683750ec202cc47580ad11ee25ac4c7842f119d0e26059897f121e274410081470ece1a5c1c480ad11ce10be1688229071d0e26059821b0432150c421836b06d251ac4e186d702de14b41a289b5057b54046f785d881ef03dc4bf890f13a208043b38f6f0453059c40740f784320a9c2e694d90ec203dc11692a9101e203415e888304521c2215ec21b04321b5c36d836b11ee25ac0b3898e8453536407b8229045b081410088c5015a23a2114c21b0cb20c1c07b822d122a25ec32f8228845b4aa440787af043619641838121045a3cec485422da552203c3d7821b0cb20c1c090865f04523cec4744229827e265a07bc76104320a9c2e694d9012a086c0fd92fb102620343dd888301ee1c2432c8307024206940b7817106d2260207bc21b04321b5c36d836b1301008e059821b042e086487f911105624332002c943000a02cc1668023042e03da013c68f2979008e4d48375130100164d4821b04320da40c0842f06a202cc10b822d057a0e2411482cd29b2008c45d904f217242fc95685b901021f5c3f187df1fce1fc43e482ff000a432a011c01701660b3442182290ace155c2b282170abe1b14011884306a2159c10d8027042e08648729055217a433c38287010af216d487190e7086653ac87046c5a8d64312002c00510bd10ce32194570df10e261bc8914857b0de4488422d81660af4116822907110af610d821906d206041b586d7085e210c0598971127a245416681fb0a060af2116c22d0713086c10c83690302210c4a489110ec207ec47642bd85c64c2c9bb422d86a2210c10d821906d2060410b90bb02de02cc1168929059a1d8419983891026202c4049293057a10cc3c29330886713ec496422d8432086c1b586d7016608b421982cd03f64dda219c8430a062662116c219045910be10d821704320dac1b4874527890c4616589428167256410b82191daa02ca165c217127502ce059895911e210cc22240b392b202cc16586c5085e0c44218843311bd0b2e4ac82cb0d8a2342165c0b3040e256446a82dd15da256416588d505ba086c10c911306a643ea46ac43313410b2e4ac80b30596086c10b8219286a437416187472986262a188c8f1042e086486e89b085970b7447882190596260ca6c82a7012a17340fc40b392b223c44d68433138e17bc298821b042e086436294350586236c217874d0e8e02cc0f193db06e225d44c3821b042e086416e876b040a444c87d90c706aa0c3e1ab830f06224962219c21704324372217c95911e210cc21788da88672564478843b086626b2217c42f11a923fe104842f111123d619f85a907390b2e10d821906d20dac0f18747059523ce7c28e9b1d310e361ba838c91e3034c30482ca91db086415382a50b9a025461a48eb84360864a5548e5815a5362470c2191c25237610b90c29087063442148d984360864973469d802e1a721a1c0170685059e34b81470f5e1fe444d816721da1afc090941291a712dc08446cd8d8e1b343ab48cb81124d2a464c6250c4e1912463d14522923fdc44b906691871a8c2cf48c19e323c6c3218f6490ab21547ce48ab8bfa476a426cfa9233a067c80648438436086437783708fcb284c4fc47bf89ea13bc3718526885b0674656442b82b21ac4942440394760b7416c8a00873f28cc7ba439d8ed61f921cdc39b1e520f5c8c6439b87a20f3c7994017933e0e6c21580170c1a27341cf439b88561efc2168f4d073a100c9fb839a8807005c169895d08060324062896906f253c4489439d87fe0e6e00b860d07360e749c8455d84024c4c629442d802e1efc5b8442b802e10d421c842b11b910a610382d588760b5200fc77325f1005e00f9325002d0e7e465884282eb4d0c0f188aa803f05d41cf801f0aba094c49d439f873e05d44a9893f085223244268427085a27144a3484d91da051c4a787bf26d510a64768147073a264c4a387bf129e10a49b548438f7e0e821cfc39f003e05d42ae825307360e7442192ed109a251403788f3045223d2426d0db194a0f5c86b4843921201bc4a94175802e0d240ba439f90860e7c476484380de01ac46443a18eda47721cfc06d118d05d60ba87bf281625120bac843109a0e7c0ba89b2873f272400b86a70f7e0e741cf80c91782100ca7884270e8e24c47a68373279a26320bac84312120e741d08c33137627243b6820102ea4ff44b1484d908623844218909073a0e8461989bb02921efc9c689c89087005c1ce83a118661a9c63587ac8fb7173415647bfa86e4b0a3d6c7730da910ae1ce839f084e10ac21a8bc1135d1e8e84a84ca8f131dbc569470b8e8e1c8232ec3dd220d196e353832c8c8f197432d87be8b4b1a5c2d245f78d2e0cdc35f45f38e8a1c82147c33f051d169619d94ac85eb1b6c10482f481cf1d8c07343b38ece0d047b64017802e134a1c8c0c51c01005e00b89a686b71dc42f380bf818a18aa012c77126b1005e012929f002e1bcc238839d0742134461980bf084e)) (q (ReplayFast.packedGroup 6 0x4e6208bc00d022d0fd600688a887cb003496843b7801a1c9a1cac00d24f909ae0068878845b00343ab41f3801a07ca0f8c331199a09ac77541dfa4ea49aa0cbd459044904ae0ce8ab8801b04ac0cb8d29001a1ecc69783d7189d065e09589cb189d04ae1db89cb032e077c1fa822d0d3607c465884a7025508b61db8033041e065c0ef83f50a6614dc09084050c8214d46588e05072e01e41f284871c1a040c006839504590f960cb83e48a6b077c68583f4880b077c1fa853307ca11c424d8499090e32c470f8e2321223834982895902061f3c704887708090f960908962876f065c0ef83f5076e04841f28d0b18c90f961db819718860f948c08cc6876f065c34d8c42832f077c1fa85331046065c6278c650afe01044b48c4907ca04ac24d8487191e31e408185350fa21f3c3d48877076e04c229ac19703be0fd44118c650456313a1f2c1df07ea121423d8c8f10a631e20cbc805001a0e540cb81df07ea208c29a89690ffa07c44b5820f0ae6334c1ee87c90fa21f4c41c84cb072e077c1fa84710936121c7118e0d12b2040c22b87c107ca1e0a4b5c3dd1a5125a60ef8d7b07e9201640281df07ea208c63889cb1c090ede1db8b9a92c7077c61c83f492bf12646f443b5904a20e41da47fd8ffa00fc01a8c488ffb33b40188c648e9309b4640474180725052280c57d1e9113e610f87cf0f9a21dc43e86690a9a4a8a258c5a70b562b220f3d25d007e12c20efc4f909ee077c0f38501155e257a280c7490e821ff227cc50112c613e24b3c3351755258e27b81df03ce258c0de4965946e13ec51744ff968213ec59c44f98a6613e45fc8c0309fe2faa4b1c4f70e921d0409f87210cfa4b5227cc9630a0a13e45fe496397e213ec5f44179829205e24b0cab71529257e299895d92b6300c5fc850315f5256e4ad8b0109f62be24adc4fd0a122ff2280c5330a02256c2838f3e92b72be427c8af4872b013c028839492b318e431d8e0d1ae636fa280cafb0a022faa350c6a30d421d34485943292a7138c83c4951a9ae105a317c7710c5d253e1bc83751495248e472892292930dd47a349478d0219c42b44945820611ec22a49438a7a0bda030c06119dd24fe0c686ef294924f6068802a927302bc0538152926b39fc2109102894b15f413984a518bd24ce081845692631b8c38f492f8e9a1cfc36a492d841e475a2ccc5950b3105ee3ea8cdd0eee0abc0bd446188c2192c08f4017802e39b2495c01717b919b600b866c9253005c9d34925802e4eda491c0172795248600b8dc88983005c260491f802e4f02373c0170dcd08c600b82308317005c0c54417802e105a48dc017252905fe00b817e922f005c9504915802e4bca489c01726c9243e00b93d6921b005c9ad490b802e486a484c01712c9241e00b917a920b005c5664903802e29ca47bc017290923c600b94f690a3005c42848ed802e3912475c017284523a600b8e3c91cf005ca0348e5802e4ada471c01726a5238600b92e4917b005c45e4727802e1c9a45fc017117d237e00b928e91bb005c9184153802e054a015c017005515a600b856891b705249b545d78dfe175a46bc21b042e0d2467148d58b522e2a468c1e526690ade0fe82b684530814114438d8ec20e32083c473020d233e3b090ea8c5317c4a7242e386f20b8a204c6e308110ace104862885230104148425b8566096a130cc9504c123360688d64918b00e442f48bb8af633a2421c57f159d1fc62b994528fc7127c6a747c784122eea3cfc205275d0b860a882e08f0b005467d4709802a368a362c0151c0d187e00a8c728bb300547314565802a397a214c0151b890d5e00a8d3686ab005465e4345802a399a188c0151c8d0c3e00a8e5c85ab005471542cb802e0abc0599290857b00dc59a42b78ebe437a15acff32a2102763b3809c856709c4869425d83ee283a013c33b1be5008e19a91d2800b0d14159800501660b44a8180b2800b086415385cd054a23441028217000a430c10c90f90046364c04a80270ed62682013c0b3056a09741ab82b706aa001418782bd12f2009c4e342bd81660b544ce4005800a0ace47282b2829b03244174005800a23840a6422985a20e3a0b7c76908510536159800501660abc10b814d0622159448593712556238c4e781ff0be205bc2ec8b88829b086c10c800525ce02cc157814d0fca0b2c4a88941057a16a44a1414d8ece02cc10d821704520b4c0a688c504020d045c4880f1136059c4668de1068e235ca498302829b08a4102814d0c5226720a6c331029917661988280845302cc46f82d104511596002821b0cfa157e1a6830288674954217c33b02ce2192114c9c7042e0a1c48382090eda0cc41a683472502273c1148978857b086c10c911506a643f2159c91d0436086400292e705660dcc4c042b3856625b412e82bd11ba02cc1698389868a268215ec2bd0712082401180b3056a0adc29583550eda0c3a1c4c2b3057a086c10c800525ce02cc10b8987125a25d40b88023054e0d142e689c71bce07ec3b585f105a6005486182b5061d0ace4ce82b3057a09741aa802285670af4059821707120acc15a90c287130974002910b0bce0af410480b3043626842f882d3004e0d5c888434591c20012013c52b0436085c3b693211026202c0ea80270f8d0af612e800504320a9c2f382bd06e6) (q (ReplayFast.packedGroup 6 0xb7c3c1811d062613145dc806f11b52a865468aa1271629661b98a58919f14ec431888310ca1fe43d78ce90a7e253c560865902d2048418382df0626233c9f28adc82d301bc0b44e0d80de383270fc5050a0e2c02458c8b116652b0646793e515811c1e3b98c37084e245c2ef85e512261894198833912b60eac38344e98f3a093c26284e90fc1384e63d83dd1cf50ce648b8331067248fa68fd48b0042531c68f4917922e53c2706c75f0a12493c56f453f8ebe14fa383cbbf1e9914fe383853e986f0cc407a80ad0ee64c0461b8e09927648fa19cc76d04124c1c69a8865059a1ebc19c4535818a14d26b8c2df1ae10f9611381eb042e1dcc61b862d1c52385400b83e50daa192c0aa4a41948208b24f1c2f313c5381e0d0844c9c0b096c71b905e9bf7192408f4df3859a0e82054c0a3015200aa6f3c48d060d377e2468c329b93137c28e4dc586f23d324ddc00513760c226dfc1fb071d368e27b8f968e471d1c39146a38d4626e26cfc135027600aa6c9c4a1093e3b5a6c2d11d0de1260e26886b11d71065e01c8196922b004c3c146a3922a1a8c3c445f98bf217ec4c14d7b83d60f926b9c01b0ff935961cb9416937704ec4dd4d4f895a377a69bc18b09dd34be8408f3104ea46b2694d37309dd347e3c183069a2f1604346436586ca046417b4d0b92a651aa279c6ef09e533ee1bf88dd005607cc08c832e99df062c9264ced9e46460c13a907699d31d7c95c4ce38776264a00bc7731c2a005c2c086d497fb0f0c34d86a517f92c965308335164933565618507166d07c60f8940a999b1ab42cf44f389e613d424392c4998f2cfc52f8b2127d62cea65ec2eb02a132c6002866d0e3d229601988a4995b3c841edccad07be0f6c8bf4cad9e3e0f64792442b88561342652c8dd069d32562a8855b0d19323e1a488d718f31dcc49294290c561b542fc894698e7161491d4c71803209324d0c363139d1a6e4d090950d3531ae498852698cb0dfc0ac86b103e60d9c11647a5849e1e941264c5f94be2cec4788b3e989f0f7478a4c4ba24e3c141ee911e9557418489382751e092a7e0ac86b1223929664a78a5894f7087462b83dd1b5d29be8938f0507ae44822f1ca7b153e29bc58d8aaa882f1dc42f18416989315c42b6913891d723ac7324c43971a38b23fdc1470ff650124abc7e126e613120f3c48503cd0ade4a08957129a0adc4884c398ec61b0a2bbc57b0afe15dc85b437186e21ba4509413382c204ca521c2c105010e561be822d072a290a61ac13900552ff62dd89469237028c48d4bf1a8be12aa5eec7710c5502fe3b880be977707740f780f0976b22a41264b6588be2d4e5698727031d2cd61f2853695db12642924ad381de03b40f94acf8d5e08b2566c349128e1b52525ca4b1d4a0f745b24ab78a4e148c2438736955f1a9c1a487888a6b1dbc29a40b38bfe0abc05983810ee6244c1164aad958625f45944a73a8361342525cfb11f6a0f5c75145bd8b7a290e37485689483335435685688f471e8c269445d88ba14ca51dca3513ba008c50c4a338a0a4a7250ec66d125d284e3768568941f1b9ca594a05822e4b12500caa7066a2ed24fcc9f9203e3b241e8902493f327e41ee83cf1d7d27e675e83d720311abe35786ab0ad11b263b782af01661b2420c866c93c7117c08f46cf8d921b3c11649d1943a278c9d68a40939f1b2c369822c93233eb44c88fa6939b001446f89ac81f307740f780f893973bcc26849c98e861d5431549c78d76463a4e2c3c109a1197677c89c50cba3bea4e2c3cf07a23bfa4e1c773128e265e48986d487370e6c4cb9184905f20bc4e0d103196d26fe74f8fa4937704d447549b393663ea24dcc9ad0e8a1e224dac08f1b0926ce07180df1e59241e0f181db121e06e2202c0050ee2241c3154325844e07ac2028325136316ec2b449af8f7e147a4d6c67d04a71dbc38f417f84a605fc46e81f293573b9c85183df216526a60f189a783b606f24d0c7450e761b524cfd089133e3b6c1ef908e933f0f641ed8ee4933706d40d781f2933319142028306932f46541ee8f2a92f7178c3b888230e1e25ea4c8c3dd1d41263e137826d1e65263638a8644931700c42d14989a1060f7476c4987868e51ca4c2c31b28e5260e4a3892e93030f9412a497f8ee61b942f18913045a17ec48a497b87ca15a24bcc6ff0e0a44aa4bbc9771f2615b47c849778ae615e47e84975833e00de01b87d092e7054c2624971831613c24b7c6e709d900de01b87a90f2a39ca0adc11502b525b62be8dce92d71bfc4de43ed904a20e41f6800b08a521fe01c8d20838b16cc0e247939bf6084c3c74001806e1e4c00044e989d223422ebc5750dfe21fc2eb4969866a0d045d749638c5a37ac07a415182a2047a4acc43526f1251621b83a091e349549418a04919315fc9c348a980be016c0f9460183c64a5c9138601084521e631c894490a700dc0cf925a8cdf165c3378e7e8b8f0d1c47843f787f20fdc2e384f0831b0b04a794061831a0dbc1b685db28fe1cda006c00d00c1166600685989047003446446cd801a1b322ddc00d0b75201600692fe8ffb003492347b3801a4b723c1c00d148510660068418890300342404757801a4fea393c00d299d1936006864c8c8b0034322469b801a4d2229bc00d210d14d600692448a67003468f4405801a) (ReplayFast.packedGroup 6 0x265c1f2864b01de03b448584810496238a3d6c01706921e961e08017043617942ef86af05d60bb4471890b11c2092c4e2859e8783179400b821b0bbe1abc2f386f10f4a0f043d6864b12161f8c17486831772132c0f88ef305ce16741cd43c18f4a179400b821b0bbe1abc2f3837f05da0ba448588e101ea189c7a5832d0b3a0f023ebc33d14351efe5ab834114c11e9600b831b25da0c7419885e50436177c357911d05f20a944588e890bce3824378c9df002d032ea50890c802f005c065828a8d37259c54b435b866a2eca00bc35b002d18d683a911904da3c722f1ccef03e514ee08c81f289d30cf44a78634892f2efc5344333955a2d0215bcd21273a49aa0c2c33314ed05a67a68b3a802f005c15b401d830a2b4a00bc005019631e43b98005003a125c05580a5015a4c441be80cb0b9a177c2f282a31226265c0f8853d002e1964213843d01de03b4312930309d21a0c11686d702d2132c0a9853a89d3148c3418b3b19aa45f479183dd2305005e0028e150ee61b549578016892f0ab4274889d003a032c98880f5087a2ad40f884e9054a189c1be85e50bbe0014489822d06c61b5c4cb8659075617342138f4b17720c0434184970a772c9452984cb19aa14ec262853f10c20ec45a38ed1163d13a606581f1177248fa230cc01258e3d321e0c4d114821d144ab401d803a0ade0658bb903e20ada173c5e308c10ade44e923e803b032c3b9801d0c564be45c882b7015a02543b994290daa18b42138c790d0624641738265119e25047db8910856f536c63c401d8bbe032c3b985e5003a00144cb82a3263e02ac05280ad0b9a17e434186310a4e4ef407780ed03e21dcc4cb868309961d5c0a988cf056e384c10e42b7938617e44898773045a07cc3f084e903160f0415b4635867a150e52c8a8c803b032c0f88bbb0c6a18945dc84270bca177c2e6877314a6007410b8913132e08b432c86830dae1d5c66a853f14ce2ccc5658feb16a1007606586350c4a2ee45dd8e93087a17942ef85cd0ee60adc00e8bfd0d3616642ad86830de2132c25b87bf1aae0a9215bc8c304ca270c2a182b68c6b1dcc06586350c611d5e59287d68c6b00142fc40cb86b6032a2f1c37906e62cca230d1371595032e00280cb08c2178c31694291392062405580a5054e0a14881834d158213442698153098a2b4c245848d29d9032e00285e301960d3c3b9892525f225322f1c4610bbe17942f186350c4a189c14280cb015a4c0c21e91030eae23043d284d09183089c0f580050156029452081530b7a2b4c12188ab830a238a3d2c34d0bc51d5e534839a8c6b11841518e290c6a4ee41b7463588c2032c0568a6912c62dda2f1c4610bca4c0c151931f015a032c2f18afb06f2300a2f1c39b28e622aa279c757152d11be178836a86730ce455b939688c30014237834d055a0a9426984d10bbe1794230837d01ea3d2c55a843d0c4e0a1452091030e8a0d8c262848b1bcd118623780cb17720d34534846088df032c1a787730da22ee45dd846f0bfe4c4497c910514d20e6c99c84a127ce2454183446f855a03d42138f4b1d262eec1a7863517721b2c36887730d6a032c55a89cf12a211c426385e316760a9449d85db0f3a093412787a50032006c2ad948b09e60d8c2378a4b00de3b747a788c10e81254619884cb0a4e1f5c152893b1a3e176c3ce824d0e5635cc262494d849e22ae49d8b3a8faf2d645308b4d29622b123abcc0315f652c45f54635887a22aa2dcc7611bea4aa2230cbab152e4ecc600445d8e4a24c428f42e7842e24ec4a640cb86b611740658c3705ce02ac052800504ae0d3415384d309a2054c23085b9144a0a7c0c2836111c618d418386770d1615a412182848c6b1234a148b648b73032c61b82e7069a2b02230c43d0bb602b43068ad312b61d2c64583390b623a0463d8c811a79117631682e7954230dc151931f0bca177c05580a5000a032c17386250c4e13441428153044e51cc0f587571482242c3a28243098a117c47142e7986e0a8c9dc82e71c520dba173d4af01f24ee461b80ad15420a8c98f800501960cc46f584d309a21174a3d895b08c22b748ec919d22120b9c84f90330b7202045f887d705f64592173c48d05f2338c4a8863523e20b9c8b24add84122f9c9dd876d1e8e43649f28949142221940b38adc99c71cf45b2cb6509892fc65f8830688c338a419c445d89a2134c2f28def132617f41de8ce328d612f4471890b0dce04e4179846108b930de15680f50c4e189421e8aa10bca177c0658005054a134c2688bbb1e960a1452091030e8a1d5c262890b26e6122c24687e106c60c1a4adc4f71a52256a5dcc005122d07d60fa8f3096cb51cc1424ac189a202ac05280ad0c5a0624a1489c9050a03bc10b910302a613149b98b6488bb117432b4aa1869a032e1ad80ca9163023415040cb869e00140654339a81e148a065c0cb122e30dc213877306624be419c93f1116248fc6f98b868673032c3b992f906711c1e0a984b700c907d68d683d7232505a608b87fc8197245c61b843d084e1dcc2e685df0c4a1794489870707024c7c9889105018e4bb406580b3054603c411386d71d263d2c0fa816909ee256c277945f0da20c1c24688cf9c3e1d4a458ce0d247d05a6198853b10ca1ebc3fc88cf0da22a840b488b1159505a60b48121060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375e48889288367051c6eb41ad836606b40f94abf86fe17a455f4e9f957a0de452b4e9ba38647cc23c91fe9d3324a4428859e9cc700142f488df0e4139760ce8fca9087210c2be8573239525464a882508ea339743a88e629d0309d43284e738fd2397413a8b129cdb19349664e679e62462c1ee91ac96bb50045ae4e5fa656397a285cac30a162d02731d08b2125397e8e284752395397685893f521192c4e90691c708f2480a328cb131e7a11d47a1436b8a7a19541b583690ca24db2723c5a90c390b3e2d482ce9c7b060c2774e399c7238f2722c00f297d38f61278bb506ca24423a8c47f08e642aa2f1c7450e9a1d44520440f8b7e103c2f14e37a1023f5c0cf8f869c632a0c1ba8a9c8cc7198c57d4e2d8a4614f424b4e2b84e209f4856497f8bba25fa711c3c90735387e00285f923b5384e7a79187237e0f5c8e54e0d800a31e2702c6e709e933d69e185e70ee2132600b84c90881331e4ff8c75886e2cea504c8cf265a300a4fece21269526cea2f86ef0ca9201e4d980e381c6039475040e19f32448c0708f0487870f0c1e28559100d27964f28c74900b12e440243db800a0f6c3b98a090bca177c4cb8773002e00142fc89470d0627f43184a0987b61dcc00b8a03a8ee18aa4fec8c308820eec26549fb94120dd44fe49d5a25644a437f9124937f00ac265815782ae38323adc0170c950f6e14083db139622721edc0171c260a247028eaf195a0f6c22084d126de3bcc3ad89bf13aa037c66349d58512381400b89fe8eb7179c00b809519ea27ec5048a0713aa280c3ad8433840610ca563c091158d384e00b82890c5a3abc220936f0c9534865019051141133d66908cf517262c62706c0d125f927a64f48379141137ee24e85269beb484c6004b4d9a6a2d32342c6730d0a15a26f9c0af014e032a413cb3b15862ce427e88269bdf083439380b09bcf34844ea4d839a420d0467a4af595ea0dcc5e24d7b8af2527c93449e5867a0cfc4f24d738bfe058a69ec29f06dd34a61819483061134861688a5a9a3f04d41db4cf585a22c72671c0630195335600783c88baf11d42eb40598e0201624a7d3190441035606a826a8a87253c2a1418f8036063a647ce9d00aa3c3a645c04f0cfd320600b84408ca74d3c3294c7b8d5e0cb263ac9d50682281a61bd3f12639063e00c818f115130d608a82f68cd749943ce466584d652322a3c66b0a8e1992613c20117112ff60a08c3497cf126c29349f38f0627cc17b4bcf97120e3c3b38c2a96cb2f3c1b98b00962b2d941e445c98b922c525a3cc0b168e51725e9cbcb06ea301a4e4c9c906f20dcc5e94b7997920dd46014a7196f229c25dfc57d24212d9e1768b6696cb1f842cc4b5f8e2a1c3c5654b5ba8a21dd42dd4b579b0210820ecc1e103b12d467778da4969f50b41844b478aaa250a272c5bf09c9133661384cc8a7700ac08ac1150a752cce3a887430da92cc669585611b052cae4609254964b2cf421a8b3a963f0ea493f83fb091213c2234c4dd08d12c5e10593e8962b1b9415045c58b9217143674b0793ba2a6421d8a9695d717a44cb4add85a62c5243cd013210646d48d3918d10d633d443c4ad78ede265a567c76f0e412b2e1bf8ace959346747de819d20652b1e5a78aa08b97172c15083d31b012b069d193e0957f17843578a6292b7256c16c8abe94c703143d9436186c2258ea4a82f6929b0a6c4a648a19142258c53148a1867e228255bc00b1b952ad621f8aad884a2a866c083d31c492a362848a4e94df1db47184a6194c23d345a64a6785a62c7a445cb17167a297c4458b2094c32cac1ba8b5094b31704a284a1b85b22ffa506c0c529a1277e03c819693932bac1ba8b06896312c458785ad158d25f65648b5716be25f459849c391ca0b224c9c6e52915263e8b99177079e45c24b3cb11264603142f5496386822d6a0b1c16311d9256e55f82cd15ad255e57e8bff27ca301a1b6c2e906da1d1488e49518fc224424a6c2470ad1250635780ca92572bf41bc8c068fcf15843f34925a58e33f42d48c8483b307640dc48d9800a24aa445c201111517de3b385f68d3b236434e49218aa62482481c6b1120523a600288e8917b001445e49198dd211ba329c1fd24850d963298364922b1374247855307f600842aa846c9223089c6bd490d8b3608b247fc1f72951239e1cb939491831d8ca04488b8be2222a458c01725ed1f5e2f788fe885b00f421647bfa942239a3d2c2ed0601192e506905287cb03540f94333827e4d2a0c4c333167506163258dfa817f43dc19e8184802f005c0c486a7017e1e9405580a506920f923d2c189002e02fc7a5925e8de329bc21ec98f1db209ec84141898312029405580bf0de2005c21e85df0bca0a8c98f800511ba1abc1978e7f13261e9221ec0170c5a10f405f87a589a2134c6f0910318662d242468ed687cb0caca5088dc87831f5c3df4189800a0ab42ef80171e9602fc2f280f5087a1abc197910309a2134c6198b491bcd02fe05f83c1191e005a08ccc750ba502fe05f83c1031102fe05f801707ca029410d80ab11ba02b41e0837f0c5a50a4569832d0232440c17487a4817f005c18d83e5015a0f0437880bf12761eb63ee923e8f4b51340c744818bb60aa21f2c2ad07831e943d680170bbe1dcc1e082a3263e029410d80ab11ba179435786f1065a) (ReplayFast.packedGroup 6 0xa8c16d80f9295e134c26884bd096e114c1a78e7f111e298c19782f90955114e151882e888733f41b982d316d904ae22182a3087e4c3456d834d0255110e095804b069a3a4c15285c10886114c56d459fa81a3d12229c04b000a245c095840f06920d3400284270662319c45f85eb087e4dbc3ce8e5b07360c1c2a18a6905ce04840378a6e8887012c0958349069a0a945dd80c5139e1b8c6c080c5087e0324212879d08862b6a1b6c15709a1063e16d94728257063c2298adb0256063c22980db0096114c63382850fea0d1c1cd825500360db2272d1c123ca0f3c8e7436d814a02b415184270b9a0cc44d383f30b7e2d1c75f412b831e114c002842700961734198812b069e245c4ad836d0736292c0ce89f905fe134426983f31bbe2a7a1b6c005122e3a4c7a584270b9a39fc1b68a2307e63d32095c18f08a6036c02587f514960a9426984710b823b741cd80d728a210fc42180c9156a0be44fc8ab70255114e002804b0702031c5888453069e139415180ef1daa51441228d1f1dad1396229804b046a109c2e683311d26103c1f9839b09a60b6c14c8b11000a17aca2888b111524dba229c00500960e040638b1108a60a8c05280ab01de0a1499194510476242454488e288a7012c58882350702001421385cd06623a4c3ba840f07e626441cd84d109a60b6c25684bd096e11c414c8f2f050a20dc0318239045a17aca2887d917fa0c1c26a887913e603f422988410fa608944c4907a881f4d1414b937e87e72844577854314d2169c595418f87e600144cf804b069e2afc272859f0546012c27280c5087e134c207818f16e5167e1cd8e93037e4f3c46f44e58bc2012c06285e9000a2d7c55f896708861a744a686df09a50fce4cf859f01b60fcc2cf8285081f012c15280ed01de02ac052822703d6001456e843f09a2134c4d38153031e139420743f3850a012c1518bbb000a17842f48add087e134426980c907e5167e2f4804b0702031c14289670b3e134a4cfc04b117a241c4cf804b138b39fc00285e10bd20d3c35782a5014a02ac07780ed194a33ec63089c51251267e45e87f4920f1fd473f82a31e9600141a78c61125222c41dd84d0917b17a40258381018e22f415188b109a64dbc2cf8d4c91df32dc417c2db0feb261c14243c591de285a16dd30d1e41033e9a380cf01a60f12025c4491e0e20bc7958f23089220bc368899f10860a8c3fa8297055e0b6c5bb8cb71e0e001464e834d0692241c934879d15824d1c99487c91276487425b84c700961f544fd8fb30806037c74d8cdd1de120be4178449196e3c7c783482f993a112479182a305b63c8c14b8b771e0e339c98d8fb3148a0a1415f882e948b29144fd80df1eba169c5ae8375165d20be69c8285143e0b0428b8d81105d327679184491e0e32dc0028c9d1e313cae1a687e485b7112465b8f0705b63c8c78f4f29a5b6454a791d30d088e32dc790c8bd2206154495a42db88920b6c783834d073d0b6e2248f07196e0b6c78fc98712a70a143f242db852e0a641c0844916ee32dc78385c1000a3c7c881810900c6063464e8421097a514416d87751b0234e41168bfd12a53c7e7838f19850a0e7a64ec5e9052e0a641c085c111a6042456e8063057e06342ce8b4b148212f446c87190cae1b7c69c8c9c81ef040407b4a8984d60c1a403ca8914a9038640380e09e2306840d18f7a934f03b49f74601884618044d34eff973a2854a82843314153bee0f184249d0f3a1c7124ef991824e4a772c23b00552fc67728ffa94a32fc43958a509dd722f473f4ee59d8e037c7be4edb968a3dba74cd133227611d489a469d8d3a4e3a221d36f0722110a744d30d1b0220f26ebcadb1d4522a672d88a89a9b0a6415180f51776086421f936f1a9a0d3c344831b115135362f4843f26de18244e786e31696302c41e48eb9d2623ac74443f3931a0fcc21284ab26e636022cfc5e904320a5c14c823b0582167c474498d94c61c642f148a9860e43545fe45cb97fa26622cfc98d17fa1b7c38c89988a7b0a141a594728a77089c0f58219057e08ec14c853a87e717a410c82f9028204e424e848d127a1c2c2f984250cae36041f9802b0492172a272c09500fe261c76b88a9084a1394a35853d17e1063e06286890bd203bc076800505f204e424e848d11c617cc32b83bf0b3e090c125818f069d347e13588e29703029c057802a96e717842f4800516ce1abc74c4add8e1e1c5433a8dd694fb089c0f58d1e930f261c73f48df92b60dcc46f8a7d059a2dca46fc2d915b90f965c082d317fd0c86454832107c90b6e57782e71a9a0b6c4f648bda61a440c45e93150585195e49488df0cad3b6628d81c08373078c0ed81b88a6f0a141a5853693c30b744f048eb826e04f44754ed1a636419c8a382751e193b26835915304ea3c4275fc53d0fde0fea75ece7f049a2e4402d8424957b134424683bd0989295e55e850914ad24f6066893c8cf716ec7d1822c88df016c211418f800a1dbc33d82271cfe07ac0c789110c0a1b8c2128c0b0022006420783210499063e11381eb0bd2001449488df1cc6094423785150a36063a75bc85119993a9621180cd1815377e73f8ddf1dad1c2e39f870a9d470e843314ea1822a1e0a36fc6df0be63a845b38bf09d43123417c865694a3294418345f38e7a17ca666c3bb1999)) (q (ReplayFast.packedGroup 6 0x2e1a046c2ad01de03b41428217011a08ec4718115060d023614282ad068e03bc0768307042e0454153808d00be238a45ac34d1a721c9445a9284947b005c5f2436d802e0db421f4a05897628124bcc70312f24572513d1550e02455a50bcb8f18312836635851e93f715e49978f0093f30a7415249f78fce34a208fd327023d2346642858f02d113ae89a91c70c2a4722047c40d011e13ac46846ef8e361bba4facafd05a62b42360c5a70d810bde8fc82f71eb527ce38b871111a115de2bb909093e330f492b49eb842e018c01549e18a122b824e8d19f1e5a0f5c8c8484d909a33b2275c4eb07f5271e2f184c4938b033c74449c3a42e33ea45ac73d0e8a22d49cf4919a43224623c6c0db156901c601a83a50f1a01c2154c01d055103ce00b842701e62f924d8c56d216615d485a456d8ae615bc2b690b692d7403479691a320fe466c8ce91a1006225aa4cfc5a71715246648c85689327238c7a546ed800a30ec95f86ed18ce15a24c8c22114da2efa046c1f3022a0232078c8e301e10a7e14f82a6865f145c0e04321800a2374190832e931334d451843cb8ee60f2a4bfc23926dd1ace48886b292f70fdc27743cb879618c2359c9990d6626c24b3cfcb1d5a09d47c74929925232ca4b2d50d146124a616e8a3c924314ac29785311819247e2848a36825719b44898418813f01dc095809e922f2a6416e89dc8f7f092c3df490d85a22dfa3f0c24f17221f844864909a94634a2483c965146113ce46784f291d73aec80982751fad239628b8a1e91bf397c589484d9c563d9c1398ee281ab531c06a81428ddf178438c8aea8bbb235c42644f98bba1bba1b0c70109f10236046836091b3005c50648c7800a270a31fc05b0c7d22f63028ccc8ddb1bb469e48a9815a2c5a3afc00512411a663af869882f708440bd414b8ed2052a0bfc21702fd059e19d81668e0f003c383487981de2d4a323c3930c8d21363538acc8ddf085c4bd432584360c92030c6ef00c113e62ba84f890871dbc6584417882e18b2351c0050d4520be1be897e827b1caca2f4137827a04dc01542b385662b22403c9c723191d463a88e731d02397a355c2391de505562ad86ab02a90ede11381eb076d1fa615180af01ed178e39e85e28fb3427c8fe8fbd1b5a47c2285c50b0ea5058e17582ed02c51e0e52d83411639058e2f488e502c5194632887e88d7b1abc482467b85323b9230dca3505ba30122e5c7630c3516ee4f68a2706e627da1cbc58303863b6217bc3d723a109e613c9144836728dc16e8c0681ef344c16389a901610206049834908a6001400e858303661b4c365923b0026172c35e94d10bd6319c3f382c50b8216ec17b81eb1afa315c6cd8cdf1a3636341cb808101ed172e1a4801d0b060c1c97584b191262b3a0d9c09306920d342298005003a160c3f2838103661dbc34e923b00260c1c3c18ab10e1506ce2f58c670fce2484a0188d881cf1e7441e8ebc812700742c1809301c317ac2e08deb0549024e049834f06fe1f642298005003a160c2f086af01c237ac91d88351dae2d9c76c80111252522c303844926de1ecc51488550962451a070c39f01270a140708347003a160c91d8011001e37ac229800528e6532c12a855918ce039c04987590892339c77f852281cf089c0f587130e321ecc488899914821aca070d3dd050a00746f580e10fb20a940028453003a160c11d867b047a089c1c083310b820a6416083070bd615a4a3f85cb0eb21c6442a844919ce039c46340e1847608f400e858304ae1f642298005066237ac33d8ce7041a089c1c084710b9a0c1c15285c1052e0afc16085eb28fe3a8437987590e32485422480e101ce0acc8fe91f1137a427a073c0e713ea2c2c0d98ae685673c4442640e78566039c4f842b3a75a2b9415989ea81c3294c2248a9b105e201c07089d0905f169c77c89e08fb34ce400e467b803a070415285c1221a1c4c38c867a87fb476484f910923fa0ff481946dfa2963fec23e91568cf7089c0f589811222247c16089988caf53342f5463f857e093229ec5f30cad148e786913d07ae451a229c3af0039108e09f84d285932fbc54893b3174d0b161be85bd139d06e616282c9054606e21f9c93d08450eae31f82f685b70b6c7fb914508f644c216dd1312582419a073cb0901ce2b8a095d2b3255903e6a3582a48127264c390404b8ae6372a00ec0f914f6007436986cb1e0e3c24025833101260a8c05682db189614f473f893b0cf648fc78384270dca375a049c04b01f200743698c4b01261b2c78384271e120cc421f80c9082239941528497069a0a5c1d58e7f1276209a049c04b177603e400e8f07084e3c24198843f0192104473289cf18961b94751401d81f23c1c2138f090096173419884d1097e024c0568005189610fc1de88e302560fcc1be801c82570a8c16d84531389024e07c812b00960cc47848f071896001426988eb0a462eec26884b7097a109c2e6843f16b60fcc064840b077a12ac0498bfc8a47134425b84270b9a10fc291840b0e6e0fca095c04b1d2603e478384271e120cc445e843f019239946258907257e3a8a07cc04b025603d41518cb705b603e429e8ada81f304ac02580f5054632dc16d8b77015a03e4a5783310dbe134c26884bd096e2d6c71684ab0fea261c17c8f408dbf012c0958cb701ea) (ReplayFast.packedGroup 6 0x2faa2edc579129d16ee1d383a90aa233522cfca0503e5150e40e83a48a2b14543c4453d97760d0a28ac6c70be504360868ad289cb00e466b8dd0895f00e40198e9c883f0b7421c80ea82f31db410184af0e9e1df446d841f02f1073e16c833d071d05ae0a4816a81d707fc03587670682073c075446f86fe227222fc80f250111061048201152d10fe3528972882b0874960807a8813446c960905e87f71a2420443f38e7e1c8a1e9c01728750eae23988c886d3197c97193f886cf320421f431da8e611bc12a4049805a012415188ee809300740168e150bbe0d34002828509a227042fe831d06ce23340248cef06d20fcc22f841486d30d3426882850fea167425f88ed13c6242a1b3d4d705fe0be41528aa11b0208f49f0823b1216283c1e4431da78e10843fa402d805a0d9c6f5831c86cf00b41be838106ce4f9c008948a86cf00b418ec31d14f60d961c0864a863b00b40dcd36703d5063e2f3801c82b728644ee93b31469024656882d113dd00b6016858105fe0bec198800502b60254151942d003a179c41186250bbe242c220930d0da21a3424d848b01220a143fa84d10b36063c26293df073629a45088543172616ea048d42d003a179c2c086d10d1a0014048890a831f3afc77d836882b700b42c082fb000a112422085e70c4e208c312890b054a1b44346848b02b60d1c142823d09a251cc550836282b71104048c6d109a20eec5a4834e805b06e40488005054637ac183801d0bce189c31285df0bca26642b4815b068e0d34142818f12220d942208d3909a2342c1b18425090e0474a2f937303b624f40de8351005a25747098edd0cba139440d885e82b706e40488deb003a189c3128999060e0a8c0ad8ed70882039c986946b049a006c4a1415b837237ac00e85e50bbe189431385e701220c1c002844102b60d2418e836682b702440dc8deb003a189c3128999000a177c2f2856908823adc0ad88c3069d056e1838413081616641df83650996056c52881f3133608321b1c83d084a078c0ed81e916c22cd20dcc091089217942ef86250c4e00140dc83ab068e0d342688a410bbe26641b1823d12150eae04884490c4e18940dc800507a60eac22089cf0692179c28a81c1041a0fea28ac0e709c636ec74489f90fc10fee1a48307054a18fc28a43d38c4a189c2ce899912150eae0dc80911d9d0db67448c7107f506e604884490bca177c31286270bce0014142836d0372076422083670692273c1b1c2a5060e26641b183aa86cf0d3c1b38acb0d5e31846c2436d88920a1419885e71c110d9e1a784d115960b1645e86e680ab3d8402a8eac853b297c03589fe8123001417c80911bd600742f386270c4a17942208367053a010c09f813514fa029c4df429d8882010c4658def0162519486481e103d21fbc2778425097e2c5209cc7650865024617c80050fda00742f386250bca0a942208367058a095c49d813906921b2c4e7879d01ce2a846c0809109ce0a74373875104922ff4265839b098a48a44e4413989a6134409c8141069e35cc6ef4367893a291c69c84cb0a3a14cc1a486e709c6039c45e42c58fda00742f386270c4a179422082a505f204842138331000a14f41a683490d960b1409f8135244648a42658367158e4dbc45e8425072a12dc53088df0ca20f743258e9886cf1e74073880509890b164e7828d003a17942f38331000a0834690836d058a0a5c1e986e906ce2ed44ae88271d6e2c642cf8de68a7b11043f6801d054a189431385e7084e001426984d1027e04e40a0893d0a7a0a34198820d069e31941b6453d8272050449e82f90a7a0a1214ec29d07a6302a29ec67b0fea2ab21b6c2e706d9145636989a11d410db65298f4d16b22cb462d8ac4863f0ab41a180ab000a0294652834f01de03b41838ed7063e0db44e14497802e2b6a229d13b1e2e0f748ad4343869a023219ccc4f2271090e116832313010236121808d002e114a121c243055909ae38089bc8487090c04684d3050a0294021813913d6128465b4243811a0ce414280ed01de09ac17c80050086005c05688e308c20074151814300be090c2538495123214f432b88788673023417c828501da03bc13580050086029447182a713d6017c11d8aa101da005c4d3878d0e9a3ae478442f39ade4e1444f87b118a50bbe39a8f38853f2fb41698b7a827b2bf421a8afa811b023407a808d027a0a7c00b8deb00390a7e3928d390a2a0d1c14294af116a440c4c38b57031d086e5c18b62827b0c1c04682ef069a0d1c1988017050a1fd407a93b9027a0a8c3f38c6708c209543768e54827b03d405282852772086c1a1935f002e0a9c3ba82f3027a125c14f836312220bc42b48587147a2c7c5e0413da772148c06d95110bb60ce417b895d027a25ea179c0170d662742177c0f5050a08ec99d80c70436095c198801711c60bbc08e82f311d211842c3849701ea005c917936908e225ac359d22112ad11862c1801c81c33d7c8ff83d723a902360468017003a160c1428005068e0d3446c80e10bc211843898719131a1aca230c08d050a0d1c1a680e1002e007419885f308c2261c6f58f4b1d71118653f858311b20a14113823d268a398c3ac8a530b9a109c00b8461258e198c67e85410b4e2302230c4611e9a005c5ff8a97267a2eaa070c017003a160c070411585a6))) (q (q (ReplayFast.packedGroup 6 0x87404a807b05221f2407d8ded012a1fb42a78dc7066e39e405181b70e961d0c0f28043093a050c07e8e6106a6361c96f8e3f0e3e14821aec0a30fda087419b835d1b6e11e45a8435d812a1fb403d83371b6e02543f6854f1b1a028c0db87ed043a010413092630f9e21dc28080a98de637ea051c0950fda153c10e833704c201ec02080a31b6e36346d4847f24c61f3c43b85010e063642051c33701463a1404a87ed04c2087420a847108f239a426584b706b9028e1c083730fda0874130809500f61d0c19b874b0e420f1400281eb05221f44410822703de010c20a83ab08e211fc73c81131d1e132c051870701510f165ce83c50a0a4b021b9c7550e8618c4315801703d6089c01687ed07b50cde19b82ff1bb631741ee8d24866f0dfc05f82ff066d0d7671983cf1cf50cde9d281ea85e7390c15042b1890e134a13fc4ff1675073e1a1828a82f3201c8b8415585da05520b1d3a91145050631c85a0822305e41b98a8305622d9467a8111066205e40fb8141069a4b1c1ae83471ade0dcc0b3880f071e0ac45b28cfd0886107c99e8a21044e0e420a0c17906e6044464283310cc6323467e801714420b5c4a2411185622d9408885e719fa1164963835d02f200141b9834104fe2f1434485a7039e321419b8309060604840a0855d05e6058c22141cf85622d9408885e719fa116496385a70682073a13fc459258e0d041588b650222179c67e83e1190a24940e7c27f039d0f860bc812708b24b1c1a0837305622d9408885e719fa07dc19b855d05ba110c5108391044e08e43fd8d6e866f0ac45b285e10bd200140a281470d7a35ba088c459258e0d740bc81f705622d9408886590d0e1a2457a8127193639bc6b7833706e60d04a408bc70d56240c358926507ea0bf467e8443200a198c4ec861311e10d763b1835d19f90cde22c87dd190a05e41588b650d122bd409392c70d0e19640fb800506fe0dcc3b3828f290233f45e3877111ee1ac493281591de608b41fa82eb0dc62d2c33c89c6822311641588b650cba52741f080170222321449287dd00de3c9213fc459258e05e41b982d904fe17d41138ef3178d073e22c92c70ec605e40fb8d6f039e203c44d938482230014184833706060ab408882a71c42258c471823b1c010f8618489fd05590cde002830919b20c0c156811111c507b62f485e1132d05e60bc8aff08b207b44f78a4d02f22bfc100801719fa1dac1988349069a2b7c6428147039e01bc9ae417983da27bc00b8cfd149a05e457d41ed81ae07b41ae844883db0ac45b293c3087233f41588b6503da32141f092c7066e0b7410285a708b910e621c8cfc88bb0e74219c34114990f861a689b90cfa0d3421941ed83da0cf452641ed84ae33f416e876b15d20ac45b2879f102222140f692c7124a0cdc21c862083db16ac21c879f05ba07b4579876f0cfa20444428813101218a430e8ad10b9a1084912893107c213dc36e8af884ff01bc100876b0b5609fc0e7445985622d944dc82b116ca19f4219c0050bd2178456b43378d6a1cd43b5860d066e3214492833f0d861fcc3cf43378be22b442f78af326de08e456f83370f3e203c44d809c82f310d4478817905b232120bcc3410eda0ac421988f102f235bc1698af7068e1aac56843d98cfa1dbc22e435d856233d45b242b186f22f0a149cea50c81096641a834e826709c4099421f8062039613a89bc800345b4000916707be3c6a000d11701ca43448398259000245bc2bc821f0f920a446e7915f0fda400a10fc21f22c60ac4839800122de15e407290d104b21f7c3ea883906ba45841e38d570816457c88080410b6a351c1498fa1000e002c94c867f09aa0f0c2a584ad08b212dc8b442b181ca434415891010cae087e000916f22da1acc839800122de15e407290d104b2087a0efc57903be0a42000c00122be45b41ee8f1a800337ac8398fa101ca434412c83d90002457c2bf829125a61f448808795158e1aba000c3d90b061fb44499339200645ac2388489033e45a408180008caf2b1c8b140e5a22e1a940728fa107b3037c78d40e5a22e45b4072861522de18346f5801d060503968b6865722be03941ec916681cb45b432b915f079e4584031859d01ca45bc35280d7079200b4145866a8caf03948b786a5222e3c6c06f865681cb45b4072916107ae3c6a072c6e901ca458c3638f1a81cb1a9488b83c722ce039478d46e9a0e6445c8b6826f0ae6457c91c87cd10fa49ac1e7916322c245b41ec8c6d22cd1a9678d916d20e6334c3e8879507ba1a948af91630d8e45bc6f5887f1f411b1e839916d222e334c359c7cd10fa46e2357cfa120e621fc8b146a587ba0f5c1ef915f22c20f1c8b3468d89ba360232bcdeb1f411946328851b0cad19460958f970ca1195e09586519372134a2ccc42717ca53f4673412b911e00142f485e10256029c2f38397003a02bc5dc844905460a2c2cc894115ae227465645999dd632da095c5e7072e007414585e71772339c1cb801d089217842f480050ca21a343b78ad70e1e22fc09586570b321f94291468d943e134a328c5e7072e00742f0851b1c1e1c643d14397872e1a341568585093e1942346c2ad24de4da233dd49d17b903a63e380e8872f0e5c99c46018c024a2a32ec73d2931195e1b28da0872f37ac1cb4651815e48f2312ca2b086e) (ReplayFast.packedGroup 6 0x337c01e800103d615f46d7859104be088c3e7887700fe3694a308d8d0c7605ec33384831b524f646d98d650026366a0bdc00b19be05ec2418da90d6a01fc1588da482f71ad40058cdf03d6346c6d7825f007a088c3e480fb00fe3694a308d8d05ca39d408087cf10ee15f40038d8f06fe1404226944f06ee4ecc1a7407f83d6346c6d7825f0016337c01e82230fa21ea43e48839000218e423e89bd1266496c37984d50a0606445768da880171fb400040079b5e0cc400081eb044e0df40ee81e504ce001c6c6800b00fe0a0c6c88d4105ce19f4237407f800e36340058cdf28c236946db856f0d76050444a87d30fe2346a005c33103d6089c17e82830b81001e0008007075a07ac18682670662089c1bf8db716661aec1418b26800f07ac1868cdf03d6099c198822706fe0a2452e8c56800329ec03f826109ca17541c0837d055238941468001043a07ac06b80c30b7e18540038c9703be32e2003c0010c2a0e041be8e2503d6098c10e8571072600ec15b8d310522065c72587c9000e002c2d8817a8b7f333c6a489df1cad0aa613082a909cb1d543a1801704c909860f5822707020a241ed8bbb0fc900060008d8900fe33241c0837d1c4a39446f882611a8652242728191022101fe04a85be800300041468a3900fd00061468001054917561c089288b832ccc23745bf800201fa2dac6491ad912f624d84cb06ce104411b849b096e12fc25e83bb0b6a26bc5b785bf27e61b3400284490e221474702858124cd16fe24d874b111e341a2dac9f31a1916863888717122115fe2c088e10d99159e25b949a8ac31dac6df455d80da01bc4ee409781be025a2a7c54f0342067c7d6454f9cba46b22a5c10313e114f60d0819d1f9d14de16b8a208a671c0c82241198aea0464334452187963f740188ee089ff0d2432d44fb83860c22009c915091e48f40088013166108be2bc822e8007000c934446d8772152c45c410d821a5232231d44f00122292230c51b0a32195222ec7170a4d116608785270a3e134c3b78930821f126c5f387170e22336c116410d821e0434622444398aa213a0e2c5790389050e2b381428873179423040c3802e030a210c5370515107e29586988297081c0a5441da5022f3a20ac20b12350e6e19d87fa8287156c0a1421984322532192c34d13710a0600b82ad01860a92132c631005a18aa12cc463099509361a3830906021e940bb87eb1a2e154c91682ac82f3005c51440c3818605e412c80c305820a8c7a58e9304ca093414c85e9070210542e0821911620c943d9828115ae134c1848abd17f90a062f4801d075e0e9c7678489098e18cc4e2417982f2030a132c5c1221a00740618415052e27dc20a830905160a8c061872905320a5c2e0910d083a0864443824517fa149c0f882e70a16399a126c24d018509669b78366849b0e0420a81ce82f30a8c94340c3882a0a8c12c826501861734a1881f101ea109c44540c381861704151826501ea44342138f4b04b2107420a828d0542004400c81f105ce0a044be8179049a22748bb83dd1e39093606182650b820a8400c82a31e96105420e8259221a00440f882e705021dd44e58e7f049a0cb6a26895085030a0432d8e7f07350a065b58d29098e156c71142658516096606185c108c217aa061c2a3082a170420f85e9018614f400e83af2476004415086e5159e0962061c2a301ea109c20a85cd0606030c17481f10516222a061c4150546107c2f485c11c4a0a8400c80c301ea109c7a5870b0be61734458842508420a0419682651115108673f89051211107e20f849d0932007477443258bc60c9220fd339003a086437784d2883b04ac20a85c10bd611844dd94f0882b29642c087150e1e0a8c5dd85c1043223645208a8087eb1f7455780be87db1f8c00e43cb806600f476140e9840e4d8407443bf8ed61d84603414d8c0a10741dd83bf029a10841f687e5079613421f6c605083a0eec2688605083a167468a408b9ab613742b0808b08da341408b423788160d9a04dcecd2096107c04d8ecc838b01e478081c50b66139428189fa81374004825809b1f060f5c8138deb209a18541ef8237207231b481785b30e923f9204dd04b005e037c1f6902f00f2026c3ca87d119a63f921f6d04b1a320f5c1e3902684d3274c51b42379fca3fb4134804f0b2200cc2b98d19084e088c33f87c90faa209411b8cc307ea3e0c1ee9021008a0f1c1d48deb205e11c4826927f0912411c8208e8d09ae2c6c1f643f59fda330c019826904461f3443e87d10f2a1f244128d190ae60fd48268415083f0f748104415878e175481743f580663fb413482230fa21e5468c83dd2042160c9f388930022411c1eb9027202e492c679902e87c3102ca3d40218b7e137469589d7004211b43fe85550e32189ca2e43c58bfa14ca1b9d47519ca10943a28738858b0b14520435d8932012600b804880bf089c0f5946500b6017c4cd4337946a27742fa8a2c864b244c26841438d52283a07ec6d909f633a207ccd8101f102a693283251de5028e4ea8979144d028619a8bb680f706dc392400181463bbc0f5835d0fda087404a807b05221f3c43b87d1104215fc02080a3036e153c19b874b0e86079407e80a9000237e437c83531b164b7c71f8e950e3e13d40508890815315fc23c80a9173503f60f5835d0fda)) (q (ReplayFast.packedGroup 6 0x3f607f808d073e031ca7880910d6a0d3c09b81490636058c07e4149927604de19880ff011a297c1cf80c729e204dc08a923f0d3a26549b1811101863fac7a38da3166d03fe0a4808d01fe0d9c98040ff802e05240a69357011a024435a930d01a60a5c29b87c70fba33d42d68017011a4e6c1b4937505ae03fc1ba894913de3d3427b8a1f084e49da0a6c017012227fc59d8437029a1a7c52f414d829a02342ff8cf5011a2d041ba8b2905d205d20a6cb3b0122052400b89ff0ece5074432889b086e1ad4046889d16423d342fb8659260204041b38b41261a0dd414b8b2882930524048801726ae1dc439d808d04120cfc16b8a3701fe27bc524853706ea0bd44a48f6f26ea13dc483880f1a023444423844b145a12cc4ee4149811a024435a87dd002e27fc3b88b410e7648fc5248b2906ea31d40b440f9822a04dc28480f8826f04dc561411594362cea07ccc0705b22d02059caff179a30244d289a3271102460488b3f01660b5c51a40b381222cfc00b82d91809024604880b3022a03e209bc2d915f9045611a808c81f303e40598017011a0454304836717ca4c6a08ac08d018e4d0c07ec111087903e60598a5f011a031ca788ac303ee2d0400b8b3b0a1203f430480f90b1e2cdc6ac812710c61edc0148b29247e0cc4a6480be81fb2d0404680c729e22b0c59d8509002e2cf43ae932326860a3459481890c2e229a07cc0b3011a031ca7880050c0e180c260892f066248fa059c08d000a03e44ff8b41073e17fc8ed801f084e17342f285df01661b5c10280fd06ce2cec986936f05320a8c14b8b2906ea38645198b39166e0cbc3738249026d03f607c8b41073e02342ff91db084e007c2ef85e501661b5c2e68ac306f2430459d40f9873e02343b985ff04ca07c2048c0910482024407c839f011a4c8c061828d018e4e3ca7883f5022203f459e8a5f15862ca43b581f702e20e2c405880106be1b5c4d640fd811a4e3c06394f1022238040f883490f3a1bc2048c08d0bfe024407ccc0505b22cfa048c08d0c0617fc3038747000a287433680910bd212c400e40918e8e26b2046c00103de08740488d3b12521d9c07e834101f2060434a8149011a0a7c5dc89f5050223fc055865906862daa07cc091022a0a7c046c00101f20874048892903de1a24046828a822b03f410e80911a760d043b38929022a07940a38bb913ea4b841f24115812224a408a814c83cb024410d41158122079428383e481f303e40488115180d07960c8821d012234ec07e81ef0766510c088418197ee0b4c5be414d977227d207ec09129cd03e637980911252087469d83e5177203e41698a990682255a07cca6b29822b4205dc5cd13b5024600b8965002e097c12680f901fa179c13485cd03de08041a080bb043a4f940f28091086e04fc51083750db6056c2dc865927c503f600b81ef04be0d043068389043a036ca14862d04822594213826927ca3d340488375055a02bc71081390b8e2e8a07cc017049a097c1a080f90c5a10144b2842703ca09a207cc017049a097c1a080bb0c1a0e242f3826901fa0de404881811dfa242c4b281e5084e28a4714814d06de03e415188e481fb005c2f382690b9a259412f8767049a0d04100838b102621a40f7821d01fa507c130893f02b509864868a2e84bf08744f340bb8176005c126ca6b05a2277205dc0bb002e097c130806b13a607fc10e81ef05a2279c3b08b7b0682197c2c98b7d04c61a5c5b18159068e093419582fd1e4d098e3b083410b262df49a686fd028e0dd45b1834728362db2130c0bb04be274c0ff8017043a1a3c03582d113ce1d845bd83410cbe164c9a68b7d028e1ac45b1425f83de087406d82408177087400b8a3514560d0410081ef01b628c41208a371bfe0dd42d280bb1442286434a8347283628b2120c5e717b908ce6b3937a843b4c940f741ed869a0c9433e81ec83df1d6c56d41e59e9a0794168876d0412005c325837906ea02445b681ef264a2e120f7d42b10ca226c0f786bf017619645bd813f14d64f8c09c8b6283df1a5c34a8b6328862df20f5c7711405079600b864b0eda08244ee925310ca0a2c1a3834d1432059c4f341dd88160f0a0dcd0131fae077c80a88eb03ca40440f5900d03723ddc0e281ef201506e60f5900d03ca40447eb8ebb006623ac0ef90150af2077480382230f9a21f4a16809b0dfe49040dc900a83d70f7c75d41e59d7607940ef901503d623ac7eb81df202a07bc80585b3043a08cc7bb421d83ba48bc80341ef9d76077480381b9878e06e20f5c6151fe107760ee8eba83cb0f7c80641dfa026077c0f28deb1eee3fc475d80df07be40341e3900b1fae21fc3c8881683cb40241eb8eba83bf404c80383dd1d7507761ee901283730f5c8044197800a1a9c1939431279a09043408671142505ee14b82c7058608ec3a38c1d11560dba080c5e70cf501a60cf87ab0f2e1f4c15e812d00d225b203fc3d30891002e3f887cf10ee1aec24186ff0a8d001ea8485551ad900060dc800106ca0e0424b800183d6346c000825f1b5d000600086b5000e363c0f5822706fe0a141a7400183d636bc2c88d1b0ae6002c66f80071b1e01fc6db82fb1b1a00f411187cb0ef616bc3e487d5020200042c2822703de0774a1686d118ae0a144578ca1009e358c4aa8a0704261ed203fcd1b0016) (ReplayFast.packedGroup 6 0x7ca086c2dd08762bc207fc0010b3d03e600081ab1b3e06c400640e383fe188a05bc2011abd02ce2cd87be813b0b64533409195aa2d32046c17917c9009e000810c804b080c0fb8afa804720fc2d3843505dd007e04680230bfe0904046809127ba03e4013808d0122089c11d809d0662023401185ff002e009400f800504ca28ec3ac922b040a0e2c6cf880f0ff202cc102838b102621a42ff80170a823d1c21380e309ee1fa431640b398022a5ca028baa813b0e141c38091011a08ec01185ff002e009400f800504ca48ac9c18b791b3e02cc718809d179a0dd4604409d885e0272059cbb106ea2e8a04ed25521b2109c27b862d038226a4151930e8047009400f8091011a03e45dc89170402186c3b3809d068e0604a0280230736059c45987f70242219444c85f70cb20a140498307055a289415380af0a7606d43928bd316f218649c9409d844e009e1428090804b0454048401f804a009c04e817b15be2ec4059801f25f502ce19880f8803f204c4348027013a05ec00f8017175a25645d5409d81fe009c04e801f002e00941df808d0166049c09b81f702e205145d88baf27da2ea436d80b70a5e1a54409880b03aa50e440081ca828b03fc00f8017004a027401380b3024e04dc0fb83bf012202340a2880110160e2c1988148828b007c0468091047238043a68ed5051a049c00b8025013a009c07f80b3026e05c41ac82df068e0ca209bc3bf0122023457e8b0115be2bfc57b820112fe0d047b7852f0d2a2bcc9ff880a824f007c048808d024e08e476a8e01068e290a093c027003e02440468169174502ce013801f012202340938169012202340598ba2824f051407f8127004e027400f8017004a0efc048808d026e08041c58adf101608e46f08801042a3b5209bc14501fe049c0138137003d05160138025012202340598bb0826f024404692fb1026202c434880126f60a3476a8239175e09745d541278122023419886ab12d103fe013801f002e00941df8091011a293454c8a77153a25fc11c817b151e3b5454d85310bde0a3414b8a830db64dec4008803101621cc97d869506621aac5494027803e009c52681fb004a2a7400b809d077e02440468169150603fc54d8115869a03e207fc01715320c2c34b8b8d01fe202c9e940ff900202349bd828d261a4c8c54785ed2971009e04680ff0536024400f8335002e00941df8201013a0e2c40787f90f5e009c0a38005069a04547008227047a0c4c4a382df060a04846294115802e182475a828281ff0cd400f8017004a0efc100809d0716203c3fc808d1daa089c18982df01224c8c3018607004e00144a3855e813b007c048808d02d20442013c3350402007c00b8025077e02341c5880f1016226c400802726de3b54700828d052e17b407f8697022a027457494b915e5027600b937b013a2f2a08ac017013a301a07fcaff18124dec5e64027866a007c0a38017004a0efc100838b101e1fe4406888310261eec405822700460c4c18c8aff18120b7c39a89a5011a031c1578163179a107c6004025803e0244046800502d20444012899507220a0414680c3044e08ec04a88e3064a009c526802315fd009e1858c43002e03fc54c8a9b150607ec9e9869702e2203c409880b004e1fe43dd8801028a053c18a81a526822a4c16f8121152a11940c340ff8616310c00b81f7028e008c07f8bcd02e2009a07fd3d30299009e407880b0ff220043978318804b0234048801f02d204444ca83910502030c11c8095064a310c5d18adf14ee2ebc0b881fb1ede204c3dd8787034a13dc0938f97174d007e048801f01f20d1c0c08025011a007c34e8111012203e41a3834d004e0b740ad4027812203e448b834d02290096012801f036603fc07c8091069a245c0138a19267e28d2013c01f012203e448b834d004a04dc16e892b0229009607c83470121007e048808d27ba007c01381ef02220234012820881670d1c3554027804e109c0f7801f0c1a023410e8025016508760f7802702220244046821d152e4ecc5d5897f06cd0876013842703de044404685ff0c1a087434f88f911fa2a0c32982411539087652683411e8d086e43187b710c220041198d6a804f024404685ff0c5e07bc088801f27ba310c1048f471802024476d8f4702b6203c3d780268413310c5a2809117423dbc0ad880f10261ebc434941f004f2a5c0138baa83df02342ff934303c607bc7148ad883df02440468a250c4e177c2f285ff000a0a5c9a190dd03c608f42b483950c9e0dc200fc091011a0d3400080050d42007c3b985ff0daa1914485823d05050796000801f0bca001435085ff0ee608b414b85bd047a43720c4c001139d060609b8a1882f702441a580f882eb1a1c2b44169818e00140bd414d975a008c602414992fe08e44438367251904de16e8bac822b4ecc60240ff95fa0b744f740f985160242059ca3501663002048c0f9084e024435a87dd01fe045409b8f4c81fb4c341b340f9826e03f407f80910d6a02341cf87dd018e53c407c91750292030c8bc86350c2e2cf20a4c0910d6a1f7407f813701fa023498686350fba234207cc0ff073e4ee404680c729e2024435a87dd022a04dc14b92bf01f23d1a09bc0ff011a04dc1cf81492772103a0a4c08d018e53c4088413781fe02341b3844901924c34a7882970221)))) (q (q (q (ReplayFast.packedGroup 6 0x20a4448403b800e00846688c9901f633040238cbb0b660f9c412887b007503ee0208007004233441218479045d011e0038cab092614b429584dd0d1a374c64f836b194e0d4c5ea403b800e00846688243254632aa009c00704860d54009804701f60c3c01d86c5090a3bbc3c2417988e24da207dc479245e1b12023c013000e0d5412180470d8a03ec187946f10821f4c9b484a70f0a21ac1ab40fb8026001c1aa80470d8a011424783a8808f004c1218021068a15d429683570082011c18783a5103220941f3831109ba121c5f44047808208ba009c24300420d142b2801300761b1465f885b103e23241ab403b8486001c1aa80450fda1e141d4852d06ae110c10a4013848611d423f8483061e1b141388784800f011c1218021068a004c2b28357000e1e14241825e800f1bfc12686c500760c3c24a80fb000e0b5207dc5d907ae187a009c047048600841a2803b061e121c1ab80130d8a03ec3c28113035a0c4423484b705aa0f3c2ec401380760c3c00981ad062103ee01d830f090e15d404a852d0a5e0e8c92e848504c2206440f84dd1ba61de407d8877182610a425b82e5287e0b541328aa2807700ec362892712be159201dc03b2611011e1218047040a00ec984817904d10816102817982f214ac1314271892a49e2102c267040a05e4023824304e23924a37884110761f4c42c8cbf1c9a35e467b886b1a6509c61338179008e090c1e38de904e251bc420883b0fa6216465f8499094234fc4358d0284e338bc73883d718ed099619d81c703a21cb402b88b3280a0f5c9ea426384c62faa117c22f28dd08160bc8243008e081413342638a5a14bc2958bf508b62fe2102c531195220b442d8cbf0a5608140d68d3e840b12645f541ad8a6232a4a5a883082f311c412180470aea00842988263040a05e413281ad04e20d9c296852b081a300c5fc8937045906b629881ad04e312a470142658486011c01d930904ca09a600f8da680af14c4297805684cb08140bc8471099612dc02381ad048615d429884a918de0f44713417982f20992102c17904ca090c02387010de6098c23883670a3a081426e8237081a138c265852b1866134c0c4869b131d081623886f30a4e343428e83670a5e14ac1348bf506e6372425d820504121122134c4710de6149c68683670042104426584bf096e08246839249089108e672483c707ae38ba0bcc24308fe11d424181791c161fb467f4179808e090c37f85750a6208e413487ed19e20f1c0bc42698a5e14aca6a8dfc847309a469386ff0072365c63191cd07c614c4297805104da0ee42a4823884d31fb468483d7188d05e62548cf6808f00840bc8e1d008e098e2388de8808f00840bc8e1d04d239041e38e59008e257c741404780f2008412185310a5a098c1f48d0f105a011c2508781247a51bc2aa94b684d3008474583d71911098e03c85310a5a51141314179848615ec01082691c8209c473b84b704e639640bc8471099509ce25b840b124109c601082691c82090c2bd847902f208dc72c426980420f3c74541ad8a5a14ac26e8bf8828b12740a281ad25ae12e426f812684cf007c6cb4265803e36aa131c52d0a56143a130c35506221b142bd848502f10936296852b117611fc5cb422b8912330210ac489061d05e674888291b8105960bc821509c61b9c26f859d02c9008600f802083bb12dc0ee4021849a090c6518d1d0afa00e41308dab1562365c11587090f921f4441288211d220e946ce847108f200846d34261a25a365c2c19339038611c4670825f92ea21aa12ec25d189a09f46a2425d84e609c4641424f88fe1214681424d8546090c124801f1afe36c46f58d1d1b2e010442f87c9104a354c6ce83e1079e3662124c01f0e11090e00f8db883e74c8c0e7824e82cb30cc0f940e380d6038c3cd8164847b1bbc28a402996f608f4014424184320d3a11ec9950186031ca7883d909a500a601480c729e22fac00b823d154e0cf4582423d8ea62a44014833d0e1900a60148b36843700ac232897080532dec0148169018e2ee44e481cf01431a1c33a88e880532dec9ee8029132a030c19282c880532ee45bd93dd002e00a45008b0480532dec5dc8a5302d24f74014823d0436090419a89e1014109065468aa884371dac98392d910c2218c3db8883043624045548a79149e2a1420f86112831086e4318883066a02845708ba50436506211ec35b154900a65dc8a5302d24f7406b93d3101e204c40587af0f76200411e8f47136e2a945818c1b17a22ecc014937b0f0e02dc018812300ce1e4a11ecbb90ea5086e2e6821a847315e41bd42338dbe08cc7fc84750135088e1118990846b429c0cf8fde84671b7c23b848322a1022e142898705150006000808a821f0004087422d80021162113c0010afd08760008c3480430004010421580020b12104c00127e5081600083c4839f00040e7420380020d0a0ffc0010cc907ce000836283df000412141d580020c7a0e5c001140906ce000832081ab000406a41ad800239b20d2c0010359061e0008420830300044cd417f800210520bdc0010b8905e60008a4082e300044cc416780022b4a0b1c0010d9d056e00084f8829f00040bf400d800200320a6c0011045052600086cc828f000439341458002193209bc0010c89045e0008116824f000411641158002) (ReplayFast.packedGroup 6 0x2f8c00a804104921034023c10f0001008625c8126802b01042958afb002a008400f8dab033e3382020c01503820924000801f007e12f46cc403f803e01046d84015800201c4a6f803f0a6214ac5f1899d00ae005498b80470c921a1c428404783c614c42958be3000219246b68424802b14aca6f803f00ae1cac5e4804717d6048400086590e6607340e3872d1806014402b801f0a5614c45f194df007e048400a81c703a2074c99b8747152e01cca7480e3146101ce00085b500e1015e295899d0a622f8c02380730a4e015c06880cd1b3d015e00080710c92011c96685310a562f8c4ce80730a4e00fc09081a5098605642128bab10a21a0402b407380e214ac4ce853117c60004324871b0e2e05140b6885080e3011ca6f803f0242092400085310a56541c5f18beb00e201cc38884f503c612f4a3a842480e7048401f94df0a56011c5f580710a622f8ca8382490002149c25e837280e31cdc2958bc90002196439981cd038e1cb46ec8e3d180601460288afa807f14c4295803f17c5015e2958c01000219640e3872d00ad00fe124840b007d015e6288a96807f007c01f83a31e1101461bb87bc808f128c0004041879e00fe00087e304cd00ee0178096806b11dca2340138c86042ca4740098fc60002003c4bd000314b412180070002004c0048c93006a32646658c4119a61f2441c83d7196a0ea41d3800f0aa20f2442784b7198100d60038013000208ac00380130012324c121852d0359008600f8ca2802700040bc801300020084121922f26d2122401a803b007e39c473b8e6b18d208e201fc24328de21043e98041007e516c73e40418042352c6698e8a807f090c000801328aa31a46a28d3307ae0f1c696403b806a0004009922f001200841218d0f1a12340c63483d719ee0f1c67840358012311c00093690002090c2968261298900263f680018026001c0108243000200240208035007632bc70e8e11090611d46758e0b1a4e00fc3e492a4807f1de4412803f07ce380a01fc113119607741db8dfd00ae358201dc035008200040098021048611fc23c8e831cd634fc95287c9104a0f441f3803e806b01040288035007600040288041006a01c401082431d064a9402387c88077090c2bd83a5103e216c010852d0a5600ec28687031bed011e1e8883900e651bc0108243008e00ec00f8db4808f004c0108e831cd6011c0ee8e4c80e700841218e3500763902038c021048634fc01d8d4a80a3002400080070042090c296852b195e387470886ff18d2380c02887c910ae14440c888cb014a33aa028c007195e090c0108e1d000238446348e030dfe0024296852b00e214440c888cb19d6014407f889480e3090c0108e1d008221743e981e680a3090c41c946f1c161de400980211c3a00047088c691c060104675805103ba37f2028c5310a5e0144236404198c60004121804108fe31f2020c00118fa01c40208c4c80e30084121803b1911002610280090002004c003802100e232bc70e8e1119d603b402180ab01f601cc70541e7a54a349a07dc2430dfe15d4a378839080102ae000800900e2004c0038caf19d603b4077847129e207fa038c013000e090c03880ab08fe11e41278cc51cd6010c0768072815700d40098243008e00ec726823707a238d201dc57b007501c60108d0f0042004c0038cd1008603b40388e7700e753c4864407184860084741847f006a15ec2a2946e8013035c0008021048614b40908205006202ac0b080fb0af6093c1e8854b00e636d413b81e7001201c207dc2050156058406b8243004238742ba80011c22120c6cb827708c6349a055c205002e000401080ab1c3a37541018d971c2e14ac30a827b16a902ae01882430242093c2bd80210a5a0e9440c883907a2213c1178073848615ec1d2881f10b6004c0238cbf1cd600fe72682731c6900ee2a18cbe8003090c010803f1c3a00ec0008de30e02001400980fb19d614c4296852f0a56365c05680a7015e01cc6088c291846145c0a98c1b030211f449e84651c1501ce010852d0a56146451f867b05ba3092000c03f002600ec07d8ceb0486008470e85750a5a01cc6318d27042a149c379824d0f921f3441c887d109e382c0008e030b66174c30680ab0891093601f824312da09b46cb4215807e004c01d80fb19d6090c693852d090e110c7054073807e004c01d80fb19d6090c2968073090e382c427884101ff1f4c052c86b1a4d01ce00985270de600fc01d8243004238742ba85310a5a085470185b301fe01cc1f7882510f60294116cd230ba503fe009851f007e00ec07d8ceb048614ac05880ef01da365c116847d1c16138412c80fe845b005c01482af142d0856009803b0042170c116403f8076004c01f80fb836e1274013403f8026093411b803f188e0f44678403f807e090c296848501f608541e88c7704c3110c6264215802608dc121852d042a110c696424d848614b4126826118de33dc1e884851c4e098c72484431a65098e297852b090e12dc60a4261807e14bc295804726122fd42428c4719fe0f44a87424d80423224117c3dd1d150856010824319e238bc720848501f6011c713403f806a00fc6234205803e316201dc007195e00ec64980070042334401f8243090a011c65d852d01f633040d6c443193103ee296852b090e137460b404787ce)) (q (ReplayFast.packedGroup 6 0xcc457d801f005e2dc457e406d949a00bc57e8afb003e01b456f8335184e204c434895880db2bfc5268afb003e01b41d08af1067a04440cb8ac280db04f4017cafb002e27bc00f802f06622512017c06d005e2bcc2fe943315fd01b657d801713de007c21b8af1022200bc57985fd040e2bfc3b9891d0b9a20bc58085df0bca265c32c81490d061b5c467853e805f01b400b89ef15f610c43b6820715fe007c2a08af101ba21844338111252620cc9198351275600bc04f81e515a1027e15d809f080d034600f83a080db005c4f78afb15861db400f806d01b903363b38c0e8197030c99140038afa18e4a8a84d7111a225441c87d30006115a059c01919c502ae1b384cb0a3a1bac0b24021902a0082052c0131c19025e20981808127004c3b984c88083018c02040918af225b437f931880f7005428e4073a33a468c8cd907f00b700f402d405f876a1e3c6a840319ffe453c018805e80e33e4c7c08fd5242a016c7e3405f89ee08cc7ff915d00b641ba02ed09b205a016e4b687d10f521f2441c89bd109e140c92d4057a296037c7e1405193de247c518404789a611c400f84088083055c1b3403f800a238201ad069229e4504019946880030004437402b80021e2a013c0010f31008600088748037000443840158ca2005401387110e2e146c28c8397031e006c5dc8005055a388405781b7035e008401a802b0aa215642ad82310fca1b2420c8923194a0bec356811e805700d40138397031e0ab40d781b7015e0a9c71080150e22001401f8ca50302010414d802b059501061cb818f004e00d45dc801b002a1c5c50187e4807f05ec421403580420a12015c18502e900860138397031e0ab40da81af015e0a9c71080150e221c5c00d8bb90b42017c01582bf01420082015c25103de061c06d4027872e063c1f98bdd003600545dc86750d0e0bfc4d48027118e254a013c397031e005417d92c905fe26a415383f317ba006c5dc867d004e1f947128987173a2854a828347084a282c90e8138804f1a1c33e8675004d006e00a812b0ca2006c15388ad1b020fcc371841b02c61a1c17f82fb13522a8456380278142090200dc651002a0bfc00a867d02560a9c01580a7015e3bd43288397002a2ee40028035008219d4343868905f64b24013834f194a0c8c10c898728c61564128801b0cf235da013c257068e00fc01380d30141009e0c6808b05e6009c21240418256101201ac12b177207ac5dc8449002a0e5c49d8599006900fe222921d006b0b6c0288b68805704ac156402780ba3c2200ac65102020054a5d80151772024c3924015869a0052010c2bf029d00563288015055a179c5dc8081055a00560578101004e0c1c01a8461036a146c010801517721bcc0c88081072e029c1538577227e00fc02082530dca08749cb863f0055010600a8021004e0c1c01a8bb901020cc428d82a7072e44fc01f8577014e118427b80050de6064465281810c7e24ec01587e5012100ae49d8ce7000a0abc14d936f0ad211142c4802b08063fa45388fd90a42322a01fc55b139a0d3a01ac02117721c942f380808057419c7fb82792291009e095807a8043005418481b7026a04fc18192eb159e134a00ac005002a00840138309010606dc6cf85f300b6032a013c021002a020c0ed81e31772001401381b7026a0be448785f3127a06ca013c3490042005404181db03c6001418381bd05d6146428d802b00ba1332010c01503d2076c0f180431dae06f427f94ba802b001409580a7015e1c9446e81808027004c00a8e1e80271b4400940158026160498180130da2005400985810ee6005c15183db02b63bac01080270d06149c18081f106ce0834285930d03ea38e40bb82e6804f004c00a83db000a00840a682270b020a8c775890b014e02bc3418301016626cc21f84ca8043128c53e8026802b004c368828a8027004c6f5801f1e0d004e00b80050bca177c3b9802d132d00260cf8ff8800f47a48ef947d2055000601f80150002001c004942d1bf9002601f800700ae38ea003c249002600240108205000214c40038035008e39f46ee8e7104ba04cc2398d0909460104729840b18da0a1c5a14041840a37740998d090002041c020404780ae002201ac009006a0812009c009040a004c01ac3dd1a89004e010801311a6096a009c0090042081400983dd1bb9004e00080130916159a009c009040a044c08e92390f9e0f743ff8d091b9a234c0388161025235d2004c021040a00042978009000e385c6938dd51c2209d40098e0b091612dc2b388d308d60a1c6b093d11b7a0c3459140138012385c1028d2704ea15cc0108dd5006a00040048ceb0946385c1028d2719a61f2441c8013008d00d60b0810308ee513a010c2050002008436880090d8a385c693800705fe384467580711c1600d4a1e884080e3001c0008649091612dc2b3827308ce006c08d9317192a0f22010c20500420f742ec402180021b4400382ff00ae39f4684802100a239c2010cd4500421e0440f83aa80af0f741024051891612dc26740478002011c17e83ad1b79011e00a8001150e33aa020c2fd1b99008623d9446802b14b42958bf9002a092400084bd002a01041248001008e124426f852708ba0084062807e804314ac297802117e9011e028852b0a5e2fd400a804128ea011a028c52b0a62) (ReplayFast.packedGroup 6 0x18e408180691b2900ae7c98fe3216e006e081863908aa21043d5885280173f5404d819f005d001e00180010fc63f34857920f240a37a431c8471094241149058103000e12b422a88410fa6334c7b4400782060e648578039041e042487985631ed2013c4b687c91072084c3bb884f221e01e426a8d8123cd000e25b84890b75000600093690fb500063f180010006007c8384003817612640008007021616cc8568489000618e4238906b0c2a42043808118800f1224003800100064c0c2b584a10176006c1e3800a80371224003800100064c0c2b584a108e202ec1d8800b06ce0ffc00d8edf1fb6262c83e400b8a423f742d1907e8007007c83440018fc612840018001060d000e3f184a1061100063f180bb08e212242508499000e4c0c005836708220f1c2b58045006a0004015805f0372545400188951d821f4c952405f807a168c02d825725362e52015c3c7260615ac04d8103005647b47ab919904ea381a015c01f00be44aa000c39906620b7c10784710762000404d8f6b23d248348d88103007a16cc13a944f089a49a40af815d032206543e487d500e618f4026802b0ff20c5c64890f500c64a6c4c28203188a23b2026c04d00fa24b2039c83907321f0c22a8591095a042487a40018732083c31c807303723cc48cb8d2f235a040c66985b3043e1f243e787c30df61bd441c88770b16163422a8001108e513ca13814080e722dc44a87d3254a21ac76340358b9a11c402992032076481c7b091df234a09d401e85b30e02176c30a803480a7014c04d91e32356017e01e949680a71bfc0298f511d8a00f4a3440538dfe00cc029946923c1014e66987cd10fa09d401986ff04421f3c43b86690a8e1534029900f0b4e0242029c5a726a9002e029903123ee3d648f891f319a609d400587d10f9e1f343d4887710fa22e406f854d0d2218dc35c807303424d54096860f0c2a00846134053a60615ac04a83b100a6017c04d91ff1ebe040c13a844d0342468a02fc3b1012a4c0c2b5805307961bfc02f8ec301ca40d202fced100b5014e1e591f91eb647f481982750442087c31c8103089a1f243e78701289e07dc41c8877109e11540a08173284e1ee40d44007893212842448471017617343f183b1242a03fc1cc800700be47e484f8f5b23fa3ef4819856d19a609d4107821f0c72040c3e4844d112e1f6437d86f51072064c0cc815d0d6e115425a84ad1096211c0848027000243a406c807500a602e415c80c080bf017c7df8f8b1d523f047bd827500b5017e00f914920ce1bfc00f8bdb1fed001e07f84a1242a1264244847101761f8c1e3836707fe001c082810f0136040c0cf805f003e450a087c01f08e20ec42ba86ff003641945ed8ff4820b17341d88977020a3e2400d8f94820b007c7cf85cd12ee0ec400d8fbb021e046a00dc6ff0c7216cc26b8e8d105a209443b878110b621ec330845708a2143428985d10d2a04140fe93b0800f0e6490a85cd0762001c4bb8ead1f963df47e789671f1e3ee4669821f020618e410785b30f921f4c37d86f5289e1f0441c815d0b16163422a84b51092006a003c3990b9a001c4d890ad1fc23b8c8589099020618e42d98079195220b43c08455095a042482c821124d9001e0038f6b23d24834654926119a5001e982863907621f243e8882510721ea4654800723ca3d4c815821f112e24cc92d8741266614a4a1340ff8932128424480bb0fc603fc7e1903b240e47c4853886b078e0d9c3e491df07fe35a207fc7e308e21224250849901fe02ec08e811f024e0f1c84b8f51205225d46694127a062427412f91f6823f1f8c05d84710912128424c80ff023a047c84e8f5904ea071208fc7e308e21224250849901fe047403c85b30b9a15b490a811f215608d437f836707fe0fac41888250f2e21ec04c80d70459047e00f81c504ea3c3a08ecf8d1f923aac13a83611f55043e087805a82373dec1e38f78821f23cc13a91031d52102c753410ba13e0f1c84c40b5816a505205dc10b0176339a085d3b5084e37a42e6862d0216011424c84a109121f8c67381cf19ce109c59293b90ac621340318e7f0f3a165c94d815111d9042e981856b021637a425084710fc6007c087906d1ffa456c02d81030dfe18e45cd893b111a042441c8e4e821f007c08587e30c260f7c2eb8f16821737a4244801f229a0f7c7874107803e3e6a07fd0a91f8a40f4901825f241103ee3f1920123f637a42388489094247d402d903681d33d8c7658f7100b63da2071c045016237ac71040df8aea151c33386ff0c7247c206ed08500b646a2069c1b90e0214ca05acd4f08a902ae1b680e6813f06ec75c406d86620a2c198800500da31e4002833100da1dcc2ef85e5132e004c00a8e1f0bf21a0c0a480ab038248a417e8383017d01b6198889d00da0f6c04f8583000a177c6f581c303b231ea04fc89d066201b4a148df3055901b6198889d013e499ca53862d084e005c4f2806d03e21e0c05a82ad1c420a9c04a94f30c561d641e08d8301d1027e198889d00da055473f800512161794125809f0c4e108c73f8015066205dc196409f866232dc27d849f074d01b6198889d048a091c002806d0532367c3d2830112160bac5c082ac80db17fc00282c7054e07a4878890a805f00bc219802f15f6007c90f8945027a005c4f7402f80da))) (q (q (ReplayFast.packedGroup 6 0x8f2026c04d0ede23ec0f6404d809a194401781fb00962a6400f8a9b152e014c62193dd14d617c441f4053952e2a6c0268651005e07ec0258a99003e008a027c01b031d01360258a99152e10d454b833101a1012e54b801713ba007c4a283310096005c4ee8a97086e007c578804d0d462a72026c37900da00ba025c01713ba2a5c21b801f1536487ca158af10662310c436881514e6007c5418111071a005454e404594121d4a005c7e30015006e2c18893075e000c00f8855003500c6223921d006100f622480308077418c76983dd20d900e600a802e806f1cd42e54021884e008201ac01f224d00ce00f80318a460004783402b9532277463f8a8e804f157414e4021811a008424c8489000200440108001278e17f4149862c8043339c00180f4802318b471484ed09e2078c92889b480171fb41844009803e317a001c0030fda2d3a001d22f008a31cc008800b008a31cc001802126064da41b385510912009c00180ed03c2000402293030aae002c0c580650aa631cc10180090d961b4c1a4808f01cd009ea12804527ce080c0b384ef246e3a1c15340218042002c0228c730006080c19880012772009c244923f09e6001a013c4f109de1d1c044951107ed0086056800280170114639800304060cc4000800b00424c0c9f3800906ce154c1a49289015653a449d87c5015a48fa010c00300020114639820300160ad40088021015a2572010c01705ee001c2c740119bd61c92005c49900f62fca004c003008a31cc3f693e703a9001e00f8ec88007000c93980268007009c91780010006001ca85834b1305001e9b480830112021c0428019050a01146398489094213bc6f593030aa20954157930f1a26112467387c500160ff2001c027050a48bc12b8005008a31cc00080b102a606446f5936908e2122425084c7098a4c0ca14859b0ad6154c2248ce70006148407080070042004402d80530011000e31680b1002a0a14002928907f24f84015831d01b6028c0018522805708fc61984e70435009e98185530ad64da424484711bd648bc3f6804518e6000407193df004e50a450187731d71009e0c887250892339c0138ed104fe0082013cd011c7a1d1c3004021a13e40cca3691f0802342947ee90a320fe016484e4007a06e026c7ee81b904d640c2001ca37180e10ec60140018006001c6f5800113560044a08826f1ded00463f18001000e37ac00189ab0c5a48bc07d8ce7039e2c92001c011000e4c0c2ab856b26d211c46f5922f008a1fb400180010fc60f1c0188021241e026c8db81a1004d0086010802b006a00cc7f181a1215d00d676581a11ed100ce31c8725006600d411189bd0f92034c41c8103016900d6776827500c6482c69b895c80630644013802b004342148d98f3504ea0082015c02b20923f8c76580d300660392015c02b215e262c773402b820600f422685a3241609d47b440279ee242dc908809b04ea51b2010d1af01ba06e2008c0030002001c6f5801f229d002e053895c8013339c22491f4800f001c24c93390559001e00480070b0648ec00887ed242a4ce4238800300021f8c010800b004e00ac2be95150e06168c44a89bd0fa6231474b82751efd00ae04d853d020604c43d387cf285e00ac216822509aa302c8c4402b9d6609d47e940278fc61fb400380090002000c010800b267211c40ef8103004e3ebc8da8f37033e15cc13a844c804f11c402d8257172a364c3ce400b8382002c71b802e8017002c7b981a3005d00860e085832476004499c847100aa00847c790811fc206740174021a42a0ec401081df1a5e46c48d6810312da26f431c857d0f921f3ca27883910ee213c22a81410db2509c35c927110890086010809b241a3f3c081804a804348541d8857d0042040c0138dcb0f4e3f2c3e78cd2804315f431c81c1242a3df482188c504ea1d0425287c9137a1ae435b87df0dee00ac1ba80311fde01dc14a92bb157216dc010822880631bcc0618bf113da27a414b808a80570de44de40278c720e64081925b1b86386c097854f0336259c0ae8cd30f9220e4a0a884f08aa1354a138c0b10963ee402680268013000c00487e3000e160c91d8055240600ac1ef91f08057000c0048fc30fda40ec3f19207214e001c99c84710b0648ec02a920319a61f443ca82750ade0f1c8ef8057229601e4231803b0246019c473400b834200ba004c0090006041a004c003003e453400580030fda007c0158009005d00ae015801f000e4ce423887ed000606447fc803719a500ae00f800320d1002e00f80070b0648ec00187e3191d001e3f680030002001c0058fc7207e067c00dc1c1005d002e003800300021f8c6f484710942002c0848eed242a01c400d90b31fc63b9c85b905d0c720844027802b21360f1c1ef90a28057040c1cc80790efe113a00dcde9094211c400087e3000e002c00181091dda03a400f8030801737a42508471000e000c00087e3095a00ac0058fd11d6209d4038400b8fc6000400180071bd211c425084ad0056485400d803900ba01e426b80350136002c081819f1c7a0ed454a878f00d6026201ac4d700f218e401a8451107620ac1f483ff011a0d9c81b405da3d647bc13a805c80731f8c00080071bd211c425084ad005600e400dcecb00363dc201cc3c71bd211c401c8c87242100e600f8fff006b) (ReplayFast.packedGroup 6 0x2c2a022c3c1084e267a021c3c1084e2d645868c2f05b223542b04029a64a00a401c8257004237d402340398042000410182fb05020a9c0458aa10072036c7844029802e1dd40088bb900420abc063800502d229a4145800104060bfc14082a7050a06e407782c1047603c408b813711d21a2c293804500524b2c27540119772005c6168b0906f20044145801715660d341a38c2b27662ef2008c017185a2ee458483791566294c59e833d25f6202c40080110c16005c5598bb9161201bc78e8001144a2f5c9bd828d01f9004600b8bb9161230b45598b3d067a4bec40688831016200440988090f76203c3d780d700223094021806f02d6308405b8bbd127e0d249328d7117ad010e00b8ab3167a01bc19e8bb9161207dc61585ad13b2033479286590242012200ec021007e4c94021801d00ae02fc46b86a705c213fc028899280af008400f8eae803b015c9928017008624ec59e8bb9003a0cc402c809d12b64f945114059884e24ec1d08b3a80af010c49d93251772007421380051c023b543af80cf0e7e165414b8947098e177484a82e70eae142c1988d5480874c94010821700ae20dc084859d1cfe19bc3ce84bf01960a6c1a490f10086251c2c34057803e0084784401d818a015c1c8801d000206241538e210b91015e3b780c50cfa2abc02b800101864bd40f9405780ae131c084876f07f6031400b89ad055a53e4370928880af1dbc33e8725002a2832010c00b00060082027c42703e20022026c5a70b562cfa00ec0050039012600081d480870864700403f803e3c22016c0010515008600082ac80231b643b0820102e60de4281804305c6004402b81a6803b08f44dc40118086136426b84da8003007400b802d003a10e40088e15009200840278deb03862ac4000809e80430124269801d0bfe004401f8021027e0d7415180af0099013e65b808b007d01261a6803e8043007401f80490022008409d81c106ba4ce2010c01d007e4f9c0244011807e007400880010091004600e8017005a179c01f804926720d7424480210022257417b403f807e013c1f6403f809e00fc040404f801e00fc016404b89a200048de403f802e007600d801c8057331c00b8b2480331b44101400f8056003c027801380020f6a007c62d003200ac007834f00260a9200cc019005718b400d8cb68033013c02c400f801e000402d400f8c5a0a8c2f285df0bce005c02e85fd0bfe17ec01f8cf929de003c00c82a11dfa018461d82f103ae52440258525145200aa02ed1db069d016e02783db00b324ec00b8349198e0022027c62d0bca39fc3ce8eeb021224d414c821902b22dd417690f1009e19dc5454057824a299415b40438086357202ac33f0b5223d41c787350799010e9779332806304fc26580ad036206ac0028939022a010c02a848d0226134c69c86d30062004c5014055827e0014053804309a603e421f4031800a0b2c49e87e50061014e3b182ce80a3003c059404f8aaa050a026d32301ed012e72280d48073005c4d3402b856600ba006c01f0072005c21a8a990096003401584f7009a2eb419a845f0072005c21a84f700560034025804d175a2a6429c87af108e226c05b801715320f7c1ea938526a230142638bf6809b10d4371801720ae02340648427009a2fdc22d86b1183e05642788dd9098a4bc401081d707e20ef410d86850956010c079404d803e005c21a8a990bea14d4602404b809600e400b843529e9012e01c808d0192109c95e400d8072005c015808d084e012c0c1804d2a224284105800d099603240bf8be0809b13dc01580390096060c3a38d0104b2082c04680c903960822025c039002e10d45ef4039805613dc2138ce700960134312850700710136371804d000a19cc20b404d8ee2179c38e404b886e109c0468ce700a200ac51b8505145617f400f91db1c52344419b402b809600ac21b8017120d012e0268017086a012c5fd404d886e28bc025c4fd007100ae21a92b08047007c0118a9d152e00ac01793f106f24b62015c05300462a74027802b06ea2a0c14b8a6b009a110454b804b153223e447e942102962ee44ee404f809a2a5c00f8053263901360118a9d009a1c1454b8961030613dc0df8056809b00ac54b8023153a012c54c804d13ba013c1ba805b1506025414b816f14d5013e0258055009b014c00f8a9700462a742828a91009e2bc2015c02b00b601642208a9700962a6400f87d7151e014c44485f10099016e0118a9d152e141454884f7143d01662e6802b0555015e025805593ba2a640868a968057012c54c8023153a1d7404a8055015a2774583802b00ae37940264057812a01540118a9d00962a64056802b13ba2a5c38287a1009900ae4ee8a9700462a740258a99003e2a3c01593ab0e0a48d202ac09508822a5c0118a9d00962a6400f8055151e02f42f787d703f23c0c28289dd009e2a4202ac095152e012c54c930d14d605bc05689dc80a72a5c02584351531013e0118a9d06ea0de4541802f027e22a2026d30d14d5008e011865900962a640268a5f00a62a6c220828e8047008c02680530fba297c0258a990e4a13dc3868a968047013c0258a99009a014c3ee801f0ca200bc0fd8a9b00462a5a029c04d14be012c54c80530662323454b405380a626b4372922509ee007c328811125b22a5a029c8fb009e)) (q (ReplayFast.packedGroup 5 0x2404b842a801302bc00693a1002a35cc0238156800f000c00d8093002200342138cf50012003c269800d26fa0d3c0038be71d9e24ea003c013000e00662689373289a102c1dd8018802b05f4002400792ba001a008c0a5003e000c75787dd001b00a400d800d0126134a006c0290006006c0068257001e183400f8c4900223c2419c8c4b046e126c00a84530b66008401d4011803e0a2c198801b084e003400783391e52312c01187050742004200ad12f07ba3c2a008c011180600940758c00801b0a2c1988033003e3c4c0178015004601ac0068027001e1f8c022402f803e00cc017803922a61fb401a403980660a2c24c8d38806b3ff40d08034806700e41458331003e008c789806b004e3ca467a80330019009e00f84f7004d00e6007801f22b100ce3828034804b19f40808025009200ca000c001007900160028b80805b0004199402b800201fa013c001131100960008ce6803b00040134019800a25ba00bc001041900460008a30801b28dc000c01101ea02b4006801717fe007c01180250086000410186590662006460085a713b100660218019000100360218331003a007c0068d34800300ac140803900860004512802b0222012c0168034807324ec73f8003007100ae015801c8087002c021404d801e50ca025c01f1e0900f6673803c8093004422440479cfe2d246ef4045a2b2456c37f91528087007c0088f068073004465b40378096134a016c27b155500a600782ac802702340094021a6aa521c440401b8c5a003e007801b007d004e1b38032801f000400791030025003e0168001001e39fc00d83da801f17f400080cf26de0eec3ce800f0c4e1794054401d80660046008888f004200440008725003a291c0ea4021803a013c0e78011050200b415380ed06ce0314050828b05f6022c55094e880230044140801706ce03b40e7932505160bfc3ba80390c1205c4474868b1a71004600e801117721eb2008c01f0022109c1d0802106ce18249a2801f00222ee4213833d09d230da010c0111772109c00b80210ed200740148a5305b21074a7f8811110a2e8447880551c8e014c37f8a748053007401080111772109c16c833f067a3a7c52b931c8043007400b825700222ee421388a1004200a46e28b0f12b623c2014cc31173e0b344784021802e29546e28aba802300740118bb9002200a402183c1084e011416c8ac512962cfc97d880f1022226c442804d0d8230e401b92fb101e226c61c86930cb20de43ae80210dfe17342e781c90242191c0ea917e808b0f045298427008a01341ce404594a60f045c487310bda17c40228b99268a4c8c5ec828d187e) (q (ReplayFast.packedGroup 2 0x1600380050816006a003c03f001600142fe804d000e003401b834e800f001400d840b007d0016001800f0901000e00d8093001a0044003802b069e005c0da8013001e000c269937d003200c40ed81d709a20a9c6c08425008212dc65e8004800f004400d809309a2134c006834f02b2051c009802d000e) (ReplayFast.packedGroup 0 0xf8001003e003c006801d1e2a001478585b30006183476984af1af5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29975 : (runProg 6 (evenMask 217) (s29975,get4 s29975 0) p29975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h68 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s29975 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R Z7094 u88 88),(R u1 Z4 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4777,Z7832,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1983,(R (R (R Z5812 u38 38) u102 102) u112 112),Z1983,Z1983⟩,⟨(R u127 Z2846 127),Z6538,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R (R Z7244 u82 82) u94 94),(R u1 Z213 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4990 u76 76),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2154,(R (R Z6018 u68 68) u116 116),Z2154,Z2154⟩,⟨(R u90 Z3006 90),Z6694,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4095 u76 76),Z7422,(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5164 u38 38) u102 102),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2355,Z6148,Z2355,Z2355⟩,⟨Z3195,(R Z6791 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4478 u38 38) u102 102),(R Z7670 u116 116),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6306 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,Z6899,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,Z7136,(R u65 Z28 65)⟩,⟨(R Z887 u22 22),(R (R Z4840 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2027,(R Z5857 u112 112),Z2027,Z2027⟩,⟨Z2884,Z6566,Z2884,Z2884⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3864,(R (R Z7275 u82 82) u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1075,(R Z5035 u76 76),Z1075,Z1075⟩,⟨(R u108 Z2177 108),(R Z6046 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3045 127),(R (R Z6720 u68 68) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,Z4158,(R (R Z7513 u88 88) u94 94),Z459⟩,⟨Z1375,(R (R Z5238 u38 38) u102 102),Z1375,Z1375⟩,⟨(R Z2397 u112 112),(R Z6186 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R Z3226 u94 94),(R Z6822 u68 68),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z690,(R (R Z4610 u38 38) u102 102),(R Z7716 u94 94),Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2655 36),(R Z6374 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3399,Z6970,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,Z7162,(R u1 Z45 1)⟩,⟨Z952,(R Z4898 u112 112),Z952,Z952⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5955 u68 68),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2930 49),Z6595,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z323,Z3902,(R Z7308 u88 88),Z323⟩,⟨Z1168,Z5061,Z1168,Z1168⟩,⟨Z2229,Z6079,Z2229,Z2229⟩,⟨(R Z3095 u44 44),(R Z6740 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z505 90),Z4206,(R Z7540 u88 88),(R u90 Z505 90)⟩,⟨(R u32 Z1413 32),(R (R Z5284 u38 38) u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2479 u44 44),(R Z6220 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4704,Z7744,(R Z722 u94 94)⟩,⟨Z1811,Z5650,Z1811,Z1811⟩,⟨(R u113 Z2733 113),Z6416,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3463,Z7021,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u65 Z129 65)⟩,⟨Z976,(R (R Z4933 u76 76) u112 112),Z976,Z976⟩,⟨Z2119,(R Z5990 u68 68),Z2119,Z2119⟩,⟨Z2986,Z6640,Z2986,Z2986⟩⟩,⟨⟨Z366,Z4040,Z7371,Z366⟩,⟨Z1247,Z5120,Z1247,Z1247⟩,⟨Z2328,(R Z6115 u88 88),Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R (R Z6757 u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,(R Z4356 u112 112),Z7604,Z579⟩,⟨Z1490,Z5431,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6255,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6870 u68 68),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4747 u76 76) u112 112),(R Z7805 u116 116),(R u79 Z747 79)⟩,⟨Z1871,(R (R Z5791 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u86 Z2788 86),(R Z6494 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3521,(R Z7049 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7119 u94 94),(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4783,(R Z7841 u116 116),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2002,(R (R Z5816 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u127 Z2852 127),Z6546,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R Z7250 u82 82),(R u65 Z227 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4999 u76 76),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2164 108),(R Z6023 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u90 Z3010 90),(R Z6702 u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4112 u76 76),Z7470,(R u1 Z424 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5187 u112 112),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2364,(R Z6159 u116 116),Z2364,Z2364⟩,⟨Z3199,(R (R Z6797 u68 68) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),(R Z4500 u112 112),(R Z7691 u94 94),(R u79 Z658 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5484 u112 112),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2594,(R Z6338 u116 116),Z2594,Z2594⟩,⟨Z3342,(R Z6909 u82 82),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,Z7146,(R u65 Z32 65)⟩,⟨Z922,(R (R Z4868 u38 38) u102 102),Z922,Z922⟩,⟨(R u36 Z2035 36),(R Z5865 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2906 u116 116),Z6572,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z284,Z3874,(R (R Z7280 u82 82) u116 116),Z284⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5041 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2182,(R Z6058 u94 94),Z2182,Z2182⟩,⟨(R u127 Z3056 127),(R Z6724 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4170,(R (R Z7520 u88 88) u94 94),(R Z480 u26 26)⟩,⟨Z1389,(R (R Z5249 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2401,(R Z6196 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3233 63),(R (R Z6829 u68 68) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,(R (R Z4618 u38 38) u102 102),(R Z7721 u94 94),Z695⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5619 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2665,(R Z6386 u88 88),Z2665,Z2665⟩,⟨Z3418,(R Z6985 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3722,(R Z7170 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨Z962,(R Z4906 u76 76),Z962,Z962⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5960 u68 68),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2946 113),Z6607,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3984,(R (R Z7317 u88 88) u116 116),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),Z5071,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6090 u116 116),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3101,(R (R Z6745 u68 68) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),Z4234,(R Z7551 u88 88),(R u15 Z519 15)⟩,⟨(R u90 Z1424 90),Z5292,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2514 49),(R Z6226 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z6852 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4712 u112 112),Z7764,(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),(R (R (R Z5676 u38 38) u102 102) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),Z6436,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,Z7026,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z158,Z3762,(R (R Z7209 u82 82) u88 88),Z158⟩,⟨Z980,(R Z4954 u76 76),Z980,Z980⟩,⟨Z2131,(R Z5995 u68 68),Z2131,Z2131⟩,⟨(R Z2990 u26 26),Z6658,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z377,(R Z4050 u76 76),Z7379,Z377⟩,⟨(R u90 Z1262 90),(R (R Z5129 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2340,Z6130,Z2340,Z2340⟩,⟨(R u127 Z3163 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4368,Z7622,(R Z589 u44 44)⟩,⟨(R Z1494 u94 94),Z5441,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2540 113),Z6264,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z6879 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4751,Z7814,(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),(R (R Z5797 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2797 86),(R Z6502 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3536,Z7058,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7124 u94 94),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4809 u112 112),(R Z7852 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2009,(R Z5834 u112 112),Z2009,Z2009⟩,⟨Z2863,Z6555,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z7255 u82 82),(R u65 Z239 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z5022 u38 38) u76 76) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2168,Z6030,Z2168,Z2168⟩,⟨(R u63 Z3019 63),(R Z6707 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4122,(R (R Z7490 u88 88) u94 94),(R u65 Z440 65)⟩,⟨Z1356,Z5191,Z1356,Z1356⟩,⟨Z2371,Z6164,Z2371,Z2371⟩,⟨Z3209,(R (R Z6802 u68 68) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z671,Z4508,(R Z7698 u94 94),Z671⟩,⟨Z1659,Z5491,Z1659,Z1659⟩,⟨(R u49 Z2598 49),(R (R Z6358 u88 88) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R (R Z6914 u82 82) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7152,(R u1 Z37 1)⟩,⟨Z938,(R (R (R Z4872 u38 38) u102 102) u112 112),Z938,Z938⟩,⟨Z2039,Z5872,Z2039,Z2039⟩,⟨(R (R Z2910 u88 88) u116 116),Z6580,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R Z295 u102 102),Z3879,(R Z7289 u82 82),(R Z295 u102 102)⟩,⟨Z1130,(R Z5050 u76 76),Z1130,Z1130⟩,⟨Z2204,Z6064,Z2204,Z2204⟩,⟨(R u127 Z3063 127),(R Z6729 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4180,(R Z7524 u88 88),(R Z484 u26 26)⟩,⟨Z1394,Z5256,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z6835 u68 68) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,Z4638,(R Z7729 u94 94),Z708⟩,⟨Z1765,(R (R Z5624 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2700,(R (R Z6391 u88 88) u116 116),Z2700,Z2700⟩,⟨Z3437,Z6992,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R Z7176 u82 82),(R u1 Z92 1)⟩,⟨Z966,(R Z4916 u76 76),Z966,Z966⟩,⟨Z2104,(R Z5966 u68 68),Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R Z6618 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4014 u38 38) u102 102),Z7331,(R u79 Z344 79)⟩,⟨(R u32 Z1190 32),(R (R Z5093 u38 38) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6095,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3113 108),(R (R Z6749 u68 68) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4242,(R Z7556 u88 88),(R u79 Z550 79)⟩,⟨Z1447,Z5297,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6238 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R Z6857 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4730,Z7778,(R u15 Z737 15)⟩,⟨(R u36 Z1822 36),(R Z5689 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2774 u38 38),Z6448,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3495,(R Z7034 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3769,(R (R Z7214 u82 82) u88 88),Z162⟩,⟨Z984,(R Z4963 u76 76),Z984,Z984⟩,⟨Z2136,(R Z6000 u68 68),Z2136,Z2136⟩,⟨(R u90 Z2995 90),(R Z6663 u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4063 u76 76),(R Z7392 u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1268 90),Z5136,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,Z6135,Z2344,Z2344⟩,⟨Z3175,(R Z6772 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R Z7633 u94 94),(R u15 Z621 15)⟩,⟨Z1499,(R Z5450 u112 112),Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6280,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R Z6883 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4764 u112 112),Z7819,(R u79 Z755 79)⟩,⟨Z1911,(R (R Z5801 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R (R Z6522 u94 94) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3559,(R (R Z7084 u88 88) u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7128,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4829 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2019,(R Z5847 u112 112),Z2019,Z2019⟩,⟨Z2878,(R Z6560 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z269 u38 38),Z3858,(R Z7268 u82 82),(R Z269 u38 38)⟩,⟨(R u86 Z1052 86),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2173 108),(R Z6035 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3031 63),(R (R Z6714 u68 68) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4142,(R (R Z7501 u88 88) u94 94),(R u65 Z449 65)⟩,⟨(R Z1366 u31 31),(R Z5218 u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2384,(R Z6174 u82 82),Z2384,Z2384⟩,⟨Z3217,(R Z6812 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z682,(R (R Z4602 u38 38) u102 102),(R Z7711 u94 94),Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5504 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6367 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3382,(R (R Z6948 u88 88) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,Z7157,(R u1 Z41 1)⟩,⟨Z948,(R Z4879 u112 112),Z948,Z948⟩,⟨(R u36 Z2049 36),Z5939,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2920 49),(R Z6590 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3883,(R Z7293 u88 88),(R u15 Z315 15)⟩,⟨Z1148,(R Z5054 u76 76),Z1148,Z1148⟩,⟨(R u108 Z2218 108),Z6070,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3082,(R Z6735 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z495 90),Z4188,(R Z7529 u88 88),(R u90 Z495 90)⟩,⟨Z1402,(R (R Z5280 u38 38) u102 102),Z1402,Z1402⟩,⟨Z2468,(R Z6210 u82 82),Z2468,Z2468⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6839 u68 68),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4680 u112 112),Z7734,(R Z718 u94 94)⟩,⟨Z1791,Z5642,Z1791,Z1791⟩,⟨(R u49 Z2719 49),(R Z6399 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3454,Z7012,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z113,Z3745,(R Z7184 u82 82),Z113⟩,⟨Z971,(R Z4920 u76 76),Z971,Z971⟩,⟨Z2109,(R (R Z5975 u68 68) u88 88),Z2109,Z2109⟩,⟨Z2965,Z6623,Z2965,Z2965⟩⟩,⟨⟨Z354,Z4028,Z7356,Z354⟩,⟨(R u32 Z1200 32),Z5100,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2318,Z6108,Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4334 u38 38) u102 102),(R (R Z7564 u88 88) u116 116),(R u79 Z557 79)⟩,⟨(R Z1468 u31 31),(R Z5309 u112 112),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2530 113),Z6248,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z6863 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R Z4738 u76 76),Z7799,(R u79 Z743 79)⟩,⟨(R u36 Z1830 36),(R Z5703 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6470,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3501,(R Z7043 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,(R (R Z7235 u82 82) u116 116),(R u1 Z201 1)⟩,⟨Z988,(R Z4984 u76 76),Z988,Z988⟩,⟨Z2144,(R Z6008 u68 68),Z2144,Z2144⟩,⟨Z3002,Z6670,Z3002,Z3002⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z4085 u38 38) u76 76) u102 102),(R (R Z7400 u88 88) u94 94),(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1317 90),(R (R Z5160 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2349,Z6140,Z2349,Z2349⟩,⟨Z3186,(R Z6783 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z634 15),Z4458,(R Z7641 u94 94),(R u15 Z634 15)⟩,⟨(R u32 Z1516 32),(R (R Z5473 u38 38) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2548 49),Z6290,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4769,(R Z7827 u116 116),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),(R (R (R Z5807 u38 38) u102 102) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6530 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3575,(R Z7089 u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7106,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4780 u112 112),(R Z7837 u116 116),(R u15 Z765 15)⟩,⟨Z1989,(R (R (R Z5813 u38 38) u102 102) u112 112),Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6539,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u65 Z221 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z4993 u38 38) u76 76) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2155,(R (R Z6019 u68 68) u116 116),Z2155,Z2155⟩,⟨(R u90 Z3007 90),Z6695,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4104 u76 76),Z7444,(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5174 u112 112),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2358,Z6155,Z2358,Z2358⟩,⟨Z3196,(R (R Z6794 u68 68) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),Z4482,(R Z7682 u116 116),(R u79 Z648 79)⟩,⟨(R u32 Z1617 32),(R (R Z5478 u38 38) u102 102),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2573 113),Z6310,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z7139,(R u65 Z29 65)⟩,⟨(R Z888 u26 26),(R Z4845 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2028,(R Z5859 u112 112),Z2028,Z2028⟩,⟨Z2885,Z6568,Z2885,Z2885⟩⟩,⟨⟨Z275,Z3866,(R Z7276 u82 82),Z275⟩,⟨(R u86 Z1112 86),(R Z5037 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2178 108),(R Z6047 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3049 127),(R Z6721 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z460,Z4160,(R (R Z7515 u88 88) u94 94),Z460⟩,⟨Z1376,Z5241,Z1376,Z1376⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6190 u82 82) u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3227 u94 94),(R Z6825 u68 68),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z691,(R (R Z4613 u38 38) u102 102),(R Z7717 u94 94),Z691⟩,⟨Z1712,(R (R Z5589 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u36 Z2657 36),(R Z6375 u88 88),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3412,Z6972,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R Z7167 u116 116),(R u65 Z66 65)⟩,⟨Z953,(R Z4900 u112 112),Z953,Z953⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5956 u68 68),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),Z6598,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3922,(R (R Z7309 u88 88) u94 94),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R (R Z5064 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2230,Z6086,Z2230,Z2230⟩,⟨(R Z3096 u44 44),(R Z6741 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4218 u38 38) u102 102),(R Z7545 u88 88),(R Z507 u76 76)⟩,⟨Z1414,Z5285,Z1414,Z1414⟩,⟨(R u49 Z2509 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R Z6847 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4706,(R Z7751 u116 116),(R Z723 u94 94)⟩,⟨(R Z1812 u100 100),Z5651,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),Z6418,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3464,Z7023,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R (R Z7205 u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z977,(R Z4934 u76 76),Z977,Z977⟩,⟨Z2121,(R Z5991 u68 68),Z2121,Z2121⟩,⟨(R Z2987 u26 26),(R Z6643 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z369,Z4042,Z7373,Z369⟩,⟨(R Z1256 u26 26),(R Z5123 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2329,Z6120,Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,Z4360,Z7611,Z586⟩,⟨Z1491,(R (R Z5434 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z6256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z6872 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4748 u76 76),Z7807,(R u79 Z748 79)⟩,⟨Z1885,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1885,Z1885⟩,⟨Z2790,(R Z6495 u94 94),Z2790,Z2790⟩,⟨Z3522,(R Z7051 u82 82),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7120 u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4800,(R Z7849 u116 116),(R u79 Z786 79)⟩,⟨Z2004,(R Z5819 u112 112),Z2004,Z2004⟩,⟨Z2855,Z6547,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z3832,(R Z7251 u82 82),(R u65 Z233 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z5000 u76 76),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2165 108),(R Z6026 u68 68),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z3011 90),(R Z6703 u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4114 u76 76),(R Z7471 u116 116),(R u1 Z426 1)⟩,⟨Z1341,(R Z5188 u112 112),Z1341,Z1341⟩,⟨Z2367,(R Z6160 u116 116),Z2367,Z2367⟩,⟨Z3200,(R (R Z6798 u68 68) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4502,(R Z7693 u94 94),(R u79 Z659 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5486,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2595 49),Z6346,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3345,(R Z6910 u82 82),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,Z7148,(R u65 Z34 65)⟩,⟨Z934,(R (R Z4869 u38 38) u102 102),Z934,Z934⟩,⟨(R u36 Z2036 36),(R Z5869 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6575,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u86 Z285 86),Z3875,(R Z7282 u82 82),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5043 u76 76) u112 112),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2187,(R Z6059 u94 94),Z2187,Z2187⟩,⟨(R u127 Z3057 127),(R Z6725 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z481,Z4172,(R (R Z7521 u88 88) u94 94),Z481⟩,⟨Z1390,Z5251,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6830 u68 68) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R (R Z4620 u38 38) u102 102),(R Z7722 u94 94),Z702⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5621 u38 38) u102 102) u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u36 Z2666 36),(R Z6387 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3420,(R Z6986 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R Z7171 u116 116),Z88⟩,⟨Z963,(R Z4909 u76 76),Z963,Z963⟩,⟨Z2083,(R (R Z5962 u68 68) u82 82),Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6608,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3992,(R Z7319 u88 88),(R u79 Z340 79)⟩,⟨Z1181,Z5072,Z1181,Z1181⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z6091 u116 116),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3107 108),(R Z6746 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4237 u112 112),(R Z7553 u88 88),(R u15 Z524 15)⟩,⟨Z1429,Z5293,Z1429,Z1429⟩,⟨(R u49 Z2515 49),(R Z6227 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4718 u112 112),(R Z7767 u116 116),(R u15 Z732 15)⟩,⟨Z1817,(R (R Z5677 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6438 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3489,(R Z7031 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3763,(R (R Z7211 u82 82) u88 88),(R u36 Z159 36)⟩,⟨Z981,(R (R (R Z4957 u38 38) u76 76) u102 102),Z981,Z981⟩,⟨Z2133,(R Z5996 u68 68),Z2133,Z2133⟩,⟨(R Z2991 u26 26),Z6659,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z378,(R Z4052 u76 76),(R Z7380 u116 116),Z378⟩,⟨(R u90 Z1264 90),Z5131,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2341,Z6131,Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4422,Z7629,(R Z590 u44 44)⟩,⟨(R Z1495 u94 94),Z5442,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2541,Z6270,Z2541,Z2541⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6880 u68 68),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4755,(R Z7815 u116 116),(R u79 Z752 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5798 u38 38) u102 102) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2800 u102 102),(R Z6506 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3553,Z7062,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R (R Z7125 u94 94) u116 116),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4810,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2010,Z5838,Z2010,Z2010⟩,⟨Z2871,Z6556,Z2871,Z2871⟩⟩,⟨⟨Z244,Z3848,(R Z7256 u82 82),Z244⟩,⟨(R Z1046 u22 22),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2169,Z6031,Z2169,Z2169⟩,⟨(R u63 Z3023 63),(R Z6708 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R Z7494 u88 88),(R u65 Z441 65)⟩,⟨(R Z1362 u31 31),Z5192,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2373 u38 38),Z6168,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3211,(R (R (R Z6803 u68 68) u88 88) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z676,Z4510,(R Z7701 u94 94),Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5496,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6359 u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3376,(R Z6915 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,Z7154,(R u1 Z38 1)⟩,⟨Z939,(R (R Z4873 u38 38) u102 102),Z939,Z939⟩,⟨Z2040,Z5879,Z2040,Z2040⟩,⟨(R (R Z2911 u88 88) u116 116),Z6586,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z300,Z3880,(R (R Z7290 u82 82) u116 116),Z300⟩,⟨Z1132,(R (R Z5051 u76 76) u112 112),Z1132,Z1132⟩,⟨(R Z2212 u44 44),Z6066,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,(R Z6730 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R Z485 u26 26),Z4182,(R Z7525 u88 88),(R Z485 u26 26)⟩,⟨(R u32 Z1399 32),Z5257,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z710,Z4640,(R (R Z7730 u94 94) u116 116),Z710⟩,⟨(R u36 Z1770 36),(R Z5634 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),(R Z6394 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3446,Z6994,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R (R Z7177 u82 82) u94 94),(R u1 Z100 1)⟩,⟨Z967,(R (R Z4917 u76 76) u112 112),Z967,Z967⟩,⟨Z2105,(R Z5968 u68 68),Z2105,Z2105⟩,⟨(R u113 Z2956 113),(R Z6619 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4016 u38 38) u102 102),(R Z7340 u116 116),(R u79 Z346 79)⟩,⟨(R u32 Z1191 32),Z5094,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z6102 u82 82),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3116 108),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4244,(R (R Z7561 u88 88) u116 116),(R u79 Z551 79)⟩,⟨Z1452,(R Z5303 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6242,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R Z6859 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4733 u76 76),(R Z7779 u116 116),(R u15 Z739 15)⟩,⟨(R u36 Z1824 36),Z5692,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2775 u22 22),Z6454,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3496,(R Z7035 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z194,Z3771,(R Z7226 u82 82),Z194⟩,⟨Z985,(R Z4964 u76 76),Z985,Z985⟩,⟨Z2141,(R Z6003 u68 68),Z2141,Z2141⟩,⟨Z2997,(R Z6664 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R Z401 u68 68),(R Z4064 u76 76),Z7393,(R Z401 u68 68)⟩,⟨(R u90 Z1271 90),(R (R Z5157 u38 38) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2345,Z6136,Z2345,Z2345⟩,⟨Z3177,(R Z6775 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z4452,(R Z7634 u94 94),(R u15 Z622 15)⟩,⟨(R u32 Z1503 32),Z5451,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2545 49),(R Z6282 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R Z6884 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4765,(R Z7820 u116 116),(R u79 Z757 79)⟩,⟨Z1912,(R (R Z5802 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u63 Z2821 63),(R (R Z6524 u94 94) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3560,(R Z7085 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z7131,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4834 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2022,(R Z5849 u112 112),Z2022,Z2022⟩,⟨Z2880,Z6562,Z2880,Z2880⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3860,(R Z7270 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1053 86),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2174 108),Z6040,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3035 63),(R Z6715 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4144,(R Z7502 u88 88),(R u65 Z450 65)⟩,⟨Z1369,Z5219,Z1369,Z1369⟩,⟨Z2393,(R (R Z6178 u82 82) u88 88),Z2393,Z2393⟩,⟨Z3220,(R Z6817 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z683,(R (R Z4604 u38 38) u102 102),(R Z7712 u94 94),Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5505 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6370 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,(R Z6953 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,Z7159,(R u1 Z42 1)⟩,⟨Z949,Z4886,Z949,Z949⟩,⟨Z2050,(R Z5943 u116 116),Z2050,Z2050⟩,⟨(R u49 Z2921 49),(R Z6591 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3884,(R Z7296 u94 94),(R u15 Z317 15)⟩,⟨(R Z1153 u31 31),(R Z5055 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2219 108),Z6071,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3086,(R (R Z6737 u68 68) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z502 90),Z4196,(R Z7530 u88 88),(R u90 Z502 90)⟩,⟨Z1404,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1404,Z1404⟩,⟨(R Z2476 u44 44),(R Z6211 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6841 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,Z4684,Z7735,Z719⟩,⟨Z1808,(R Z5643 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2727 113),Z6410,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3456,(R Z7013 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R (R Z7185 u82 82) u116 116),(R u65 Z126 65)⟩,⟨Z972,(R Z4922 u76 76),Z972,Z972⟩,⟨Z2110,(R Z5978 u68 68),Z2110,Z2110⟩,⟨Z2966,Z6628,Z2966,Z2966⟩⟩,⟨⟨Z356,(R Z4034 u112 112),(R Z7359 u116 116),Z356⟩,⟨Z1201,Z5101,Z1201,Z1201⟩,⟨Z2319,Z6110,Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4336 u38 38) u102 102),(R (R Z7565 u88 88) u116 116),(R Z562 u76 76)⟩,⟨(R Z1469 u31 31),Z5310,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2531 113),(R Z6250 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z6865 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4739 u76 76),(R Z7800 u116 116),(R u79 Z744 79)⟩,⟨(R u36 Z1831 36),(R Z5704 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6482 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3505,(R Z7045 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3810,(R (R Z7238 u82 82) u94 94),(R u1 Z206 1)⟩,⟨Z989,(R (R Z4987 u76 76) u112 112),Z989,Z989⟩,⟨Z2145,(R Z6014 u68 68),Z2145,Z2145⟩,⟨Z3003,(R Z6690 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7404 u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1318 90),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2351,Z6143,Z2351,Z2351⟩,⟨Z3188,(R Z6784 u68 68),Z3188,Z3188⟩⟩,⟨⟨Z643,Z4462,Z7645,Z643⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5474 u38 38) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,Z6894,Z3320,Z3320⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4771,Z7828,(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1922 u102 102),(R (R Z5808 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),Z6534,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3578,(R Z7091 u88 88),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,Z7116,(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4781,Z7838,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1990,(R (R Z5814 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6540,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R (R Z7246 u82 82) u94 94),(R u65 Z225 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4995 u76 76),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2156,(R (R Z6020 u68 68) u116 116),Z2156,Z2156⟩,⟨Z3008,Z6698,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4108 u76 76) u112 112),(R Z7450 u116 116),(R u1 Z421 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5175,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2360,Z6156,Z2360,Z2360⟩,⟨Z3197,(R (R (R Z6795 u68 68) u88 88) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4492,(R Z7688 u94 94),(R u79 Z656 79)⟩,⟨(R u32 Z1620 32),(R (R Z5479 u38 38) u102 102),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u113 Z2575 113),Z6318,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z6901 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7142 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4846,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2029,(R Z5863 u112 112),Z2029,Z2029⟩,⟨Z2888,Z6570,Z2888,Z2888⟩⟩,⟨⟨(R u86 Z276 86),Z3868,(R Z7277 u82 82),(R u86 Z276 86)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z5038 u76 76) u112 112),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2179,Z6050,Z2179,Z2179⟩,⟨(R u127 Z3050 127),(R Z6722 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z470,Z4168,(R (R Z7518 u88 88) u94 94),Z470⟩,⟨Z1382,(R Z5243 u112 112),Z1382,Z1382⟩,⟨(R Z2399 u102 102),(R Z6194 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3228 u94 94),(R (R Z6826 u68 68) u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z692,(R (R Z4615 u38 38) u102 102),(R Z7719 u94 94),Z692⟩,⟨(R Z1737 u38 38),Z5591,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2661 36),(R Z6378 u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3415,(R Z6979 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7168,(R u65 Z68 65)⟩,⟨Z960,Z4901,Z960,Z960⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5958 u68 68),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2940 113),Z6600,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3974 u76 76),(R Z7312 u88 88),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z5069 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,Z6087,Z2241,Z2241⟩,⟨(R Z3097 u44 44),(R Z6742 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z512,(R (R Z4220 u38 38) u102 102),(R Z7546 u88 88),Z512⟩,⟨(R Z1418 u26 26),Z5289,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2510 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z6848 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4708,(R Z7756 u116 116),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),(R (R Z5673 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),Z6423,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,(R Z7024 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3760,(R (R Z7207 u82 82) u88 88),(R Z139 u68 68)⟩,⟨Z978,(R Z4935 u76 76),Z978,Z978⟩,⟨Z2122,(R Z5992 u68 68),Z2122,Z2122⟩,⟨(R Z2988 u26 26),(R Z6644 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z372,Z4044,Z7375,Z372⟩,⟨(R Z1259 u26 26),Z5124,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2330,(R Z6126 u94 94),Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4362,Z7614,(R Z587 u44 44)⟩,⟨Z1492,(R Z5439 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2536 113),Z6258,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z6873 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4749 u76 76),(R Z7812 u116 116),(R u79 Z749 79)⟩,⟨Z1891,(R (R Z5793 u38 38) u102 102),Z1891,Z1891⟩,⟨(R u86 Z2792 86),(R Z6498 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3524,(R Z7052 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7121 u94 94),(R u1 Z18 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4804 u38 38) u102 102),(R Z7850 u116 116),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2006,(R Z5824 u112 112),Z2006,Z2006⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R Z7253 u82 82),(R u65 Z237 65)⟩,⟨Z1023,(R Z5001 u76 76),Z1023,Z1023⟩,⟨(R u108 Z2166 108),(R Z6027 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3012,(R Z6704 u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),(R Z4116 u76 76),Z7473,(R u65 Z434 65)⟩,⟨Z1343,(R Z5189 u112 112),Z1343,Z1343⟩,⟨(R Z2369 u38 38),Z6162,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3201,(R (R Z6799 u68 68) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4504,(R (R Z7694 u94 94) u116 116),(R u79 Z660 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5487,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2596 49),(R Z6350 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R Z6911 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z7150,Z35⟩,⟨Z935,(R (R Z4870 u38 38) u102 102),Z935,Z935⟩,⟨(R u36 Z2037 36),(R Z5870 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6578,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u86 Z287 86),Z3876,(R (R Z7287 u82 82) u116 116),(R u86 Z287 86)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z5047 u76 76) u112 112),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z6727 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4174 u112 112),(R Z7522 u88 88),(R Z482 u26 26)⟩,⟨Z1392,(R Z5254 u112 112),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z6832 u68 68) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,(R Z4634 u112 112),(R (R Z7727 u94 94) u116 116),Z704⟩,⟨(R Z1762 u100 100),(R (R Z5622 u38 38) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2667 36),(R Z6388 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3432,(R (R Z6989 u94 94) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7172,(R u1 Z89 1)⟩,⟨Z964,(R (R (R Z4912 u38 38) u76 76) u102 102),Z964,Z964⟩,⟨Z2084,(R (R Z5963 u68 68) u82 82),Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6615,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3998,(R Z7321 u94 94),(R u79 Z341 79)⟩,⟨(R u32 Z1187 32),Z5089,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z6092 u116 116),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u108 Z3109 108),(R Z6747 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4238 u112 112),(R (R Z7554 u88 88) u116 116),(R u15 Z530 15)⟩,⟨(R u90 Z1435 90),(R Z5294 u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2518 49),(R Z6230 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z6854 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4720 u112 112),Z7768,(R u15 Z734 15)⟩,⟨(R u36 Z1819 36),(R (R Z5678 u38 38) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2753,(R Z6439 u116 116),Z2753,Z2753⟩,⟨Z3491,Z7032,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3764,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u36 Z160 36)⟩,⟨Z982,(R Z4958 u76 76),Z982,Z982⟩,⟨Z2134,(R Z5998 u68 68),Z2134,Z2134⟩,⟨Z2992,Z6660,Z2992,Z2992⟩⟩,⟨⟨Z383,(R Z4056 u76 76),Z7382,Z383⟩,⟨(R u90 Z1265 90),(R Z5134 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2342,Z6132,Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z6767 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4434 u38 38) u102 102),(R Z7631 u116 116),(R Z591 u44 44)⟩,⟨(R Z1496 u94 94),(R (R Z5445 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2542 49),Z6272,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z6881 u68 68) u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4756,(R Z7816 u116 116),(R u79 Z753 79)⟩,⟨(R Z1896 u38 38),(R (R Z5799 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,(R Z6510 u94 94),Z2806,Z2806⟩,⟨Z3555,Z7067,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z7126 u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4811,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R Z5839 u112 112),Z2015,Z2015⟩,⟨Z2872,(R Z6558 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z247,Z3849,(R (R Z7262 u82 82) u116 116),Z247⟩,⟨(R Z1048 u22 22),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2171,Z6032,Z2171,Z2171⟩,⟨(R u63 Z3024 63),Z6710,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R (R Z7498 u88 88) u116 116),(R u65 Z446 65)⟩,⟨(R Z1363 u31 31),Z5210,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2380,(R Z6170 u82 82),Z2380,Z2380⟩,⟨Z3214,(R (R Z6804 u68 68) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z677,(R (R Z4592 u38 38) u102 102),(R (R Z7702 u94 94) u116 116),Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5497,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6362 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R Z6916 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R Z7155 u116 116),(R u1 Z39 1)⟩,⟨Z940,(R (R Z4874 u38 38) u102 102),Z940,Z940⟩,⟨(R u36 Z2047 36),(R Z5899 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2912,Z6587,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R (R Z7291 u82 82) u116 116),(R u15 Z308 15)⟩,⟨Z1141,(R (R Z5052 u76 76) u112 112),Z1141,Z1141⟩,⟨(R Z2214 u44 44),Z6067,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,(R (R Z6731 u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z491 90),Z4184,(R Z7527 u88 88),(R u90 Z491 90)⟩,⟨(R u32 Z1400 32),(R (R Z5277 u38 38) u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z6837 u68 68) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,Z4646,(R (R Z7731 u94 94) u116 116),Z712⟩,⟨(R u36 Z1773 36),Z5635,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2707 49),(R Z6395 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,(R Z6998 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R Z7180 u82 82),(R u1 Z101 1)⟩,⟨Z969,(R Z4918 u76 76),Z969,Z969⟩,⟨Z2107,(R Z5970 u68 68),Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R Z6620 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z4018,(R (R Z7350 u94 94) u116 116),Z349⟩,⟨Z1192,(R Z5098 u112 112),Z1192,Z1192⟩,⟨Z2295,(R Z6104 u82 82),Z2295,Z2295⟩,⟨(R Z3119 u116 116),(R (R Z6751 u68 68) u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4247,(R Z7562 u88 88),(R u79 Z555 79)⟩,⟨Z1464,(R Z5307 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z6244,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4734 u76 76),Z7781,(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1825 36),(R Z5698 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6455,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3498,Z7036,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3773,(R (R Z7227 u82 82) u94 94),(R u1 Z195 1)⟩,⟨Z986,(R Z4965 u76 76),Z986,Z986⟩,⟨Z2142,(R Z6006 u68 68),Z2142,Z2142⟩,⟨(R u90 Z2998 90),Z6666,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4072 u76 76),Z7394,(R (R Z402 u68 68) u88 88)⟩,⟨Z1277,(R (R Z5158 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2347,Z6138,Z2347,Z2347⟩,⟨Z3182,(R (R Z6776 u68 68) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z632 15),(R Z4454 u112 112),(R Z7636 u94 94),(R u15 Z632 15)⟩,⟨(R u32 Z1504 32),Z5452,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2546 49),(R Z6283 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6887 u88 88),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z758,Z4766,Z7821,Z758⟩,⟨(R Z1918 u102 102),(R (R (R Z5803 u38 38) u102 102) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2824 63),(R Z6526 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3561,(R Z7087 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,Z7133,(R u65 Z26 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4835,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2024,Z5851,Z2024,Z2024⟩,⟨Z2882,Z6563,Z2882,Z2882⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3861,(R Z7272 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1057 86),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2175 108),Z6042,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3036 63),(R (R Z6717 u68 68) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4154 u38 38) u102 102),(R (R Z7509 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1370,Z5220,Z1370,Z1370⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6179 u82 82) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3224,(R (R Z6818 u68 68) u94 94),Z3224,Z3224⟩⟩,⟨⟨Z688,(R (R (R Z4606 u38 38) u102 102) u112 112),(R Z7714 u94 94),Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5506,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6371 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R Z6955 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R Z7160 u116 116),(R u1 Z43 1)⟩,⟨Z950,Z4891,Z950,Z950⟩,⟨Z2066,Z5947,Z2066,Z2066⟩,⟨(R u49 Z2926 49),(R Z6592 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3885,Z7299,(R u15 Z318 15)⟩,⟨(R Z1154 u31 31),(R Z5056 u76 76),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2223 108),Z6075,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3093,(R Z6738 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z503,Z4202,(R Z7532 u88 88),Z503⟩,⟨(R u32 Z1411 32),(R (R Z5282 u38 38) u102 102),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2477 u44 44),(R Z6218 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6842 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4694 u112 112),(R Z7738 u116 116),(R Z720 u94 94)⟩,⟨Z1809,(R Z5647 u112 112),Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z6411,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3458,Z7018,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R Z7186 u82 82),(R u65 Z127 65)⟩,⟨Z973,(R Z4924 u76 76),Z973,Z973⟩,⟨Z2112,(R Z5982 u68 68),Z2112,Z2112⟩,⟨Z2976,Z6631,Z2976,Z2976⟩⟩,⟨⟨Z359,(R Z4036 u112 112),Z7361,Z359⟩,⟨(R u32 Z1202 32),Z5115,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2326,Z6112,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z567,Z4340,(R Z7566 u88 88),Z567⟩,⟨(R Z1470 u31 31),Z5311,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2532 113),(R Z6252 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R (R Z6866 u68 68) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4742 u38 38) u76 76) u102 102),Z7802,(R u79 Z745 79)⟩,⟨(R u36 Z1834 36),Z5706,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2781,(R Z6483 u116 116),Z2781,Z2781⟩,⟨Z3510,(R Z7046 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3813,(R (R Z7240 u82 82) u94 94),(R u1 Z207 1)⟩,⟨Z990,(R Z4988 u76 76),Z990,Z990⟩,⟨Z2146,(R Z6015 u68 68),Z2146,Z2146⟩,⟨(R u90 Z3004 90),(R Z6691 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z406,(R (R (R Z4087 u38 38) u76 76) u102 102),(R (R Z7408 u88 88) u116 116),Z406⟩,⟨(R u90 Z1324 90),(R (R Z5162 u38 38) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2352,Z6144,Z2352,Z2352⟩,⟨Z3192,(R Z6789 u68 68),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z645 79),Z4464,Z7648,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5475 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6294 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,Z6897,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z762 15),Z4772,Z7829,(R u15 Z762 15)⟩,⟨Z1923,(R (R Z5810 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3579,(R (R Z7092 u88 88) u116 116),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R Z7118 u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4782,Z7839,(R u15 Z767 15)⟩,⟨Z2001,(R (R Z5815 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u127 Z2850 127),Z6543,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7248 u82 82),(R u65 Z226 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z4997 u76 76),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R u108 Z2163 108),(R Z6022 u68 68),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z3009 90),Z6700,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4110 u76 76),(R Z7458 u116 116),(R u1 Z423 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5177,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2361,(R Z6158 u116 116),Z2361,Z2361⟩,⟨Z3198,(R (R Z6796 u68 68) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R Z4498 u112 112),(R Z7690 u94 94),(R u79 Z657 79)⟩,⟨(R u32 Z1621 32),(R (R Z5480 u38 38) u102 102),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6326,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3327,(R (R Z6906 u82 82) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7144,(R u65 Z31 65)⟩,⟨Z917,Z4848,Z917,Z917⟩,⟨Z2030,(R Z5864 u112 112),Z2030,Z2030⟩,⟨Z2899,Z6571,Z2899,Z2899⟩⟩,⟨⟨(R u86 Z281 86),Z3873,(R Z7279 u82 82),(R u86 Z281 86)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z5039 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2180,Z6051,Z2180,Z2180⟩,⟨(R u127 Z3051 127),(R Z6723 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z472,Z4169,(R (R (R Z7519 u88 88) u94 94) u116 116),Z472⟩,⟨Z1388,Z5245,Z1388,Z1388⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6195 u82 82),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R Z3229 u94 94),(R Z6828 u68 68),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z694,(R (R Z4616 u38 38) u102 102),(R (R Z7720 u94 94) u116 116),Z694⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5618 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u36 Z2664 36),(R Z6379 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3417,(R Z6982 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7169,(R u65 Z70 65)⟩,⟨Z961,Z4902,Z961,Z961⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5959 u68 68),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2943 113),Z6603,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3976 u76 76),(R Z7313 u88 88),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),Z5070,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2271 108),Z6088,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3100 108),(R Z6744 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4224,(R (R Z7549 u88 88) u116 116),(R u15 Z518 15)⟩,⟨(R u90 Z1422 90),Z5291,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2511 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z6849 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4710 u112 112),(R Z7763 u116 116),(R u15 Z730 15)⟩,⟨(R Z1814 u100 100),(R (R Z5674 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),Z6426,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3467,Z7025,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3761,(R (R Z7208 u82 82) u88 88),(R u36 Z150 36)⟩,⟨Z979,(R Z4936 u76 76),Z979,Z979⟩,⟨Z2130,(R Z5994 u68 68),Z2130,Z2130⟩,⟨(R Z2989 u26 26),Z6647,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z375,Z4046,Z7376,Z375⟩,⟨(R Z1260 u26 26),Z5125,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,(R Z6128 u94 94),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4364,Z7617,(R Z588 u44 44)⟩,⟨Z1493,Z5440,Z1493,Z1493⟩,⟨(R u113 Z2538 113),Z6262,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6878 u68 68) u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4750 u76 76),Z7813,(R u79 Z750 79)⟩,⟨(R Z1892 u38 38),(R (R Z5795 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2794 86),(R Z6500 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3525,(R Z7054 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7122 u94 94),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4807,Z7851,(R u49 (R u1 Z821 1) 49)⟩,⟨Z2007,(R Z5828 u112 112),Z2007,Z2007⟩,⟨Z2860,Z6554,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),Z3845,(R (R Z7254 u82 82) u116 116),(R u65 Z238 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2167,(R Z6028 u68 68),Z2167,Z2167⟩,⟨Z3018,(R Z6706 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R Z4118 u76 76),Z7484,(R u65 Z437 65)⟩,⟨Z1355,Z5190,Z1355,Z1355⟩,⟨(R Z2370 u38 38),Z6163,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3208,(R (R Z6800 u68 68) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z669,Z4506,(R Z7696 u94 94),Z669⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5490 u112 112),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2597 49),(R Z6354 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R Z6913 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,Z7151,(R u1 Z36 1)⟩,⟨Z936,(R (R Z4871 u38 38) u102 102),Z936,Z936⟩,⟨Z2038,(R Z5871 u112 112),Z2038,Z2038⟩,⟨(R Z2909 u88 88),Z6579,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u86 Z290 86),Z3878,(R Z7288 u82 82),(R u86 Z290 86)⟩,⟨Z1129,(R Z5049 u76 76),Z1129,Z1129⟩,⟨Z2203,Z6063,Z2203,Z2203⟩,⟨(R u127 Z3062 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4176 u112 112),(R Z7523 u88 88),(R Z483 u26 26)⟩,⟨Z1393,Z5255,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z6833 u68 68) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,(R Z4636 u112 112),(R Z7728 u94 94),Z706⟩,⟨(R Z1763 u102 102),(R (R Z5623 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2669,(R (R Z6390 u88 88) u116 116),Z2669,Z2669⟩,⟨Z3434,(R Z6991 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R Z7174 u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z965,(R Z4914 u76 76),Z965,Z965⟩,⟨Z2095,(R (R Z5964 u68 68) u82 82),Z2095,Z2095⟩,⟨(R u113 Z2953 113),Z6616,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,Z7324,(R u79 Z343 79)⟩,⟨Z1189,Z5090,Z1189,Z1189⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6094,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3110,(R (R Z6748 u68 68) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z531 15),(R Z4240 u112 112),(R Z7555 u88 88),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5295,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2524 49),Z6234,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R Z6855 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4722,Z7772,(R u15 Z735 15)⟩,⟨(R u36 Z1821 36),(R (R Z5679 u38 38) u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2755,(R Z6440 u116 116),Z2755,Z2755⟩,⟨Z3493,Z7033,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3765,(R (R Z7213 u82 82) u88 88),(R u36 Z161 36)⟩,⟨Z983,(R (R Z4962 u76 76) u112 112),Z983,Z983⟩,⟨Z2135,(R Z5999 u68 68),Z2135,Z2135⟩,⟨Z2994,(R Z6662 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z394,(R Z4061 u76 76),Z7387,Z394⟩,⟨(R u90 Z1267 90),Z5135,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2343,Z6134,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R Z6768 u68 68) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R (R Z4436 u38 38) u102 102),Z7632,Z618⟩,⟨(R Z1497 u94 94),Z5447,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2543 49),Z6278,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4759 u38 38) u102 102),Z7817,(R u79 Z754 79)⟩,⟨Z1897,(R (R Z5800 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z6518 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3557,Z7078,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7127 u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4812,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,(R Z5843 u112 112),Z2016,Z2016⟩,⟨Z2875,(R Z6559 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R Z268 u22 22),Z3854,(R Z7266 u82 82),(R Z268 u22 22)⟩,⟨(R u86 Z1051 86),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2172,(R Z6034 u82 82),Z2172,Z2172⟩,⟨(R u63 Z3025 63),(R Z6713 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R Z7500 u88 88),(R u65 Z447 65)⟩,⟨(R Z1364 u31 31),(R (R Z5213 u38 38) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2381,(R Z6172 u82 82),Z2381,Z2381⟩,⟨Z3215,(R (R Z6805 u68 68) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z678,(R (R Z4594 u38 38) u102 102),(R Z7708 u94 94),Z678⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5503 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6363 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,(R Z6929 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,Z7156,(R u1 Z40 1)⟩,⟨Z941,(R (R Z4875 u38 38) u102 102),Z941,Z941⟩,⟨(R u36 Z2048 36),Z5915,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2917 49),Z6588,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R Z7292 u82 82),(R u15 Z309 15)⟩,⟨Z1142,(R (R Z5053 u76 76) u112 112),Z1142,Z1142⟩,⟨(R u108 Z2217 108),Z6068,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3073,(R Z6733 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z492,Z4186,(R (R Z7528 u88 88) u116 116),Z492⟩,⟨(R u32 Z1401 32),(R (R Z5278 u38 38) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6207 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z6838 u68 68) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z715,(R Z4659 u112 112),(R Z7732 u94 94),Z715⟩,⟨Z1785,Z5637,Z1785,Z1785⟩,⟨(R u49 Z2713 49),(R Z6398 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3452,(R Z7006 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,(R Z7181 u82 82),(R u1 Z104 1)⟩,⟨Z970,(R Z4919 u76 76),Z970,Z970⟩,⟨Z2108,(R (R Z5974 u68 68) u88 88),Z2108,Z2108⟩,⟨Z2961,Z6622,Z2961,Z2961⟩⟩,⟨⟨Z353,Z4026,Z7353,Z353⟩,⟨(R u32 Z1199 32),Z5099,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2300,Z6106,Z2300,Z2300⟩,⟨Z3124,(R (R Z6752 u68 68) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4250,(R Z7563 u88 88),(R u79 Z556 79)⟩,⟨Z1465,(R Z5308 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6246,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R Z6862 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4736 u76 76),(R Z7795 u116 116),(R u79 Z742 79)⟩,⟨(R u36 Z1828 36),(R Z5702 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6460,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3500,(R (R Z7042 u82 82) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3774,(R Z7234 u82 82),(R u1 Z200 1)⟩,⟨Z987,(R (R (R Z4982 u38 38) u76 76) u102 102),Z987,Z987⟩,⟨Z2143,(R Z6007 u68 68),Z2143,Z2143⟩,⟨(R u90 Z3001 90),Z6667,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4074 u76 76),(R Z7395 u116 116),(R Z403 u88 88)⟩,⟨Z1287,(R (R Z5159 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2348,Z6139,Z2348,Z2348⟩,⟨Z3184,(R Z6777 u68 68),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z633 15),(R Z4456 u112 112),(R (R Z7640 u94 94) u116 116),(R u15 Z633 15)⟩,⟨Z1510,Z5453,Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6286,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z6890 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),Z4767,Z7822,(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),(R (R Z5804 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6527 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3572,(R Z7088 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R Z7134 u116 116),(R u65 Z27 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4836,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2025,(R Z5853 u112 112),Z2025,Z2025⟩,⟨Z2883,Z6564,Z2883,Z2883⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3863,(R Z7274 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),(R (R Z5032 u76 76) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2176 108),Z6043,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3037 63),(R Z6719 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,(R (R Z4156 u38 38) u102 102),(R (R Z7512 u88 88) u94 94),Z455⟩,⟨Z1371,Z5221,Z1371,Z1371⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6182 u82 82),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R Z3225 u94 94),(R Z6819 u68 68),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z689,(R (R (R Z4608 u38 38) u102 102) u112 112),(R (R Z7715 u94 94) u116 116),Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5507,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2645 u116 116),(R Z6372 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3397,(R Z6958 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,Z7161,(R u1 Z44 1)⟩,⟨Z951,(R Z4894 u112 112),Z951,Z951⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5954 u68 68),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2927 49),Z6594,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R Z7307 u88 88),(R u15 Z320 15)⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨(R u108 Z2224 108),Z6078,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),(R Z6739 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z504 90),Z4204,(R (R Z7536 u88 88) u116 116),(R u90 Z504 90)⟩,⟨(R u32 Z1412 32),(R (R Z5283 u38 38) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2478,(R Z6219 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3250 127),(R Z6844 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4696 u112 112),Z7740,(R Z721 u94 94)⟩,⟨Z1810,(R Z5649 u112 112),Z1810,Z1810⟩,⟨(R u113 Z2732 113),Z6412,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3460,(R Z7019 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R (R Z7203 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z974,(R (R (R Z4928 u38 38) u76 76) u102 102),Z974,Z974⟩,⟨Z2113,(R (R Z5986 u68 68) u94 94),Z2113,Z2113⟩,⟨Z2977,Z6639,Z2977,Z2977⟩⟩,⟨⟨Z365,Z4038,(R Z7367 u116 116),Z365⟩,⟨Z1235,(R (R Z5118 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2327,(R Z6114 u88 88),Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z576,Z4348,Z7596,Z576⟩,⟨(R Z1471 u31 31),Z5312,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2533 113),Z6254,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R Z6868 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4743 u76 76),Z7804,(R u79 Z746 79)⟩,⟨(R u36 Z1837 36),Z5707,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u86 Z2783 86),(R Z6484 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3517,(R Z7047 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3814,(R (R Z7241 u82 82) u94 94),(R u1 Z211 1)⟩,⟨Z995,(R Z4989 u76 76),Z995,Z995⟩,⟨Z2153,(R Z6016 u68 68),Z2153,Z2153⟩,⟨Z3005,(R Z6692 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7412 u94 94),(R u1 Z411 1)⟩,⟨(R u90 Z1330 90),(R (R Z5163 u38 38) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2354,Z6147,Z2354,Z2354⟩,⟨Z3194,(R (R Z6790 u68 68) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4466,(R Z7649 u116 116),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5476 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6295 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,(R Z6898 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4775 u38 38) u102 102),(R Z7831 u116 116),(R u15 Z763 15)⟩,⟨Z1977,(R (R (R Z5811 u38 38) u102 102) u112 112),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3585,(R Z7093 u88 88),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29975 ok29975)
