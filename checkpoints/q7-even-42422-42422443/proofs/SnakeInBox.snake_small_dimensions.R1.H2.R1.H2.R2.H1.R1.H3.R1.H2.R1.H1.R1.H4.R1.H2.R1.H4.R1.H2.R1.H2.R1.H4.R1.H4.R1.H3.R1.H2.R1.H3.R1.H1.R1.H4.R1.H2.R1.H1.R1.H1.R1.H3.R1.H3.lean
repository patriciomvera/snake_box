import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 7231970454783723536440) (lf 57349)) (node (lf 58827831894059) (lf 1116978477548240924) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960038027404) (lf 127556167467103) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846315731) (lf 7305793433487435923464) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 89619861667856) (lf 9003002003250161090620) (lf 1138699)) (node (lf 134152768102578) (lf 105558753935400) (lf 134152768102578) (lf 134152768102578)) (node (lf 119311441649815) (lf 118753631862804) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185273) (lf 7969840193544191967244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422724115) (lf 13087703124) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 864791189650931766) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2097368) (lf 882808887433527356) (lf 2097368) (lf 2097368)) (node (lf 1958079) (lf 882808885621522452) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 981897981551394894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112163408068740) (lf 117661569302606) (lf 112163408068740) (lf 112163408068740)) (node (lf 136905372803303) (lf 134153237332076) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 8560136018197622521894) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597575) (lf 3318163) (lf 7453376419664914595896) (lf 1597575)) (node (lf 61026049810471) (lf 8043618171436002656284) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583932433) (lf 909832137216704520) (lf 7583932433) (lf 7583932433)) (node (lf 139104664576181) (lf 8560262102494514708488) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 8560235113882099269700) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 138546787287080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040025) (lf 891817740720455718) (lf 2040025) (lf 2040025)) (node (lf 16980598971) (lf 8117477196528920117260) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046450943836164) (lf 1116992774085738550) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100906021045) (lf 8855401025763917086774) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892547) (lf 990899682979577924) (lf 1892547) (lf 1892547)) (node (lf 2105585) (lf 972886377069330452) (lf 2105585) (lf 2105585))) (node (node (lf 778263) (lf 1117012565295038554) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 138553095848026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 828737101985120264) (lf 16040943819) (lf 16040943819)) (node (lf 3473719) (lf 972868786225610790) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 8117540271112959230008) (lf 4630683653)) (node (lf 1974447) (lf 927827290783072284) (lf 1974447) (lf 1974447)) (node (lf 981902380672499858) (lf 860285394758287372) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 972854491231715340) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940485) (lf 1135014318951071772) (lf 9002956972751445442630) (lf 9731940485)) (node (lf 66524279136297) (lf 864791196093382710) (lf 66524279136297) (lf 66524279136297)) (node (lf 990912328639266970) (lf 945860936517435434) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 114852675792889672658419804) (lf 1098955282677858316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14564139159) (lf 918839888039215168) (lf 14564139159) (lf 14564139159)) (node (lf 516143) (lf 9298276008120105762874) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 972888583004946506) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 1044956066809085972) (lf 3227913) (lf 3227913))) (node (node (lf 19596115972) (lf 1134986279256391696) (lf 19596115972) (lf 19596115972)) (node (lf 8043708269824413548682) (lf 9298239989218691383372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 7748380183268449107976) (lf 7449927727) (lf 7449927727)) (node (lf 3547567) (lf 9002839863767970807850) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 9002893916859104002108) (lf 11208351879)) (node (lf 133602945179827) (lf 12080283688) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610181) (lf 1044912086343999500) (lf 64327403610181) (lf 64327403610181)) (node (lf 66527500640313) (lf 9002776796880513089548) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892706443) (lf 138549404860456) (lf 972892975481421906) (lf 13892706443)) (node (lf 33539064487979) (lf 14631207002) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492372788972978204) (lf 972882534818578482) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056887) (lf 1044928579017981972) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 16107462768) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 9298086860234290741312) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1098993770618060882) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 7231925408891845099558) (lf 3375389) (lf 3375389))) (node (node (lf 1035923583015338118) (lf 138548129792016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315497029) (lf 1135043453861691476) (lf 7315497029) (lf 7315497029)) (node (lf 13577380161132323242088) (lf 7231952413996934955016) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293515) (lf 9002839868166017318962) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155655) (lf 3227993) (lf 7969840217733447778360) (lf 155655)) (node (lf 1342130966965346314) (lf 837768497206870044) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 7449731147) (lf 630578720997998600) (lf 7449731147) (lf 7449731147)) (node (lf 68727597867123) (lf 8117450172732132589576) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2885902347) (lf 864780748316999696) (lf 7969885260326791331908) (lf 2885902347)) (node (lf 31339772796967) (lf 13825065000) (lf 31339772796967) (lf 31339772796967)) (node (lf 972895731106496662) (lf 127550328922132) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445854497302812229816) (lf 7305793435686459179020) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5570453523) (lf 131953476264048) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 12214501430) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 1044940129527726140) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 972880879511109652) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730829) (lf 117660831105108) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 6789032397843495747592) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309867) (lf 7748515307749944885286) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3228003) (lf 9002902921859335503928) (lf 1335443)) (node (lf 11142328850567594819598) (lf 864776895999770652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271052682756112) (lf 990896930509520904) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 139104664461493) (lf 9003001974662858768392) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 42333143965709) (lf 10940022812) (lf 8560262135479863541828) (lf 42333143965709)) (node (lf 101717107859607) (lf 837768498414829614) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 990896932522786854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 8117513225325939146764) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659591) (lf 13087752250) (lf 5838659591) (lf 5838659591)) (node (lf 106115557138589) (lf 9150449853951027707962) (lf 106115557138589) (lf 106115557138589)) (node (lf 1925283) (lf 107764958199876) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 945866977925742612) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 1135039058432458864) (lf 1269903) (lf 1269903)) (node (lf 50032947060747) (lf 927853679062138956) (lf 50032947060747) (lf 50032947060747)) (node (lf 15772246187) (lf 909801896485748744) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 1044926380263669798) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 8560280143281303289912) (lf 13221601413)) (node (lf 1974417) (lf 1134992876326518812) (lf 1974417) (lf 1974417)) (node (lf 48933972369477) (lf 882782499154460684) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 1098955282677137420) (lf 16577880247) (lf 16577880247))) (node (node (lf 13758472325) (lf 102265520603176) (lf 1098987168515063878) (lf 13758472325)) (node (lf 1405189058262908968) (lf 12483723322) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1810525) (lf 1044928579018416170) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 882796790993436692) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14497022102) (lf 981890282822516800) (lf 14497022102) (lf 14497022102)) (node (lf 1564847) (lf 117660629778496) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 1044946171204460618) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 134148204101652) (lf 3178765) (lf 3178765))) (node (node (lf 19596607492) (lf 102264245534736) (lf 19596607492) (lf 19596607492)) (node (lf 1679437) (lf 1135020364117213262) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 747672312182259720) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 8560172049193664806954) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 8117477222917199183932) (lf 13356032135)) (node (lf 133603213631667) (lf 12214255656) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995510293) (lf 1098955282677751820) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643491687329514818043960) (lf 7231952416195958210572) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1187857) (lf 918841538044854318) (lf 9003002015344788996178) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 112162266316876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 1098983324385181746) (lf 16980353229) (lf 16980353229)) (node (lf 974959) (lf 97863783038996) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 16913031292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 8043744292016778559552) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 118760074477656) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 9002812839971183280166) (lf 3522845) (lf 3522845))) (node (node (lf 2751782921) (lf 1116971880478834704) (lf 2751782921) (lf 2751782921)) (node (lf 7315496973) (lf 9150666042126304673878) (lf 7315496973) (lf 7315496973)) (node (lf 1990771) (lf 8117396129536604045320) (lf 1990771) (lf 1990771)) (node (lf 3244369) (lf 7748515314347014651954) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 9002857885863061717048) (lf 1106053)) (node (lf 15772115115) (lf 1135006072613863452) (lf 15772115115) (lf 15772115115)) (node (lf 130855776895174) (lf 860280996443275272) (lf 130855776895174) (lf 130855776895174)) (node (lf 112434676557187077582389332) (lf 9002902895471056437256) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10403029131) (lf 107212048072720) (lf 7748542345840383574084) (lf 10403029131)) (node (lf 65424767508519) (lf 16107044904) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 134153237331988) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 8117450174931155845132) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 12215148598) (lf 14161240211) (lf 14161240211)) (node (lf 1423205656265465914) (lf 138550679928886) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 13060808272824844976194) (lf 891820491177246788) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8657969217) (lf 1098981670956531732) (lf 8657969217) (lf 8657969217))) (node (node (lf 990895282651873420) (lf 136350381572180) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736546106338197510) (lf 16643981396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 7748263089678137262088) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 9002893904764476096550) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3211625) (lf 8560199078488010473528) (lf 872488965)) (node (lf 16040452267) (lf 113260167282716) (lf 16040452267) (lf 16040452267)) (node (lf 63228026183699) (lf 105012488142856) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135041812513980596) (lf 747674506507747340) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887797112474236461066) (lf 927848736091652124) (lf 990899677409542212) (lf 9887797112474236461066)) (node (lf 7010591510958326464662) (lf 837765193840148526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 1098983323579875366) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 8560262104693537964044) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1499287) (lf 963877535123947578) (lf 1499287) (lf 1499287)) (node (lf 16980091061) (lf 131953878499386) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 909835982755938374) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 972892974139195412) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 702640712344371216) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 981896874993287244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314408036) (lf 1044909887320129544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522875) (lf 9002812842170206535722) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3309941) (lf 9003056044246666379320) (lf 4764803079)) (node (lf 63225878470707) (lf 9298275991627431346204) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045651) (lf 909804096918732812) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 6936723446222775697420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 548904) (lf 945866979670638666) (lf 3154255887)) (node (lf 136901614297269) (lf 12886376512) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605901) (lf 1098971775352168490) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224522429) (lf 1044926379994693652) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959660571) (lf 13691543628) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 138551351017536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 1098989367538212938) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 7231889380094826070054) (lf 3293453) (lf 3293453))) (node (node (lf 30239724199943) (lf 864770298930003984) (lf 30239724199943) (lf 30239724199943)) (node (lf 5167996941) (lf 9150666037728258162766) (lf 5167996941) (lf 5167996941)) (node (lf 16040911055) (lf 7231889363602151653384) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 9002956957358282653738) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 7969939299124273365052) (lf 1188959098322862084)) (node (lf 8929061900174174208146) (lf 864793387331960872) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587207) (lf 105015708942356) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 7969822179145682452492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 2214731789) (lf 100067639058486) (lf 9003002018643323879512) (lf 2214731789)) (node (lf 138001394393267) (lf 131953475846228) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 909832140437930040) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 891813885987192852) (lf 2105595) (lf 2105595))) (node (node (lf 18143888187405) (lf 981896882039767116) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 113263388508236) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 1044956066809110620) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 7453313359374526644262) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241161) (lf 9298122862643030704144) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468941) (lf 9298276037806919712880) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332403) (lf 7231970428395444469768) (lf 8255332403) (lf 8255332403)) (node (lf 3162451) (lf 9002902918560800620594) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 8117450199120411656248) (lf 1597573)) (node (lf 1548429) (lf 9150404801462079504412) (lf 1548429) (lf 1548429)) (node (lf 1071970524325265550) (lf 882780298319224840) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13724936101522781798484) (lf 8117513223126915891208) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624270987) (lf 85766403588124) (lf 909834884116725828) (lf 13624270987)) (node (lf 65424633258007) (lf 1135020364117164072) (lf 65424633258007) (lf 65424633258007)) (node (lf 189124053770326) (lf 860288695038050342) (lf 189124053770326) (lf 189124053770326)) (node (lf 8255135803) (lf 8560181039900245147660) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243008891726479364) (lf 963877534855512118) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953559227) (lf 9298086854736732602422) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 945863686705791044) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 990899676335603732) (lf 17249050817) (lf 17249050817))) (node (node (lf 221207) (lf 1080981571400237142) (lf 221207) (lf 221207)) (node (lf 1035945575865442498) (lf 136353804124246) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960523) (lf 9002641686692668473352) (lf 7449960523) (lf 7449960523)) (node (lf 3227955) (lf 7969939287029645459494) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 8117513249515194957880) (lf 1409392645)) (node (lf 131403384938639) (lf 131951865233436) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020455122562727954) (lf 1098953083654496264) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 882782497342128140) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940491) (lf 981874339434151964) (lf 1098986069003436100) (lf 9731940491)) (node (lf 9076653868811560468630) (lf 136351119769646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 860290894329774122) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889492541) (lf 990868891083964428) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 9298086856935755857978) (lf 1564735) (lf 1564735)) (node (lf 860261) (lf 108864469827654) (lf 860261) (lf 860261)) (node (lf 3408135) (lf 990910671452045332) (lf 3408135) (lf 3408135))) (node (node (lf 4362346513) (lf 9664004112) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455051) (lf 9150548943038434689100) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314358860) (lf 6789149491433807593480) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3408193) (lf 7748461266753439596586) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 7969876248729490063420) (lf 9597689991)) (node (lf 1378164161762451474) (lf 102266661453864) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 64327135158293) (lf 972854491702034444) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 8560036924712169029644) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956875) (lf 117658683621416) (lf 9003002010946742485066) (lf 9731956875)) (node (lf 16711622837) (lf 13691682892) (lf 16711622837) (lf 16711622837)) (node (lf 51132995575837) (lf 882803389875388466) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609606779068) (lf 846770192460890132) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10537361547) (lf 1335380) (lf 10537361547) (lf 10537361547)) (node (lf 12953559225) (lf 9150503900445091135552) (lf 12953559225) (lf 12953559225)) (node (lf 7986798631) (lf 1044950569250971730) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 8560054953404329705510) (lf 3178773) (lf 3178773))) (node (node (lf 10847144907794660253702) (lf 117657408552976) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59929625469003) (lf 1080981565829988436) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 6936777487219280986120) (lf 1974385) (lf 1974385)) (node (lf 3342663) (lf 9003056036550084984874) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188972292932182020) (lf 105564055560256) (lf 8117540273311982485564) (lf 1188972292932182020)) (node (lf 134702859460787) (lf 1116994970222805032) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441748167) (lf 111063492804628) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 9002839847275296391180) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731940489) (lf 1474723) (lf 1044956067077619804) (lf 9731940489)) (node (lf 138001260044443) (lf 7527109351664846848054) (lf 138001260044443) (lf 138001260044443)) (node (lf 17181671640) (lf 105015709368376) (lf 17181671640) (lf 17181671640)) (node (lf 2056439) (lf 990893079265738772) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 1135019264605519939) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 131955086458956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 127556167499880) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309861) (lf 9002839861568947552294) (lf 3309861) (lf 3309861))) (node (node (lf 57728185999369) (lf 864776894657396764) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793800333) (lf 105014501302310) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 8117414143935113560072) (lf 16443662547) (lf 16443662547)) (node (lf 3293523) (lf 9003001997752602951730) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 7305757431078695960632) (lf 90117)) (node (lf 1342104577880973322) (lf 1134992876326158364) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 120960037978252) (lf 12818677855) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846315699) (lf 7453367386077380771848) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812045835) (lf 98966986424336) (lf 1044938474891575356) (lf 1812045835)) (node (lf 134153036538034) (lf 1080969471201902632) (lf 134153036538034) (lf 134153036538034)) (node (lf 135804116164807) (lf 120959097602068) (lf 135804116164807) (lf 135804116164807)) (node (lf 136904835801273) (lf 8560136003903971360780) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5570207763) (lf 117659825102934) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 9298023804341949300790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 945860937725395004) (lf 843877) (lf 843877)) (node (lf 1153058960071049406) (lf 891816085010481172) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 103914386186381) (lf 1080977173353726030) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026932878448541828) (lf 119860592590926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803301) (lf 134148204101727) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 846767996659007526) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3514795) (lf 7969885253729721565240) (lf 1204363)) (node (lf 11142112669538808283150) (lf 8855274910680699322396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 184725470298188) (lf 909801897895477256) (lf 184725470298188) (lf 184725470298188)) (node (lf 139104933028069) (lf 9002983960264349253640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155085) (lf 837759151358033948) (lf 945863681135755332) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 981902372551442472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 909832139229970470) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8560199054298754662412) (lf 16846315739) (lf 16846315739))) (node (node (lf 1243039678521843716) (lf 1135007172595253302) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12685107357) (lf 105565599039546) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 990899676537126980) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 1044943972181000212) (lf 17248952513) (lf 17248952513))) (node (node (lf 778255) (lf 1135026963804553306) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 136355548954736) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 846751500763037704) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 9002983976757023670310) (lf 3506487) (lf 3506487)))) (node (node (node (lf 565253) (lf 3342701) (lf 8560262128882793775160) (lf 565253)) (node (lf 16174817455) (lf 7896134290838605381660) (lf 16174817455) (lf 16174817455)) (node (lf 1089988771729391762) (lf 860288693293219852) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 990868890009632780) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537279629) (lf 12080144424) (lf 9003002008747719229510) (lf 10537279629)) (node (lf 66524816023593) (lf 12215287862) (lf 66524816023593) (lf 66524816023593)) (node (lf 1126020867820241050) (lf 972882534281707562) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672658288700) (lf 765703198936973332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14564139145) (lf 927847087293972544) (lf 14564139145) (lf 14564139145)) (node (lf 1581247) (lf 112163071557696) (lf 1581247) (lf 1581247)) (node (lf 958565) (lf 972888576562495562) (lf 958565) (lf 958565)) (node (lf 3293449) (lf 1098999263142838292) (lf 3293449) (lf 3293449))) (node (node (lf 19596607528) (lf 12080775184) (lf 19596607528) (lf 19596607528)) (node (lf 8634004080183119200394) (lf 963883575726997582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 7969741112153366380552) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 8560136020396645777450) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 7748524327043827548220) (lf 13355835527)) (node (lf 102816485367955) (lf 117659824472104) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972254741) (lf 105012756578316) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950943320) (lf 8560090967907697573900) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13892706439) (lf 138546787147816) (lf 9002984000946279481426) (lf 13892706439)) (node (lf 67624059232307) (lf 16107602032) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832853197) (lf 990896933328093234) (lf 14832853197) (lf 14832853197)) (node (lf 1056863) (lf 93465736462356) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 16107724912) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 1080969471202066496) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1098993765584724050) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 7453286337776762372134) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981061849222) (lf 9150503874056812068880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167947789) (lf 8855419057754612645974) (lf 5167947789) (lf 5167947789)) (node (lf 16175194345) (lf 7453313342881852227592) (lf 16175194345) (lf 16175194345)) (node (lf 3342667) (lf 8117414167024857743410) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 8117414170323392626744) (lf 155659)) (node (lf 12550791339) (lf 864790094971142172) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 105012487421960) (lf 7449731143) (lf 7449731143)) (node (lf 66528306159701) (lf 8560172030501967134728) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5033517067) (lf 878307490117713936) (lf 8560181070686570725444) (lf 5033517067)) (node (lf 31339772796951) (lf 688168) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004270019068054) (lf 7248273428) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9187586568371679461560) (lf 7453367388276404027404) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013723795) (lf 138550546030716) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 117659958689846) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1044938474623066172) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 990895278289027092) (lf 8658067521) (lf 8658067521))) (node (node (lf 103364630364300) (lf 119857706909780) (lf 103364630364300) (lf 103364630364300)) (node (lf 56630687883271) (lf 14362001492) (lf 56630687883271) (lf 56630687883271)) (node (lf 136355080093924) (lf 6936606350433440595976) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359023) (lf 7969876236634862157862) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3309923) (lf 7748542339243313807416) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 8855301932278463594524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 184725470298128) (lf 990866691188293640) (lf 184725470298128) (lf 184725470298128)) (node (lf 1135043461982863588) (lf 1044909887589253128) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887580933094851559428) (lf 13087506460) (lf 972885278900027460) (lf 9887580933094851559428)) (node (lf 135802102669479) (lf 98967724130350) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 1044940128051331110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 8560235083095773691916) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 918836589504331834) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472885) (lf 112162668904506) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990851) (lf 107759388057668) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 972888576092618772) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 1135043456478969976) (lf 1564827) (lf 1564827)) (node (lf 58829040082955) (lf 9150512914241415659596) (lf 58829040082955) (lf 58829040082955)) (node (lf 1126030764498567338) (lf 945830694041583624) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391803) (lf 9003056034351061729318) (lf 3391803) (lf 3391803)))) (node (node (node (lf 107761535877253) (lf 3178869) (lf 990893080339775544) (lf 107761535877253)) (node (lf 16174817425) (lf 8043744272225569259548) (lf 16174817425) (lf 16174817425)) (node (lf 64327403610195) (lf 891817738975625228) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781975) (lf 6272640659568023879692) (lf 16577781975) (lf 16577781975))) (node (node (lf 13758603405) (lf 105564055535656) (lf 7969939306820854759498) (lf 13758603405)) (node (lf 1405189058732695592) (lf 918836590645182522) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 51133398294605) (lf 105014769844266) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067049149) (lf 945847186716147732) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 118759605059720) (lf 1080971125838446656) (lf 118759605059720) (lf 118759605059720)) (node (lf 1581121) (lf 119859653066816) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 111063493083210) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 6567806593440074252326) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 8043618164838932889616) (lf 1368103) (lf 1368103)) (node (lf 5167996997) (lf 8043744299713359953998) (lf 5167996997) (lf 5167996997)) (node (lf 16175194287) (lf 9002758780282980319240) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 882798992701292586) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 8560199080687033729084) (lf 7305658333200028598407)) (node (lf 6863008549520194945170) (lf 918834384642424872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045589) (lf 105014500835348) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445145505848) (lf 7305739392490930634764) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1140973581) (lf 927848737299611694) (lf 1044950569519480914) (lf 1140973581)) (node (lf 94905178124558541550600218) (lf 1135019268364009548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832738461) (lf 860290895269298232) (lf 14832738461) (lf 14832738461)) (node (lf 974943) (lf 1098976173398310932) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 927853686511222860) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 8855401031261475225664) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 118754504335448) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 6936804525309719674918) (lf 3359007) (lf 3359007))) (node (node (lf 7046766631) (lf 1134986279256752144) (lf 7046766631) (lf 7046766631)) (node (lf 59929625468997) (lf 9298239994716249522262) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 8560117987306438590472) (lf 7852679251) (lf 7852679251)) (node (lf 3260753) (lf 7969876243231931924530) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 7453367412465659838520) (lf 1138821)) (node (lf 8633913991695749628042) (lf 7084369465202851627036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813011087502) (lf 860285394489851912) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724936103172250681444) (lf 7748542312855034740744) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476770955) (lf 981891930814890000) (lf 7969903274725300846660) (lf 11476770955)) (node (lf 65424767508503) (lf 16643981352) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426882133) (lf 134148203995156) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615675) (lf 8560172032700990390284) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 918841538581725238) (lf 14161436819) (lf 14161436819)) (node (lf 1423205656064114716) (lf 7896125297933001785398) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892581) (lf 891820484734795844) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 909834881834975252) (lf 17249050873) (lf 17249050873))) (node (node (lf 120958896808076) (lf 138549404860500) (lf 120958896808076) (lf 120958896808076)) (node (lf 12027736550504384708614) (lf 16912449620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 8117197971152999383048) (lf 8255283307) (lf 8255283307)) (node (lf 3506479) (lf 7748542329347709157414) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 909828287046959160) (lf 1409359877)) (node (lf 11745419407) (lf 10469670940) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 74774039224328) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982748852) (lf 765688905285664780) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9887797112474035109892) (lf 89620667334684) (lf 9003002007648207601732) (lf 9887797112474035109892)) (node (lf 9076653869361651925158) (lf 864786791604420654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 1098969576328912934) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 972854492574449676) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1761431) (lf 981886984287633466) (lf 1761431) (lf 1761431)) (node (lf 139100905971869) (lf 136351925076026) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315726437) (lf 990900776048754758) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 990907372917112852) (lf 3293443) (lf 3293443))) (node (node (lf 104463940632718) (lf 8855139796094808195088) (lf 104463940632718) (lf 104463940632718)) (node (lf 99740291233316286277107722) (lf 1135019264605585484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429734148749317144652) (lf 74774038609928) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3277117) (lf 6936804527508742930474) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 1098979471933669432) (lf 2617434119)) (node (lf 63225610002451) (lf 11677319208) (lf 63225610002451) (lf 63225610002451)) (node (lf 51132995624981) (lf 945860934504169484) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 7231871351402665394188) (lf 2039929) (lf 2039929))) (node (node (lf 3154239499) (lf 1597480) (lf 9002956974950468698186) (lf 3154239499)) (node (lf 12953526455) (lf 918839889180065856) (lf 12953526455) (lf 12953526455)) (node (lf 51133398229021) (lf 860288695843356722) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104664395965) (lf 91266713174036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 13691805772) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 918839882737614912) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 972892981051457618) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 7453250308979743342630) (lf 3326221) (lf 3326221))) (node (node (lf 56628540203047) (lf 112159850332176) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 9298239990318203011150) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 7748398197666958622728) (lf 16040911023) (lf 16040911023)) (node (lf 3227975) (lf 8560262121186212380714) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 8117513251714218213436) (lf 9740061023700435124228)) (node (lf 8929061901273685835922) (lf 12482723880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151174) (lf 105015977410580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456473) (lf 8117396131735627300876) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10035172900632860393480) (lf 107214598996022) (lf 1044953868054364248) (lf 10035172900632860393480)) (node (lf 102816351084699) (lf 138550545711188) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 945860937456959544) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 909828284765110292) (lf 2105591) (lf 2105591))) (node (node (lf 33537319477269) (lf 1080976068271767619) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940565911115702338) (lf 13690896460) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 66528037642281) (lf 120959097733212) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 7969822193439333613606) (lf 3195173) (lf 3195173))) (node (node (lf 3825541129) (lf 9150666003643397701648) (lf 3825541129) (lf 3825541129)) (node (lf 121509793849541) (lf 105012488036360) (lf 121509793849541) (lf 121509793849541)) (node (lf 7718199347) (lf 7305757404690416893960) (lf 7718199347) (lf 7718199347)) (node (lf 3195219) (lf 9002920932959310135346) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3244381) (lf 8560172056890246201400) (lf 1138823)) (node (lf 12617859212) (lf 7084387479601361141788) (lf 12617859212) (lf 12617859212)) (node (lf 7583948877) (lf 882810539452432392) (lf 7583948877) (lf 7583948877)) (node (lf 13724936103172250566740) (lf 8560235080896750436360) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11476885643) (lf 878297595318222876) (lf 9002920942854914785348) (lf 11476885643)) (node (lf 65424633159703) (lf 117653516222504) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 860290894061338662) (lf 16711885015) (lf 16711885015)) (node (lf 16980599027) (lf 9002902897670079692812) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046450943836164) (lf 981884785264377910) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139101174472891) (lf 1116992771199762486) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 1044942872669356052) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 1117010366271782998) (lf 221199) (lf 221199)) (node (lf 963883583311200390) (lf 138552827412566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255266891) (lf 747672307484491784) (lf 8255266891) (lf 8255266891)) (node (lf 3277107) (lf 8560235097389424853030) (lf 3277107) (lf 3277107)))) (node (node (node (lf 106501) (lf 3195245) (lf 8560235107285029503032) (lf 106501)) (node (lf 8781505959233624260750) (lf 136349911810076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 105012755857420) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 891789696731086860) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246859) (lf 1080971123422527516) (lf 7748542346939895201862) (lf 10537246859)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 882810541734133802) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 9003001976861882023948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1135009369000935482) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 108858899685446) (lf 7852630117) (lf 7852630117)) (node (lf 3457287) (lf 1044953867785797652) (lf 3457287) (lf 3457287))) (node (node (lf 1368227) (lf 918813493921382416) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 9298122895628379537484) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 6936723444023752441864) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 7969822195638356869162) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 8117450201319434911804) (lf 10134560903)) (node (lf 1378164162030886930) (lf 105565196386344) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 51133264076869) (lf 990896930777956364) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306077785) (lf 9002758782482003574796) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956871) (lf 117660831105064) (lf 1044946171472969802) (lf 9731956871)) (node (lf 16711688377) (lf 13825900622) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 891817741525762098) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054572732) (lf 909820588183601172) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550643867) (lf 1597524) (lf 12550643867) (lf 12550643867)) (node (lf 17248559289) (lf 927847081992372288) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 115461539594322) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 765703203366191142) (lf 3277077) (lf 3277077))) (node (node (lf 10847144912192706764806) (lf 119856431841296) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51132458688525) (lf 1117010363385823316) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211053) (lf 7231925392399170682888) (lf 7584211053) (lf 7584211053)) (node (lf 3162443) (lf 1098971775352274986) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907719) (lf 10939433027) (lf 8560262131081817030716) (lf 9731907719)) (node (lf 134702859493557) (lf 1135009369000722472) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415315) (lf 115461539381268) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238713) (lf 7231970430594467725324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 79724123619464) (lf 1597620) (lf 9003056064037875679324) (lf 79724123619464)) (node (lf 7010609527555859234970) (lf 837769591886659638) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1802456) (lf 1098983324787834936) (lf 1802456) (lf 1802456)) (node (lf 2056431) (lf 1044936275599491092) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 1135019269370642508) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115943859833552900) (lf 136353133035596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004648) (lf 127550597431391) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326245) (lf 7231970444888118886438) (lf 3326245) (lf 3326245))) (node (node (lf 10920940896786378440712) (lf 10469310492) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027460) (lf 105014769737770) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662515) (lf 8560136001704948105224) (lf 16443662515) (lf 16443662515)) (node (lf 3342675) (lf 1044932977333436466) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 7453331383668640809016) (lf 155653)) (node (lf 1342130966965370923) (lf 7084333436405832597532) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695823) (lf 134153237332063) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 7748515291257270468616) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 819744752043212816) (lf 9003056046445689634876) (lf 2885787659)) (node (lf 134153036562613) (lf 1135012667535654952) (lf 134153036562613) (lf 134153036562613)) (node (lf 118211661586583) (lf 120952655151124) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360920) (lf 846753703007846412) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3422740499) (lf 117660831875158) (lf 3422740499) (lf 3422740499)) (node (lf 1548349) (lf 112162400469046) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 972882535489667132) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 909830483788398612) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 1117005968225271886) (lf 121506572230797) (lf 121506572230797)) (node (lf 125357547602052) (lf 131955220676686) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621465828) (lf 630578715964833800) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 9002857875967457067046) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3162467) (lf 8560181064089500958776) (lf 1335435)) (node (lf 11142328850567594852390) (lf 9150422815860589019164) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 184723188580368) (lf 945860934235734024) (lf 184723188580368) (lf 184723188580368)) (node (lf 139104933028021) (lf 8560280116893024223240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944059559947) (lf 864780749122306076) (lf 9002956971651933814852) (lf 15944059559947)) (node (lf 101717107957927) (lf 1135043453861691432) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 945860936248999974) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 909804097791148044) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 864793388674187322) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 1044942878508122180) (lf 1990891) (lf 1990891)) (node (lf 2105537) (lf 108858899480596) (lf 2105537) (lf 2105537))) (node (node (lf 86441664369572614215221262) (lf 1135026965952036954) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 138554572243056) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 882780298318872584) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 8560280133385698639910) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 972878681830260792) (lf 9463472261)) (node (lf 1581201) (lf 9150512887853136592924) (lf 1581201) (lf 1581201)) (node (lf 1089990970752647314) (lf 860290892316508172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 1044912086343385100) (lf 16712130743) (lf 16712130743))) (node (node (lf 13758505101) (lf 13087703080) (lf 1044943972449714246) (lf 13758505101)) (node (lf 1405158271937331240) (lf 100067638411318) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1126020867820175514) (lf 990896932791222314) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672121417788) (lf 828753594659684372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12349259912) (lf 927848738507571264) (lf 12349259912) (lf 12349259912)) (node (lf 1564859) (lf 113262583201856) (lf 1564859) (lf 1564859)) (node (lf 827461) (lf 990902975072010314) (lf 827461) (lf 827461)) (node (lf 3326217) (lf 127550597431316) (lf 3326217) (lf 3326217))) (node (node (lf 160535408869380) (lf 98965710864400) (lf 160535408869380) (lf 160535408869380)) (node (lf 8634058123378647646346) (lf 1080977167783460942) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 8117315064743311228936) (lf 16175194347) (lf 16175194347)) (node (lf 3195205) (lf 7453367404769078444074) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 8560181066288524214332) (lf 11208417415)) (node (lf 133603213615283) (lf 138550545711144) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610133) (lf 76973062479884) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950943288) (lf 9002812825677532119052) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892968591) (lf 107214464729134) (lf 8560280157574954451026) (lf 13892968591)) (node (lf 32439015923739) (lf 16644472952) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 1044940128856637490) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 1098971775351734292) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 16644595832) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 1116998268757901376) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 990910671653404760) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 8117369124431514189862) (lf 3473693) (lf 3473693))) (node (node (lf 8486322024707295297670) (lf 9150512881256066826256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628109) (lf 9150566962934502342742) (lf 7315628109) (lf 7315628109)) (node (lf 17248952553) (lf 7748461248061741924360) (lf 17248952553) (lf 17248952553)) (node (lf 3178833) (lf 8560136024794692288562) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3342681) (lf 8560136028093227171896) (lf 548883)) (node (lf 15772016811) (lf 12080873500) (lf 15772016811) (lf 15772016811)) (node (lf 131405532717255) (lf 74773166194696) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867109) (lf 882780301003620360) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 80396297311661228071944203) (lf 10939924496) (lf 891820485607211076) (lf 80396297311661228071944203)) (node (lf 65424767508531) (lf 14362001448) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108004270018969750) (lf 12818677780) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445854496202495295672) (lf 7748515293456293724172) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 131953610063926) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 105015977803836) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 1044938474622779412) (lf 8658034801) (lf 8658034801))) (node (node (lf 120956816408716) (lf 119859854393428) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736550504854511682) (lf 14630469716) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355549880550) (lf 7231754255613330292744) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408175) (lf 8560172046994641551398) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7969903268128231079992) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 9150449837458353291292) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1044940126038065160) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 9003056017858387312648) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 81000833945388945089052676) (lf 918841536836894748) (lf 9002983993249698086980) (lf 81000833945388945089052676)) (node (lf 100617327796375) (lf 819750795330633774) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825607806998102042) (lf 1044926379995160614) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 945832894810177548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237139) (lf 927848738104918074) (lf 1237139) (lf 1237139)) (node (lf 12953559197) (lf 113262180548666) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 1098986074036666436) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 111057922768916) (lf 3227907) (lf 3227907))) (node (node (lf 1237135) (lf 702640709391581200) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 9298086866831360507980) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 972852292208459784) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473723) (lf 1098969576329019430) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3195253) (lf 9003002001051137835064) (lf 1105927)) (node (lf 131954281660560) (lf 8855401011470265925660) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369429) (lf 891789698409218060) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 6567788564747913576460) (lf 16577781943) (lf 16577781943))) (node (node (lf 7526974222789667537028) (lf 105557613084712) (lf 8117513259410799607882) (lf 7526974222789667537028)) (node (lf 106115288719541) (lf 102266661666874) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718605909) (lf 93465736896554) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 972868784883023892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14497022088) (lf 1116998271643877440) (lf 14497022088) (lf 14497022088)) (node (lf 70922862567481) (lf 131954281152576) (lf 70922862567481) (lf 70922862567481)) (node (lf 134155989721284) (lf 111057922941002) (lf 134155989721284) (lf 134155989721284)) (node (lf 3244301) (lf 6789167522324991524902) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241755211) (lf 9150548944137946316878) (lf 6241755211) (lf 6241755211)) (node (lf 16040943823) (lf 6789167505832317108232) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 8560235099588448108586) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 3359103) (lf 909830486070214716) (lf 1122313)) (node (lf 8929061901273753084066) (lf 100061195714600) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 105014769303572) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 7453313345080875483148) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 18143082815497) (lf 107214061338670) (lf 9003056058540317540434) (lf 18143082815497)) (node (lf 103916399648939) (lf 1135020367875637326) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353181) (lf 882810542673657912) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 846777889042399252) (lf 909407) (lf 909407))) (node (node (lf 15944730714125) (lf 112163272949836) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 9298239982621621616704) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1098997069152944216) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 7231952430489609371686) (lf 3473695) (lf 3473695))) (node (node (lf 31338833174537) (lf 8855401004873196158992) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 9298276023513268551766) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 828737105475076104) (lf 7852679219) (lf 7852679219)) (node (lf 3293521) (lf 8560172053591711318066) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 7748515317645549535288) (lf 1204357)) (node (lf 1548459) (lf 100066027552796) (lf 1548459) (lf 1548459)) (node (lf 130855776895118) (lf 860288693024784392) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724936103172250681428) (lf 909801898767892488) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13624254603) (lf 1116982327450206224) (lf 8117477227315245695044) (lf 13624254603)) (node (lf 30239992635415) (lf 16912449576) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248486510676) (lf 860280998456541222) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8255332411) (lf 882782500026875916) (lf 8255332411) (lf 8255332411))) (node (node (lf 945853788618670227) (lf 927848737836482614) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1423205656265465884) (lf 9150503894947532996662) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925349) (lf 909834889686761540) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 945863679390810132) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 138551552344148) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 119861129461846) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 8559919828922833928200) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 8560199068592405823526) (lf 3522863) (lf 3522863)))) (node (node (node (lf 73733) (lf 3309929) (lf 9002920936257845018680) (lf 73733)) (node (lf 16040452263) (lf 117658213859356) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 1098953083654234120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 828739301008375820) (lf 2023543) (lf 2023543))) (node (node (lf 9887797112474236461060) (lf 107212853379100) (lf 1044942872938086468) (lf 9887797112474236461060)) (node (lf 9076653869361651925142) (lf 112161863598126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 860285396771553322) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 9002983962463372509196) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 981891933633462330) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 138550948364346) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 1044943978019749958) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 1044950569250865172) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 98965710503952) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 8043744298613848326220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408012) (lf 1098953083653881864) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3350935) (lf 7231952432688632627242) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 7453367414664683094076) (lf 4765048839)) (node (lf 63225878437907) (lf 95663149137960) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158341) (lf 945832893937762316) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 7748380185467472363532) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154239495) (lf 112161125400616) (lf 8560262138778398425162) (lf 3154239495)) (node (lf 16711622839) (lf 105565196550208) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 860290894866645042) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 1098969576328445972) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107389979) (lf 13825761358) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 7896125303430559924288) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 972892974609006674) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 7748398214159633039398) (lf 3457297) (lf 3457297))) (node (node (lf 56628003266567) (lf 113259361976336) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928551710789) (lf 9298276019115222040654) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 8560054936911655288840) (lf 16040714415) (lf 16040714415)) (node (lf 3260743) (lf 9003001993354556440618) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188972292462395396) (lf 3506559) (lf 8560235109484052758588) (lf 1188972292462395396)) (node (lf 103916265447603) (lf 918836583665713192) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 107764957872148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 8560117989505461846028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956877) (lf 107214867431482) (lf 9003056061838852423768) (lf 9731956877)) (node (lf 138001260109995) (lf 1135026964945403994) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 972882535221231672) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 945857082320945172) (lf 2105583) (lf 2105583))) (node (node (lf 33537319477261) (lf 1080976073842098252) (lf 33537319477261) (lf 33537319477261)) (node (lf 11953868503918561476612) (lf 117661435084876) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044900) (lf 120953527591004) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 8560118003799113007142) (lf 3227941) (lf 3227941))) (node (node (lf 7046897705) (lf 819740897712603164) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 105012756471820) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 7453331357280361742344) (lf 16577896691) (lf 16577896691)) (node (lf 3227987) (lf 9002956961756329164850) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 882806689282687032) (lf 1204359)) (node (lf 1433647) (lf 102265050841116) (lf 1433647) (lf 1433647)) (node (lf 5302231057) (lf 882780300131205128) (lf 5302231057) (lf 5302231057)) (node (lf 139104933028083) (lf 945830695786921992) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 98966986522652) (lf 7969939303522319876164) (lf 13624369291)) (node (lf 93694038668630720082395158) (lf 131948912214056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777879) (lf 882810541465698342) (lf 1777879) (lf 1777879)) (node (lf 16980599019) (lf 7748542315054057996300) (lf 16980599019) (lf 16980599019))) (node (node (lf 1243039678521843730) (lf 981891933365026870) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12685107381) (lf 1135007169977679926) (lf 12685107381) (lf 12685107381)) (node (lf 1925351) (lf 972885284470063172) (lf 1925351) (lf 1925351)) (node (lf 2105593) (lf 107759387836436) (lf 2105593) (lf 2105593))) (node (node (lf 778267) (lf 1135024764781297750) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 131956025983066) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255266859) (lf 765686706262409224) (lf 8255266859) (lf 8255266859)) (node (lf 3359031) (lf 9002956955159259398182) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 945857084065988664) (lf 4630618117)) (node (lf 1581231) (lf 138548935098396) (lf 1581231) (lf 1581231)) (node (lf 133605361377491) (lf 860278797688422412) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 909804095509004300) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758472331) (lf 1116982328255512604) (lf 8560235114981610897478) (lf 13758472331)) (node (lf 35737953558569) (lf 9298086850338686091310) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855771) (lf 882798991828877354) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 1044912086612508684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416376969) (lf 12886237248) (lf 12416376969) (lf 12416376969)) (node (lf 516155) (lf 8043744288718243676218) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1098987168514957382) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 118754504278036) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 79170474672144) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 9298140910026889052236) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 7231871349203642138632) (lf 7584211023) (lf 7584211023)) (node (lf 3506497) (lf 8560118005998136262698) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 8560172059089269456956) (lf 11208302727)) (node (lf 102816619602099) (lf 1474600) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672078421) (lf 990868890211549196) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306077753) (lf 7969759128750899150860) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745239183) (lf 119857706909736) (lf 1098989367538319434) (lf 11745239183)) (node (lf 1116998273120780468) (lf 1474644) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718491165) (lf 909832140035276850) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609204125884) (lf 945849385739436052) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698127515) (lf 14362894422) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151800) (lf 7896134310629814681664) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 115455969452114) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 9002776811174164250662) (lf 3293461) (lf 3293461))) (node (node (lf 819750800901554310) (lf 131951059927056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 1135024762163740756) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194665) (lf 9002812823478508863496) (lf 7584194665) (lf 7584194665)) (node (lf 3195211) (lf 7969822200036403380274) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9731907717) (lf 136350381572163) (lf 9002983988851651575868) (lf 9731907717)) (node (lf 103366442524850) (lf 12885426216) (lf 103366442524850) (lf 103366442524850)) (node (lf 119311441748119) (lf 115455096930324) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 7305757406889440149516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1204243) (lf 113261778591822) (lf 1098999263142969436) (lf 1204243)) (node (lf 9224227824150620029098) (lf 105565330604086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17181671640) (lf 1098979471933562936) (lf 17181671640) (lf 17181671640)) (node (lf 2023663) (lf 101162317971476) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 113262784577614) (lf 51131384569869) (lf 51131384569869)) (node (lf 125907840311429) (lf 138552156323916) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860044840) (lf 1099005865245966440) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162407) (lf 7453331373773036159014) (lf 3162407) (lf 3162407))) (node (node (lf 1400875) (lf 918820090991149084) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 107764958093380) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 846751503984590856) (lf 16577880275) (lf 16577880275)) (node (lf 3359063) (lf 9003056040948131495986) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 7748479288848530505784) (lf 90119)) (node (lf 1342130966160039946) (lf 819754098697355292) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 5302214727) (lf 860264503768612872) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 7969876220142187741192) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 837759150552727568) (lf 1098981670956924988) (lf 5033271307)) (node (lf 1499191) (lf 13690830888) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068102) (lf 127556167467028) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854497302812360888) (lf 9002857861673805905932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570256915) (lf 119859855130714) (lf 5570256915) (lf 5570256915)) (node (lf 35738222026781) (lf 113261912113206) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 972880879981101116) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 945859281344233492) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730843) (lf 1135020368882270286) (lf 121508719730843) (lf 121508719730843)) (node (lf 1026932878448541828) (lf 136353267253326) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621465828) (lf 6124949611188743929864) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260715) (lf 7453367402570055188518) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3195235) (lf 891813888537444408) (lf 1597579)) (node (lf 11142328850567594852366) (lf 105563585773596) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271052682756112) (lf 972852292678778888) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 136905641205941) (lf 990866692060708872) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15944059559941) (lf 864776894858919964) (lf 8117540277710028996676) (lf 15944059559941)) (node (lf 135802102669491) (lf 819754099905314862) (lf 135802102669491) (lf 135802102669491)) (node (lf 104575551798932480008470554) (lf 972882534013272102) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 9002920912068589207564) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 12483584058) (lf 3691175955) (lf 3691175955)) (node (lf 12953559221) (lf 8855301948771138011194) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 1044942872669577284) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 1098987168514752532) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 1117024659922944112) (lf 1269911) (lf 1269911)) (node (lf 58829174317131) (lf 138555109113976) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250155) (lf 891787497707831304) (lf 16846250155) (lf 16846250155)) (node (lf 3277113) (lf 990883184735125542) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 9002983986652628320312) (lf 13221568645)) (node (lf 1974465) (lf 9298086840443081441308) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 882810539720867852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 76973061865484) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246853) (lf 107214597963816) (lf 9003056051943247773766) (lf 10537246853)) (node (lf 11511308769138242404392) (lf 864793395116638266) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1126020317460381850) (lf 1044940128319766570) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139105067245789) (lf 846767993437601812) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14496743560) (lf 105564055699520) (lf 14496743560) (lf 14496743560)) (node (lf 1564855) (lf 12885590080) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 1044946177043005514) (lf 16443580645) (lf 16443580645)) (node (lf 3457291) (lf 1099005860212703252) (lf 3457291) (lf 3457291))) (node (node (lf 160535408869380) (lf 100065222246416) (lf 160535408869380) (lf 160535408869380)) (node (lf 8634058124478159274122) (lf 1117005965339295822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 8560036922513145774088) (lf 16175194343) (lf 16175194343)) (node (lf 3227973) (lf 7969876238833885413418) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 891816087560699964) (lf 13355901063)) (node (lf 102816619585683) (lf 837769590141796392) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 1098983321835044876) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950812216) (lf 6936804511016068513804) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7600842263877932630150) (lf 11678277678) (lf 990907373990936658) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 16912908412) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 105015306715186) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 945853783786012692) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 16912769148) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 1135012667535818816) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1044953867785855064) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 801732000385220646) (lf 3490077) (lf 3490077))) (node (node (lf 3825541159) (lf 963849490866536464) (lf 3825541159) (lf 3825541159)) (node (lf 6241755149) (lf 9298140915524447191126) (lf 6241755149) (lf 6241755149)) (node (lf 140753663541480) (lf 7969822176946659196936) (lf 140753663541480) (lf 140753663541480)) (node (lf 3211601) (lf 9002857882564526833714) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 9518817189505810874372) (lf 3359067) (lf 846777892263657528) (lf 9518817189505810874372)) (node (lf 12550758539) (lf 98966516170780) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 860278797419986952) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 9002893888271801679880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722763) (lf 918841536031588368) (lf 9002902928456405270596) (lf 9597722763)) (node (lf 31339772698647) (lf 14630469672) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 7248535572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 7969876222341210996748) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 864791194952532022) (lf 12013756563) (lf 12013756563)) (node (lf 1423172670715281436) (lf 136351656640566) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942147) (lf 1098983325056270396) (lf 942147) (lf 942147)) (node (lf 8658034753) (lf 103361341259796) (lf 8658034753) (lf 8658034753))) (node (node (lf 120958896808090) (lf 131954482479188) (lf 120958896808090) (lf 120958896808090)) (node (lf 12027664488512300269574) (lf 16107044948) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136355549880548) (lf 7453115184498247565320) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440943) (lf 882796793678037030) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3178857) (lf 8117477220718175928376) (lf 1089541)) (node (lf 11745452175) (lf 112160655638556) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 1044909887320743944) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 1098953083654602760) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9887797105876965343236) (lf 927831143905607708) (lf 8560280149878373056580) (lf 9887797105876965343236)) (node (lf 135801968418983) (lf 102266258800686) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 105014501408806) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 9002956940865608237068) (lf 2072701) (lf 2072701))) (node (node (lf 1237127) (lf 102265520816186) (lf 1237127) (lf 1237127)) (node (lf 12685058205) (lf 117660227125306) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 1098986069003329604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 1098989367538040852) (lf 3252619) (lf 3252619))) (node (node (lf 1564823) (lf 85771570872336) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 963882476215369804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630630988) (lf 990866690986377224) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506491) (lf 8560090984400371990570) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 1044936275868319800) (lf 2617319431)) (node (lf 1466419) (lf 9298239962830412316700) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 909832137485139980) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 6789149493632830849036) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973579) (lf 1335336) (lf 8560235117180634153034) (lf 1140973579)) (node (lf 12416639157) (lf 1135009372759359546) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294557) (lf 1098983323848310826) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719037) (lf 990883183660941332) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 136352327729216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 1098989372571549770) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 6936741474914936373286) (lf 3260685) (lf 3260685))) (node (node (lf 56628003282983) (lf 7527136352371890192400) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315497035) (lf 9298122896727891165262) (lf 7315497035) (lf 7315497035)) (node (lf 16040943791) (lf 6936741458422261956616) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 945849387484594218) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 9002920938456868274236) (lf 9740061023700435124228)) (node (lf 8929043885775664726162) (lf 1135007169977434152) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 105015306240020) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 7748461250260765179916) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140957193) (lf 1080971124630487086) (lf 1098993765584830546) (lf 1140957193)) (node (lf 103916399648923) (lf 117659824472148) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135028616763637916) (lf 882806688410271800) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 115457138689183988937637950) (lf 882806686598234132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025429) (lf 963882483530252364) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728707) (lf 9298276011418640646208) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1098997064119607384) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 7305739406784581795878) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999399) (lf 9150548910053085855760) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 9150666044325327929434) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896947) (lf 9002839845076273135624) (lf 7986896947) (lf 7986896947)) (node (lf 3342673) (lf 9002893911361545863218) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 7969876246530466807864) (lf 1335429)) (node (lf 1400973) (lf 819740899725983772) (lf 1400973) (lf 1400973)) (node (lf 130855776862350) (lf 860290892048072712) (lf 130855776862350) (lf 130855776862350)) (node (lf 13724918087124272316500) (lf 9002920909869565952008) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476787339) (lf 89620666974236) (lf 8560199085085080240196) (lf 11476787339)) (node (lf 65424633258023) (lf 1117004865827602472) (lf 65424633258023) (lf 65424633258023)) (node (lf 189121973370964) (lf 860285396503117862) (lf 189121973370964) (lf 189121973370964)) (node (lf 8255266875) (lf 9002893890470824935436) (lf 8255266875) (lf 8255266875))) (node (node (lf 46731190509587) (lf 107214598209590) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115557187765) (lf 7896134305132256542774) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990885) (lf 909834883244310596) (lf 1990885) (lf 1990885)) (node (lf 2105597) (lf 972885277557686292) (lf 2105597) (lf 2105597))) (node (node (lf 778273) (lf 981902379597906006) (lf 778273) (lf 778273)) (node (lf 127007486173319) (lf 131955757547606) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 630578721870413832) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 909818391442309158) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 7969939296925250109496) (lf 4630585349)) (node (lf 96218744414351) (lf 119857237147676) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 1098983321566609416) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 846753699786293260) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321394720907) (lf 963877533110681628) (lf 9003056050843736145988) (lf 86321394720907)) (node (lf 9076653869361651826838) (lf 11677630510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 860288695306485802) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558077) (lf 8560280119092047478796) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429642899) (lf 1116994973108994106) (lf 14429642899) (lf 14429642899)) (node (lf 9298023808194401697948) (lf 918836584202731578) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7047258181) (lf 1044943972181205062) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 1098993765584617492) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 864770297587630096) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 8855401037858544992332) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788191944845590604) (lf 6272640657369000624136) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3375425) (lf 7453313361573549899818) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79187223900077411688054791) (lf 3424633) (lf 7748515319844572790844) (lf 79187223900077411688054791)) (node (lf 1378133375436873746) (lf 100067638165544) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 46734814781461) (lf 972882532268441612) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393785) (lf 7969741114352389636108) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5301985295) (lf 10939433000) (lf 972888577434910794) (lf 5301985295)) (node (lf 12953526453) (lf 1135012671294242880) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556749) (lf 882810542271004722) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606975676) (lf 828755793682972692) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361555) (lf 13826023502) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 8855355995265201438784) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 1044950575089516626) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 8117333095634495160358) (lf 3490065) (lf 3490065))) (node (node (lf 10847144912193109426215) (lf 9664364560) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 42336231399437) (lf 981902372551442516) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 9002776794681489833992) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293511) (lf 1044928579286925354) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972292932182022) (lf 3539327) (lf 9002956967253887303740) (lf 1188972292932182022)) (node (lf 134702591025331) (lf 102260219002920) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215052822) (lf 107758515421204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283577) (lf 828739304498331660) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956873) (lf 105565197197376) (lf 1098997064119713880) (lf 9731956873)) (node (lf 138001260109979) (lf 102266795671606) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248788697) (lf 1044940129259290680) (lf 17248788697) (lf 17248788697)) (node (lf 2105535) (lf 972878680487821332) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 1135019267223158860) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 119860458373196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108807751488355205487820840) (lf 1098999263142862940) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 828753598149492774) (lf 3260709) (lf 3260709))) (node (node (lf 7046766601) (lf 837755296490520604) (lf 7046766601) (lf 7046766601)) (node (lf 121509793849485) (lf 12818571284) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846332147) (lf 7748479262460251439112) (lf 16846332147) (lf 16846332147)) (node (lf 3277139) (lf 9002983983354093436978) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 9002893914660080746552) (lf 1335431)) (node (lf 25841409253391) (lf 837755298235498524) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948817) (lf 891817738707189768) (lf 7583948817) (lf 7583948817)) (node (lf 136905641320629) (lf 9002956938666584981512) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624500363) (lf 819744752848519196) (lf 8117513256112264724548) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 136347495596072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885015) (lf 882796792805621798) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 7969903243938975268876) (lf 16980599003) (lf 16980599003))) (node (node (lf 1243039678052057092) (lf 1080963977066709046) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 103916399665309) (lf 8043744286519220420662) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990887) (lf 972885278027612228) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 1098986069003108372) (lf 17249018049) (lf 17249018049))) (node (node (lf 188431) (lf 1080983770423492698) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 136354072559706) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 801715503818244104) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 8560262118987189125158) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3260781) (lf 9002956965054864048184) (lf 172037)) (node (lf 1433745) (lf 7896125283639350624284) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113218) (lf 860280996711710732) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 945832893064839180) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720901) (lf 1134996726765027356) (lf 945864780647383110) (lf 86321394720901)) (node (lf 66524816023607) (lf 837769598329110582) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126020867820241098) (lf 909832139498405930) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68726792364093) (lf 9003056020057410568204) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14563860617) (lf 13087801408) (lf 14563860617) (lf 14563860617)) (node (lf 516151) (lf 9298239979323086733370) (lf 516151) (lf 516151)) (node (lf 893029) (lf 945866978798223434) (lf 893029) (lf 893029)) (node (lf 3211529) (lf 1098997064119549972) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 1080943082922639376) (lf 1466531) (lf 1466531)) (node (lf 8634058124478226456770) (lf 9150666036628746534988) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584210991) (lf 7453232278088559411208) (lf 7584210991) (lf 7584210991)) (node (lf 3522881) (lf 828755797172748330) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 882808888305942588) (lf 13355786375)) (node (lf 100617462112403) (lf 112162266251304) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076821) (lf 1044940126306500620) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528305946681) (lf 8560054939110678544396) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892722831) (lf 131952334995496) (lf 8560262143176444936274) (lf 13892722831)) (node (lf 1531963) (lf 14362771542) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043788) (lf 945860937054306354) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1056891) (lf 990885382684229652) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 14631329882) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 9150512907644345892928) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 1098993765584617535) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 6789203551122010554406) (lf 3326229) (lf 3326229))) (node (node (lf 1035927981531652258) (lf 136349106503696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241755205) (lf 1117024657037197396) (lf 6241755205) (lf 6241755205)) (node (lf 8657969261) (lf 6936804508817045258248) (lf 8657969261) (lf 8657969261)) (node (lf 3244363) (lf 8560118010396182773810) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79174032212100) (lf 734172510832263184) (lf 8560280145480326545468) (lf 79174032212100)) (node (lf 1098981675520925874) (lf 918839882200645672) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804250415303) (lf 118760074313748) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185305) (lf 7748479264659274694668) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1543675923) (lf 12080930900) (lf 1099005860212736104) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 7527136373262611120182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2097372) (lf 882810542942093372) (lf 2097372) (lf 2097372)) (node (lf 2023615) (lf 1098979471933243412) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 963883583041880142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125358017388738) (lf 13825114190) (lf 125358017388738) (lf 125358017388738)) (node (lf 13282196226605860028456) (lf 1099005860212703327) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326247) (lf 8117414160427787976742) (lf 3326247) (lf 3326247))) (node (node (lf 32438747488267) (lf 85767544438812) (lf 32438747488267) (lf 32438747488267)) (node (lf 112713499443340) (lf 115461539487826) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880243) (lf 9002857859474782650376) (lf 16577880243) (lf 16577880243)) (node (lf 3408215) (lf 1098976173398786098) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p30348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81c8948770a32f45ec3898702a32b1c9428051938cea1a0438151918116081a3cbc85d0f2d463e06f80faa31b07cc0f48f6ca317150c29f90b8888f044c22342a1867e0a828c4c72b0f89461e01b837683c306ec034823503c146161529110a30702541e0518182ba05641e0517f8f6e1e2e437878aa2fb06c407d476390ca1d8a0a5c1330295446631d9118a2f71a7434d852ea2f306ec0f05175812a0f0a888c1bb222145c62d283c3077e0094351852ea2cb054c25551518b7e0734114513781ca44da8a2c0950789446619f81cd0b7e08a40cf82a2a0471a640aa82e899eb0d1435485c50e0525e6302811304dd25ce28891510b6d20f629c81c69063156c02a83928efb026c29185210a3a084c0af802c8e7f07a439ac1c500e61cbe3b9872b90be1cfa1c0c5310702410c2a49017008607241c090430a921cd480b43b9879e16da1c0c3811bce00d4395902d208a14c40fb81c50eea1cbc41e859507721df23fbc05100e90ee61c08de703ee00d42989045038a1dd4397874d0e5640b48a290470d7a40241dc82191ce10ee604383dd07711df62ee85b08e6f1dc40e3468d8d421c0a345c68d0de61a2a395c77d0702379c8a290470a62146428a872b06c20d9c80b9037208a07dc88c83c5095e12e482086bb07ca17744bc89730e2a1b52395c77d0702379c8a290470a62146428a87f7202e41140fb9119078633d47388049038a1dec39b87fb0bba146428a877d078a128c8a290470a62146c3b987750e561cbc418883d0af215fc284850b0aaa155c8118f7300d200b407e85b307ca410425790370872183c2d84cf5880a07dc0e287730e561f9c1f48cf4a2330f241f990410d7617740e285051fbb459c3ba4cf581de1774213478383ee07123bec3811bce02547388031010214c4822873183ee07143ba872f0e9a1212394c6bb07e216da242c03107d20ee607780ae87034514823851b0a32145c2898cf50e62006c01180810702142c28685eb0bda40dc7ee9045223240b404f80951f7639c401d91490ee21ca43be878304120ee416f8f7304e607ac14381db00aa408c1cf848509060ada88cc731208a451482383810bd640dc287850d0102008c29885190a2e111425183cf0bba0ecc88c85b28fef0dc43fb51618f8e1774397883d0b65456e3e787c28fef45142b7854c8703411439891450ade15343fb8380a2a714448a8c83910ba20923fbc595079e45421c0d1450e62411c81680951ce200ec1c08f7307721e0c394877122910ee6398902d013e3eec2cb80810036146c2898207043a07821c0c731012a39c401d809f1f76165c2b791450a9a006c00985310a32144c2ab81eb038a1dc439488250a220d8c811839d07720e02398d145208e14c428d85190a2a45848ad9017008e41140168ef7007e45d48a98f730aae45943b887770e521cc4412884f22ee41043fb83650b2a14428a9d145208e458428d851922b6405c023802d22ea3bdc01f90450a621454289917122a607847dd821d0b2e07243b887770e521cc43c1884f040e45dc04590410fef40b41f987f6a2eb17ac2f6903702263f728b8cef7007e45148238531038e1ddc398884f0eea1cbc41e915b202e41148ba83c922ee45c482051778d7611ac30c51758a32456c80b804707011fde3fb83c4a2e700ec0e4517187e640b42ee916f8b2a16ca8add15b0e6b1de439a87cb00860d848a290470a623bdc2368378a2db165c2d9516180ba3dcc29881eb208a45840e1516b86ee16dc8b4c7c722cf214c41e51658a6207ac0e2516180ba3dcc0f5853122c1458e35e8618a2c31dcc395883100be408c8afc55522bb17742bc5145a08a45142a5901722b7010c29881c8a2ab45543c151538a36144c0f59152a28b1de439a87cb0a96405c02183610a620f841bb47f78fee11ac22c9041095e40da3fbc7f7109e451430c86bb20814566398884f0c31455e327813b0569455642e87c2a2a73dcc11681e0a2a341142a490430a62144c04083650bba45442d9911907614546013801b080a101c1ce9022a29f006c009807ea29b1504020846d06f50e1e1fc8386a29711640818120a293150c0e451478c9e04ec2455145894612bc81b83670bd6040c21c5143824245063bb875b908a1d6a3edc7db10ba1d221c1c049070544f60bc83f101691e76335867f8f3a21bc42a45b98ce619fc38145b586da44f2282c5b90a0a16d289fc59507b216da89ec5a9013e0f0a89dc52f0bae17dc38151398a1215e289bc5d5082944d62ea84188dbb0da41c046db8db61bc436e513382620b3c0a2477f8e6e1dfa3ebc8210fad44c62d9912f8bb21622896c85d0fb544ae1b483868f9f1ca43e7511786d2445a894c85d0f05449e3e887dca24b165c1035123826606ca7e2c5970b2a3f12890c7310fed447e2aa8390a23b1cac418479b8e621e6a3e8c72b0fa1446e1b483848f131f843c451198fb6217441c51178a960e1a3f0c7350fc11e6642e877c8f0b1e6442987848eab211c3aa4139827204d40165115825e04b4016511382ba130a888c06903c50d5619d83548c67025c11782128c5b18cc28b862ca21f05640ae83c4a21b443481983ef202544361ee83d72039442e4b8842f12dd442637b86f102b60bfa883c06100ca06ca880c049220144161b0846306e9440e01a803f00763612880c3f5070d) (ReplayFast.packedGroup 6 0x1a44254405b80b2016c0d9516b834a209a8b2c5c90bcd211e3488846a27b044c3028270a23f14cc8d14239869208e288cc36122d5200e0dd8802a20b0d1c8ec4877837647aa43ac2c122311cfe01a873e90e73cc48fe4871807244f2437c53b22ed21b62a191628e5314ec394486589e2482a1edc3dd07b5218e1f791c48eff0d043bf485f8692479242ec33b234921661b091be90a70d848c3484f8b3e4642423c4f122c9208e1b1911e904300fc8a4481586da45c21abc33b06ad089e1a08226876b0d941da438d86c60e321c9c36307250a8e19f82a284530d0411442238682088a1d8c36507610a7e19f829e853b0cfc14e422b868208aa112c34104490d4e19d835286a30cec1a8434f86760d3a1bbc36106ed1f06020910486e70d841b9437b86c20dea21bc367086d0e3e1b1838e87230d8c1c8443386ce10ca21dc367087510d61b38434894f13c425344ab89e212aa3dfc7c10f7d1ec63e087b08f4b1f043d247958f821e520d2c82303491d9e41187668f6b208c40a475790461d5a3bdc7b50ef51d4e3da87528e8b1ed43a2400f9042003a3f6c8210fd91d4641087508ff320843fc408d908e0232399c8470e651e46423879090032164400484590ca218a408c86510211eae43287aa904b21bc412473990de1ce2407c86f101d1ff643787fc8f5321bc3d4482d908a213a40ec8451039202e422880a8f6721143d947a7908a1e9a40dc85310351fa642987e88fbf214c3ef474d90a61d32403c85f100d1f9e42f87e68edb21743b6472790ba1c9a3f8c85d0fe11bbe43986ee905721dc377482990e21bba413c8750ddd209643686ee8a2320a4288476f904e14423b6c8250a211dae41685108e8f20ac28841a58ede069239dc76d03491ce63b581a4811b1d1c04640578e72015a399c73b00ad003e399800e8e5b1cb400747278e4e003a914c53b03910ba619e82e885d70cf417544ad89e212b2254c4f1095111ce279847288eb13cc23a447789e611da1d7c365075d0ece1b283b2875b0d941d6443986ce10e2904c34524110e161b48384a3c30d0c8f051e9837647a21c3c369070d47be0de91eea3c70d148f151d585ae47528c2c56d230947062cf91c0a3030db48c0518386da460a223c605088d45161b69144a29b0d848a652278a7e45ca811c33d204545d61b6917490630d8c418438386d20e0a912c549223508ee1a4823aa2030db4880437f86d20dfa1e3c36d078d0f061b683c0877f0db41df42b3868e0aca15bc347056d0ae61a382b8887f0dbc21f4303868a0c0a17ec34505f90bee1a282fa83c706ec0f141df8376077a0f2c1bb03c918ce0de863284d706fc135426f837e09ba220c36f088107760dd81dc873f0dac1cf42b1868e0ac215ac347056909ce0df827284db06fc1364271837e09c2109c1bd04250e861b583a0873b0dac1ce439986d60e621cdc36b07350f0e1b683c2878b0db41e2444586de11121aec34306b9443e1b6910ea4330b5490c4979837e25e28abc34722ad07862b681e0a447485c76a92219f46118c7c851f380820de23c0c8590f01200e09991f3028d1e8e3d1882310051e7e42c879ea3f3056c0c548518c2e0de43e588509f3b04048fc4f899f123e723aec8210eba048a90fd1b910a108e63818239036548760df86a10d3609ca1bcc36106f1486e290802122f148661a3864502620ad2798cf31089611942308f149e633cc422c84551e2d3cc6798846d2139110e1b78442a42f485c7c5846d1d99485e23284611d913e2690b8ecb08da3e2290bc45908aa3b2290ac1b7060e05440bf521388b2427a908c46d08b24282907c165241b03640d947698f821da2905c1550d3210bc25452098d420bf21c2c0470709481e2b1858aa40b171c2e2852ea4070d1c09882b090af216442b51ffa3fe480c0bd817d1b09480e6d781771b2548062b18586a3ff368c6c581791bf147f678f90ad089a42928fdcf432166115c87451f986c2010408f91b306f1110e3028442a3ef056405d818aa3eb1c5436b51f3a22247a4325c64b09193e7676a8f9d08ae3e428f8cf1120ee115c83044438226110a8f7c36d0b5214ba1c3c049070d0bfe1a282fea3db069c0a251eba3ce47a602e81e2a3cf15ac2b38702a3cb082c17e51e38d420bfa8f0c71906b9477e1b78442a3bb1554028857b00ea476e41a874390421d0a8ecc131056d423e84784072135475e0dd856303bd47561a1832b06b91dfe06882288ab315642f782970a22076c3bf882c86030d1418051d3868a1a84180419182b606428e8c5370af5473e2cb859f213147362e985cf0a5d0dd61b083749d43021410443d98e4214021e9cea107a63a441ea8eb887a73a841ec83d31d290f661ec8ea19d4a3a841f58e8aa12b0f8c1e89094a39744a43a451c98e121b0a8e3c13309150f6e1ed83d72161471601e91bea387069c0a351c1811608228dfc53d06f51f2e41087caa37b040c01f8459229246ee8a0811ea37320843ae51b78bca178c38151b58da618b28d9c7cd0ebf1ed43af51b187d60fb46cb51afa35e11ac2298e1ea35f386422c8e28a35b147428f86aca22315b488851ab81be10528d4c3430e4a0d728d3c72509fd46963858352a3470ddc2d68578a3430d841f0853d06ed467e29d8035039146760428484a33714ec35e85b6a33314fc2cb808522e6)) (q (ReplayFast.packedGroup 6 0x1db42a8855304494c5664a9315192d32569908ca526460b2c6558c95196211dc13b8c9903ea0c1463581ab068630f40c5817713f14c8e64a8cb1059632ac29c8c6b007e07243bc91b926564c8c090845708a6327498b8ca8a647325465882cb195614e4635803f03921de40bd8ca9265a115c64e93178a960e1a64ac305059632ac29c847718d600fc0e48777105a181c98b82832642329422c886d195d0b2e5318c6b007e11dc0e487790eee1ecc9918cb10a8e325499682cb26620c541988c9aa66300fc0e4877522ce4cc464d817702f630f46548387195e3274985933987c216da998c6d3195e32a498584d90b6d4cb68dc932c992b1abc99882cba64632c42a38c6b007e07243bb87a70ef246e49959337193a3254653845f195204641c382ca992b31ac9918cb1266e32742a3803f03921ddc3d387790ea20d141a486790c560dfc88d85250792004c0248213187a0b2c9868c94a66f151c2318457194e329433c93358bf218aa165cc3d0a8e31ac23b8177193609ec64c9335194e11342318ca5193a17e43158653059607cc97c8c0ea66b151c33c862b2667147c2c5533198d600fc0e4877923724cac08f532f8432326a991cc6b007e07243bb882d262e4c8c654886f195d4c8e635803f03921de43e5875123724c8c8a68c9d26524cba98bc5ed262e325a994c54926520e1c1f98c3d195e328c97c8087090a303a997cc6b265b4c94995c103020232949908c96a64731ac01f81c90ef246e41e49323192e0404992932988da3274993c54906fd4c9601f811ea64731ac99091bd19494c861a28347263f044c3028272a63b011c895531b84320a1298cc54907054c5e1a283470bd217ac139811319494c2e2cb930b19294c561a28343042e32541708b22a627459c2d8531183821e5698280ae8f0b000c00282090f0a096a112c2250f2a20aa987c5fb04d92b3e1838acea61b0214059530b868a0d242c885950426027c65153098d5e18c2983c5971d414c163a68774941703bc03c4a09941628241848a10a607047c8a0883ca60315540288392a5ef00fc97ac11f2282071a8e8c55523a14bce23c8aa78ac20e7a23bc345068e11dc64b826d12f217ec6528c6b237a32c2503c82d0eed11de1a3847706922a9c1a28abf14c6281c64d8219042a30f46578c950076489c10081ff0ef21dd43a8916707d20d141a185b701661abc0b58336940f0d1c1a18ac1068a2afc0d5830505c20c1c64a8a07042e062a8eed1b9023d298e29f8cae88ef4bd497b8477194e298c635930123ba14e42a192f2a603118c2328c9d19624bfe2a58384a3bb31ac8ee92fd807e4bee08f875b0eee07228eec345068e03f4080826b192d298e23b81af028d1e8e3bd81c888ef4bdc15d92f50ca612443418143093e31ac6558c0f007e14e40fb91dd14c618f409592cd0f4611da97cc54907094bde64c834314ba0af456852f5868e0d0c57282dd19320afc1608a5aa5e732ac33d8cb0a5e30d1c1a492ef80ba0772976c33d0d262092975cad106122b22928d251038949ae301926a8d8b1a4c36252e9807e0702973c0a9036a0602972c13309fa1bcc24652e38e4e1d6408f52e1a5720f1a96fc1a7098d4b760998146a5b701d439781c6a5b3059c35584c2a5af036406d802ca5ab05640ab92d380fa01ec01652d182a21a4c17451d3864a474a967c64d05714b3631e812b05454b2e2a28378a5934b24827865f21fd4b2632d866120a54b1e09d848ea58b18e43335095a12a0f4a086c111021a06ca961d0d71d660f5c85552c18e161a442689256a57f0d140ad81b2a57b056c18052bb93be2e8c20f8b86a57317540728416a54b04ac95252b785d6163e3d587b88b1b1634289858ea56b013c0ed52b38d221b1294cd29902fd4ac609a82b08323032c1918190a55f0ac43248270a55b04ec24652ab82661232954c2a10f4b1e9441552a786de0db426052a58c7a0a82951c3b725394a86095863d22d54a7e0b081b2a53b1bc437a84c50352105294dd24303014a663b387aea52f054c25452958ea61f32949d11d0f89416683e8f0908da4162948c0470db94a3e0f48f82a51b04c40a4528b8a2a14943175275841e49d2944c5470c5d4a1e3da84aaa50b13ac92e528385a646a2940c35524ff060493ec7670f7949ee9288378a38b1c5c8e2527980fa00b40ab818aa4ef04cc247527584ce00b292fc15124bd49ce0ab81590059497e185925ea4e3152c317526f8de61be436c526d8ea6210a935c5ff0e0549a62bd9267a23a1dca3f0c7e10e8d499634f84e50db1498e3b881c8a4c305441838180a46b0c3491a525f8d260baa92ec72109fd496e2a5911aa4b31c2c92bc3550d8a495642287b8829712740a5525380921b72905c717241549463bd87cca49f06b40a2524d8d320e94255524b8d56131a924c0c1017200b2923c131056949162d6870909ba054c34883a50d8a48ac25552438ed221aa920c155095548fe0d68146a47b158c91dc05d22f148e62e585e6a46f158c8bc52358e160d52919c56d073d48c60d480faa45f054c26a922d8d2212aa915c7b510d1482e27484fea3fb14fc9138fdd0b6d47ae0db91e58e220d528ecc4e709fd471627684fea37f086420151a58a8e162a424c7bf1091468e02d807ea323054c3489187885e12a28bbc5c304511f2689087c8a2e3) (ReplayFast.packedGroup 6 0x319c9aed35f10414d5e1a2834726b930b611281e926ae03e4616535d8bf609dc1364c2d868e0d0c60a8c37185a19ec13b82dca6af08940f480432642072407c935f1849306e9908225188e346463a803f26ae4d749af81c703d2306a9afc459020646ea9aec0e9049e00fc11283151a5a09dc67681e7038e1de43a19359183703e460d5359809e01ba9abcd2926ae086467f5357807e4c8468c8345068e07243b887790eee1dd489491b9105a459c9aa8d2d0bf609cc00a802326ae05ac0bd80cd1a420f241fb8d1526b24d6e10b8cbaa6b3165c2db830b23814d5e0818118a6ab11648b1c5eb22c53f16329858a81270d141a48092983f3f14021822503d64c8441e87790f960ddc1f08c1ea6470f846ad4fc5a64234641b382250aae07ac1a2834706923f14135826d004631d42f48525007e084c41e8cbb0ee21db42cb8d289f8b08940f581c3188e0d241a187790eee1dd43b991b9105a459c88e932318363f142ec80f904993f1669493211a3208942ab81eb068a0d1c2bb93551a5a17ec63a8273007e008c081804501f2047c08c845302d6348406683f70792085c7e285b2a64708940f5804f006a4c8a9aad3211a3219742f58ced04ea33fc63a845910d94d4e2cb8728a65b1554028932ca4d3070c688cfdd0b65094e0288d10844b094c11287010dee49a42f3834906864d2a9a8c07323b615e29a7c7cf07214d36045859f080e0ec29a5c0c504994d263a884848f0b0b843c25347987e4c5462753458aaa15e2420c8410ea22be2893d12707610896112926925e21c0437b8349068645f49a1c5e704994d06008911aa67f0d241a1917d04994cf62fc91dea677040c08f4c9d8d7e327299bc2e11975094e1128ca104a54cbe2928212a61f040c1a28347264209cc2fd8d609af302140438cbb262a34526a3c03706f246240394ca7806e0ddc3e6874500e9094e65382531a7314e42a28d2484a7329c12982249a6b44742bb4d11880e0e4258dc2bd1635336e257843e998f11b47ce4ca3868e0d0c16e4c5f8cba2b9261ec03f03e64b6a614c34505c22b22609d27b038d09561a28347069230f40ee4253868a0d1c1a4825304aa304c6148c3d803a09cc28f81de98530d1c1a481dc983f356c6468043107a115c93d4c1399460d1c1a48cd719b60774021805d182607dc99781c4862b0d141a38d2d261e335a12acd2519ca010c9908d57190e115c18a425384aa34946bc92f1185a094c62f83ef10a61f34608c77b244d094e6518d3500a2010c1a383491822351c0ef8345069214742a78253198e024e04982129823328c38081b1068e0d240ef851d082e45d257cc085015d095612a8af925e2306a57ccaf925e230c257ccc1118524c5460f859715f1307e6088c29187a17cc60f4c29a5e2308260fc043068e0d240ee81df25e2307c00d851d184a1f3c1e287c3095e0ddc1f58c28987b30441b08c3d0ede1f4460fcca3068e0d240ee81df25e2013400d851d183e30841e18405104530f665183470692153c2aa81e500ba307a608c3d518792be69788c1084ab07dc68842538b2e0d841a2834707aa022c1bb87c30eda1c9c12a825315f13446651932b1a224cdc69c5251a4a20dda99bc043038a4cc63bc87cb23414cbe01b9328a65b208c039841f0af14cae01a81c526530144991c7790e8601d298ac34506924c2e2d4809f0425329e11283470692329c28981dea6070f3c2d9527da4ce15e2934cca104494746008912a9963167c1d84caf8e4e1cda653cca70449154629a8550995714e4934883c9953040498145518bda15423fcc7f90ef1329e1a38349225600440ee4ca5801e1de2651c347069215b403481e499430d1c1a491d6993b14fc0e48fdd227d326e00d80cc99330dec635c7a30f9908961128c6a992f1dc43bc8775225a1d448b383b1015e107c2d94c958a8a30f60218c0f8392298e3bc87cb06ed11de93e817e862b49ec0e442cb8aaa0e32112c315044a32c42368c9d08ee32bc985851508d632a416587790ea24ca4655877522ce116465285430bba16cc1e483e9079e30f46518a1b895e451223bc315044a32c42368c9d08ee0dfa502c0ef00e511de18a8225196211b464e8385181e11ac6548387187a0b2c3bc87511409089618a932b007e11dc0d78225195211a464e854b070a0b2c3bc91b9023205ec64d827b0289089618a932b007e089423b82cb0ee21de43cb91b90232298c64a8a1b04f609dc33e8c9b192e0c1c186825b0a0e17a4998862a992b152c64e8caf05961de43e5803f23412fe623c8b5780be0e7a50dcc9914c60b2c3b9911d062a11dc50d8c9d0a8a115c65285f9264209f436993370c5632ac32981f523a2328423c91df003a0e7c2a7857a9677022c2cf83b294370b2c3bc8751262e286a531c2cb0ef21d4418a8ca708c6327498b854b143730f41c28c0f06fe28161f98ca3195e229e04384848d73021c0594553860e0c3459d4315a65600fc8dd82cb807e298c0e442258596089499742cb995e30f41658cab0e021bdc1a183150bce17741f48b568aa3196c2328616862b4c2c1658cab0a7231ac01f81c90eea459c1e482e38bba16ca112cc95192e0d0c63581ab060a4c540c58345187a05dc50d82e105c60d1c5098251059632ac29c803f03921ddc3d98315114e0d24502877117f20ce4657930b0d72))) (q (q (ReplayFast.packedGroup 6 0x89417085970112095c10281cd15510226080822506720b842cb82050412096c188831304ae16c4110821f011217bc2f8871102e60a548b5408d808615143ae827d050607243bc87750f96459c0468c6f01a605bc22b846908c6337c6718ce10bf219f41d58cf10c550eae28a8a1b19ce024c66e416f86f60f8467340d3808615140e487790f9632d4069931506f633741ea8ce6811b010c2a281c90eea459c3bb87b30ee21e5c894877b011a05bc1d5821718d90eae17083ab040a080c286800b04b50eae1708361191a165c1d582090016095a1d5c22503a60a5c14a821f04420b845fb83390b2e08243b580890be20eac2d8831106261c440db916a875708940e682e107560c3c385822503a60a5c14a821f04420b848e08c7917ee0d1419c85970d7e1acc104876b1906209c04485f30f6a069463d84ad037212bc51080c313950eae1a28343181505be021854503921dd48b387770f661de48dc87710f2e44a411283450202115c234846301a60b8412b91c104b614342f482050412073410f808902de0eac53d8aa9868a0d0c605811887571abc99c416f875605bc33e8d6882df05bc31543ab8a2a35cc6a58a1b1ab505be15d86af062605cc6018c2c81a7010c2a281c90eea459c3bc87cb042e118c23484570a8a33046628cc30bf219f4069862b0d5e332c99c85910b2a286c65f40d38a8a010c28a8a1b199632fc049c3d506ed02362a2804315522afc0e4810106c2089419c834706920d0c3b8877923721f2c090837b02e605bc558830716022acc14a825103a607443b687270b220eac0698093011a2fec39d4ab1844a0d141a3834915612afe1128345068e0d2455f4aa9844a0d141a38349155231b455fc2e115632bec55881cd14ed2aa62a28043262a31e464681c907aa1de43e5837a8ebb0d1455f875d18de2b341708aa88ebb1514021834506862b3456a830703921d743bc4abf868e0d0c55f8c6f08da118c6748ce11852334c33e82dc985331bc2368ce908ae118c6708545008608940f381c70eea1dcc8b3911d18523394678c6af19ce165c99c4ce5844a18b4329867919ca339c667c557190f17742bb4c2999d2337c2fc8cb5262a024c6738cdd0b2214541ea86310d5e16da55fc545008608941a28347068630a4554810108ae11b42348463190e0a240f38abf1582071c1838cb78ef246e408c4c878a8a010c65b8ccf03921dd48b38c86999f360467c8d5b1ad2332c2fc867d1a8e024a643c59507aa321a65bccb7262a024c6a78d4119e21454292867d0c5d32de6678cc1196e33146618cbf0bf2286c33e8d478a2a18ba643c5b70d5e085c6678cb7198619f43164aa98a8a010c6369315012631e464685910a2a14941ea81c90eea459c8cd85b72612324242dc7bf10b529665548abf039a296250dc3f7143530b61128339052a07340d287bd068a0d0c5388a79184b1c3c1ab4c1f87c2216260dc5150a4a18aa592c30b164921464288545140f14fc6944851a642089460f8c1b008630b44288c531876040c22b8a0718ce4d5c9878c42940f306c60f8c2d10a230ec021932126ba314a428c043264221445038d5726ba4c846ab84570206010c1128d7d26ae4c3c67b4a0780864c845038653184a351c6b68c8725f5351e990846d10421ddc41686170bd64c8a612cc2519e745343e6877b10413096021932106920d0c643837b0f9a1f1c3bd9167184a4d5c12682171b0217648b68cce984b010c61281c6990f118c22b8d530cf23582503c04326420894503845708da35842a385fb26ae18ac67986af03ce071c6ad877522ce4c8c2db85910b2e024c6604a078086281c6128c87038e1de48dc87cb229a351c0b581229a8f0f243038345068e30dc98d826a990f30940218345068e35b40e3877923721f2c090837b02d60f2461b8c7f04e530de00a802301993096021822506920d0c0f3824d19f2085c2ec8cb707c2165c1bd91690b65281e0218a071ada4bea503d321068a0d1c50385e90bd609cc00a80fd003a010c112811f0eb601fc3bb8c2503d2071a503c04326420d1c1a182dd04ea46f46818d5b10da281c9144c0b861a29c2428c345068e321c61b8c7110a209cc00a801d008608946a381431816013c0f492da9a8f06bc03f814690a34c8463d8c3718e24d5c64885eb08aa31fc329804310a131fe28b9332986f4c8463d8043044a079c10c8c73038e1ddc4168c37192211542f5886d191930de11281e7264231ec2fd8043038e323410b8c6d0b2e0f842a3877522ce1de43e5837b0b6e1124357936318fd30b66168c3b01d2089407c8c0b0e7f013c39f4c2d844a30b40f380e91836010c99081c70ef246e43a19359186e351c99d845701f2309299dcd6d044a010c987c1e725e935b607e930e9a8f4c8423680f92676309261bc2250086079c0e3877923724c84629810308ae047a616cc1b0086307c9908c2d186e314c61d8c4326be4d5c6334c3781d2010c99093611ada4d9461b846d182530de9ab80e9264208946b08d47186d4d961128cf3182a351e22b8d469adb4d8402193211ada33cc22b8c12a6c719e43154d6da6424d5c021814326c635b46a9935fa6be071a9b1c46315154d869908c7b18e24d5c648845501d2089407c8c0b1a8f013c6a34c2d844a07a46168c3b01f2302a616c043264230b46298c4326ae) (ReplayFast.packedGroup 6 0x459c3b887f102060e9c70b83c50786128c21d846f073e384495c915f03d619668bc8dca8cab00440098015005e041c22c81270caa19647604731845a45e232cc4590a6207dc28a81c50ee6447428986590a16457232cc1f7038a1dc43e787790e861dcc88e932d1d360e7c237877522ce1fc4081843b09460f141d38ea68cab00440098015005e041c22c81270a6207dc0e287790e86282a2cdc3e901de02d2093c51321fe3afc0938e2c8af7021c1ee80ae824f489c3bc91b90ee2040c0178367024e3eac0278727010a3f640178215210a05dc08c4127802245e410e822d23323f62083c513024e3d146d88e45244e1de43a18751020e07a47689179043a08b48cc8ee0820f15ec722408386ce041c04187268af703bc242800700e5049e28981271b6636d46c292270eea1dcc8b3911d0b3607ac6cd9179043a08b48cc8d9c85db05040d941278a2e145429885130e6e049c17685310af5166e29883e90bba1414307857e8af707dc0e287790ea215ec2ccc007090915ee0fb81c50ef21d0c50242ed9e923cb42f581f70f060f141e187710ef2128c20287cf0fe21d0c6018f25073e11bc21d80ef001201ca093c367010e1cc47a485eb0f061dc43cb8abf0a1216642cd859f1dc6049c774810904b61c9c16f804f042608b476941279e921e0c3b9911d0ee21e640fb8c8f19160d9c1278b1d009e2fd43938287024e09bc13982ed050a0aec2bd86590caa4aa258ecf4903ee15ec769865d1dfa0a94139820b03c92afe3c18771225a17ac04383670eda1554792839d080a0f441d84731810e1cc239bc5150a62144c7238e4903ee1cdc3b887790eea1d0c8b38abf265238ea55fc7f10bd607dc1cf846f074e38f41e284a308760ea60048074874f16542ee9302811b14542988513005e0054009801106ce0ea458e808d074e391c72485eb0e6e1dc43e7912d0fe22afc71e85950eda155471d839d073e1014237843700160f3c1d84abf878a0f0c25184050866300c237839f1c751cde0fb853103890e9e28a85310a260d9c55f8f490bd607dc60f8f2516e61cdc2aa87cf0eda300c1d3840507863cb260fc1f70bd60e7c23781c518521dc479687f1183e0f12614c3d116e52bee043859515f5307e2518432811b145c28a85311b6636d46c285eb244e1dc43bc877722521fc43a8882d0c32185c43686af0d7619746d18daf1b42307c6cf808d09460f142778da902d6021c1ee80b2983f09d413882df05da4c1c6ce4b1da37a2c72605c6af02d613ba601c55500a20e42129c55504a52fee15281e297ef1a8436b4bf58aae4ad258ecbf5163a36625fac1030a6200bc55f8e2f03ee4bd258ec1f715152bee1ee83b0959b16b45c743a9959a0ea487f8ebf020600bc55843a98a2a144c017801300220ea47158ebd0ff217ac081802f0026004421b843908de128c1cf83c5218a436c028808716390ea62f581030a2a144c55f8d9515f62c743fc843909460f1475183a916e52bee08180511d320e7c2378afb086d2c76081836725c52bee3fd875f8ebe047a566cf451c8a2afe1f48b72956346ec91347f98ff22082556c13309112aa61f7837694431be43798a178c521b5a4e5c64f258d1e6e00d83c28f0f00ec01a8d8c8ed7083c0b182fa83af042412d81d703911d7601f82e1020208243c391290f361dc412d850703911ace2a28043038917c62a28043039105ce387816f86a6216c3334089811205bc0b9437b8a8617b40e381ff84b2075e3cb877082e70864623416f8112214411281af0086151410c8c41187604040b78c3f02e6310c14481e7038e1dc43cc879704b2142c2f485f303b6314c0268055189605241a2834908f20e7c8ef851d0046084a0b9c17308d2118c2368c5b18ae095c63341d384f618b20b9c851188205bc61f81010a8a010c1b08225068a0d1c1a481d318ce09ec5628acd155609440e681c70ee21dec0b941d390a231040b793470a8a010c41087790f960dec1ea8c6282df04045fa854500860d840eb816f03fe310c13d81d318cd07fe112834506720d1c1a483430512079c57d8aad1602071c172821f03fe0cbc1988779001e285c58e8053036e12b691a87390f6d05be1128345068e0d245628acd02de2aaa0ebc1010a8a010c22b846908c611b46298c5b18ae319c2fc81d71886095e13d867d2369075e112828903ce071c3b887990f2e44b412c82570a1a142c0eb81db03fe013402a8c4b08f20e6c21f8405094612bc1da8c4e875706dc94042c9836e1c4494041d38086208408091ba82df07fc2a2804306c207340e88cae811b042404640938da60cda046c5f308710226428808919fe3114021854503921de43e58d0d183e023410b8cb8811b31cc2368d0f08ae340c2fc84631a0a3434021854519aa07243b9911d0eea459c3bc87cb06c208942cb93390d5e023413e867d0c56151c68481eb0aae447a046c46d1a1e115c68185f908c63414021854503921ddc3d382250c6218b42a386530cfa342467581eb02dd0226428808d188e310461d80430a8a07243b887790eee1dd48dc87cb22ce318c3cb912917ea0224049934682e708941a2834903a607443b587270b22020410940d382020462046c851011a034a0b7c2890591034e63a803f19ae2ff4694853f03921dc43bc87770eea44a43cb91b922ce4d6c044c7b30202)) (q (ReplayFast.packedGroup 6 0xc7e0ad831f2667097417f532da5da1a4c185932990c21b0a991c4f31d361a44990c81110514a666cf830b02a24a6298ac7bd0ece4852672c5d119c9099613282fea6271c1c3078666a61f46ec8bf814a8dc30dbc1b5848684c30984923466d8d32055425446698cda1b84334530986121a4c982c60f0d854c0e07381b2a58f12349638486a4871b0c921817ea5f7183c53052f58046007407352f182760ae2972c12b08e931b66368072a5c709cc14052d180be104a3d2c33f0c7a1e9496652c7826e111295ac1a70571131626284bf02c2477a956c79f054502d602880b5268944368868e771cd20f5473652a982ce057c22252a382760ada928c04324a14a7e98987748253156c094479d8f3a4b328f9c10f23e54a560db830d10b94a4e8798eb107de42a2946c8110f714a1e0868444a4fb00ec93e8af8a50300ec001927da60a0712934c6830b19285e37d86f5142d499e03281e2a4c30b6c2c6525787f21b72926d13d057148d60b38302a46701a48bc51d580ca475290fc353241f216c33551ff80ce12041cf51f385de09c239ec73d00e5476e78d8cf91e8d475615481e2a377127495540b5a3b601ca058c65d21ed000e05a8003016146ce02f8658a3230fdc8ba517f80be0e728b0c5ed0202096a0eac1d506ed0486090915f801602ca5fdc5170a260a945fd801d04e506563858194a2bb14fc93441d78be6075a558c03b15611cce1e78732a23314f488c4d038372340a093c03b024d07b60f69358a2a314cc8ae459b8062166a654c03f1951450e167928c90ef4bc443b4ceb821e33aa64cc545193144c601d81c4a23f00fc0e34fc58a6e47ca0ecc34503b1282e01c8a0a9e4b14cc8af43a78a660e9a774c15524993a6e26791909d330d048a84d818a8a36023c3c0430f0d375e24e92e49b3f0c2c9684d9d836e48d26c2c71923a936060218376927336046c28939060e22fa6c2c309061a228a6c0c925129e0c2c4524b1d88b22c726bec085224935ce25783c49adb193c9564d698a8e19e49034d618aba157c3814d5b8bf609dc3174d578ac61cc26a9c5492639353e31d82a09a8f082c3464d4189ce4972687c067073534360d3818c9a1315941ce4d0580c606ca681c34f22fe1dfa67cc46708da3d02678c22503d6079c67b4ceb8356339e93582709037037c0d947f590361fd2672c5cd0a5d338e27192a309fd33862fd862a99bf027425b83c49933010c64c4cdda41e4a7c969419589a21a4495992c110d206549434cd5836e498258ec03f1639334e2f682589997152c1c14cc584ee09ba661c2d3029133063fe88548817102c4134cbf8416474a3ebc7d70ef11fde01987f699730c1c0904783806a1e0a65ac2a505b932be4218c978ef630b2645c05d18f5320e65b81c88c2f116430b4c7b808a03e403f4c798206116408f4c73a2ce16ba637c035009e4b6a636c7450fb1319e024911a98b745841bb4c57880e2e125edc44b17b5314e93e81c4988b101c6144c41880e20e48968afa987f49b424247838a721e0a61dd29506ed10c639384310ed930d689687c306ed30b629c917290b34c3494a8858985301542ad8390963b17ac58e914a8e5b1cb43ef8afa8ebf1d7c3e645a9813e16a41e348638072040c1b384570236218a58ed21f0c311d3e15b826c823746cc08d474d892e1d2640387c48e831d343a0473b8e220d4239bd2550d85111e1b784468e53017c1cd468d8d56059c18044378e161a4492b438b80d248ca171c32123c5076638a868c83ab4a4c2bc412980aa076206ac56317f5015e3b6808522523a8410383670fe21c9c21c8437025203540ea838b20461eac02b41cf808e00bc2168c1f07920b8c39481cf235e0fcc7178e170a7e489c399c0870b2a325a0e7c0470e520b8c0818c1f005e073c70b83f31c5e38a40bc8b1c839f021c3948047005e073c283850d183e0f243998e2e8cb315841ce41cf808e1ca41718103183e0f2401781cf1c2e021c32c8dff02ee02cc090875b0e9d196602387290cb230a2399cc97244d19660238729039e385c61a8c3905c600bc717853f0b3e021c0818367244e2c748cc877102e205b43f887270eda196421b812901aa0e2c399873a8cb3167c89487270eda075442741cf808e1ca41718103183e0f24017801106ce0fcc7178e290a7e1cdc6ff8c2d0e921d448948779038a08546eb8597010a081c3b6821d039e153c32c4c2d82f24c34614c2151bad2c768a192268e530b8c017935c8a2320fc28242e3983e0f24046804700220d9c6da85430bd60b8c6d8872907e636cc6d485950a222c7457d8405080e0e746d34b1da25a20e489845118b2a153c2b085111b4e1f7c2038afa8e53011c1718db11b6a17ac60f83c9011a01241b38daf08a236cc35d87290b2e367410a86db23fe064c52447298d76150c4b987290a9e20fc4168fc50c210b8e0238db3008e36d460f80470bd6150c1e483670bba0b8c58e85951b520fcc6d786bb18521412171c5430a120b8c614cc111085307e046837e97eb1bf42f34b1da2a60b8a55fc65b0929282e0bb914a940b1a7c25f473782ee450c0e446558b520f12093c53322be041e93381c4811b0124023802f002a004c00885130a6214542a5837d0a9202340838459024e19547178d99244e1dd48b387370a1a0b8e1f482e28e6f489c3b9911d0eea) (ReplayFast.packedGroup 6 0x4e7c1959379142e175c95184e9161e44ec334cb7b16862a1c5bc8a2f0ae619a2951d2d503152c762a18b1c83db00cc0f652798a764d52919c20f27e9483629f913084c3192413051dd8c9e4a8a5acc56d246510c61b38430962b040c8ee4aff80f649e2312c6fb0dea157431286d694d729ac58a8aff16b12c5615e82c3162919a60db866895ff0b0457f46258c521892587d20d161e0b041618afca80f410c0f58f72961f2c3c15e8b4ea6730fa41e78e6c9d4b079c7c54e8b9d163a9289dd13b07c20fa4734513ba03a0f8c73b5013879e404a7bcc1eb1ef11df612482e30df61bd419893890dae04f4a0386f500f601f438086fd01f203dc11f821b03664ce42eb877d2275501e2ea9379142f0b8c1988a1701f229fe0de821a94eb07ec3c087ba93fb27f453a830714fd50164cc899f085e263a84cc5a1077d3a9675283d107c64262752ce9507963a92a01cf8303d6420aa00c1eb27ed342602f8d08a7ff21cc798846308923cda9fec565081a45fa9fdc05d27894fe604e84bb02d13a3622c8e8ca7ef43b422b8f46a7eb058c9b953f388aa11b40f58f34a7e34fac0f59211216d4fbe84281eb1f093dee7bd81eb20b94fb685b81eb1f214fae76481eb1e354fa672d81eb1d7d394e72981eb1d254f6607c82e2965b0cc48fa4a6d857e29b2199cb2d1656106c59842e386664ea419993d906620ccc10d86fb0dea1b5c13b823f05c54f669cd81469f4b4f640fb81e91f49159e2b381de8bc317849d0520d94fa2a4c15f8a6885c70504906923105c54f9e1678272a7cb16542cb8fb6952f14e4028873494d72a5c53f82bf14d54f8e9f181f303ce37229f1cded03d23dda9f0ce2103d6370a9efc085104204041b1805519493a2e1e783e907c23a2a9eec3e9079e3a7a8e5d19d239635f2424c8491f5207a4715484983ee07ac6e445e190921782658c08b19614f6e2328da4a7b337140f58e24a3c307a472c432b865647829ebc1f303d23de29eacd8703d636529e9c1e91f114f4688a81448e5f1cbc0e0527b8be21514021927aa79f3bbc77f84551de94f3614282a505054ece39f93b30a864f0629c90fe9b8f4f349e081f503ce371a9e0d3c11bd54f360f981f703d23dd29e5c3cb07c238529e4c5390a7e151485a53c787963e5a9e2c56722f14f0e2b3823522f14f060f58db8a77f155c0f58caaa07f4efc2368457207d4efe80f8459202938167028da51b5611546da4e059c0a11b422b8e1e9c0b383c22c8e04a77b37540f58db6a77717ac30c53b9a77237ec0f58dbaa77307a40fb8f80a76707a49d946258c4a162a9d3c1b70c720b0c90f538b8ae619a29b2ca871522106c5444333818a0cca590cde703d23dca529c2c316850cce12483328f4b0c1c9d34333847e1bd427f84e50992140424883330df616ec9bc82450662085c9c480c101721b5c24e93b92776175c88a81450c4a0aec6ad82cf2412294c590936509ea106c5bb8ab516f62c145ba8b4316561a640e6870f0f494d965a28a31170e2c1c59681b70ae60c1c9c54b2196422d32529ca871526294c53e8a8914e629a4547870f06824d929ddc5cd228a4dda9dcc56516da0e7c00f8a16a76f00a40df920902d14ed60fb81e91eb14ece027853f0e69438687090ab2172112c85150e1a1c2112423090eea1c343dc22a90e0a71f18149c75311810a4c429d8c03f1b494ebe29f81c6a11b42346148f8ea75b09f43698280a6cf14f48c54b2186762e8c5908b8516f22e749b38b30a75717745bc4a178df61bd436b8a170c4233929d4d39b02894e9e0a883aaa74b39dc1e890328cd31c3c3348356a747043422043338df61bd41994f339e66115478c53a18e220d5a928c54524a1178638885e0a73f1bd437e86250d0d4e7638885e1109247929cdc1ad01f541a631c8472a0b7416c1ef83cd20a9416e83483cb20b548ae06283fea39b134491544a98d22054c26a84a8968309cc1414a5186621bec37a86d7271218848e64a2594a20c241868a2494a329441838b40a5c74b8c1425095893a14021edc7010b46084c9c2809703650ba60cc82e887a70f4c84a83db07e20fb484c522b8e160c24774922b0d894e6627484028cd3216c33453978f56367a9cac05503b51e863c887a0a7270114066539190b64b129b9c31d0601481637d9373271248129c7c11308894e3627286d4a5c70c7497142b584ba0ad417f538b8c760afc90f53898662285a89dc5a322754e1e00b80250199326e0088c9aa6db4e1c827520d8e024db49c2920ca70f39d41f7901aa70b026c9b65383808600fc78b45d78a4614a42eb43538e1e0d4a9bcc36b26f14e061848a1ca6ff16b487e537d8aca0e829bdc3d71e394de61b6933926ef037c209521f8e1e487a06dc0db00d51cd601a8734a6eb14fc61e4b218c7218ec590536d8b46084a5b6c56507312c9e289936c94572db4515830b164d4dce198862123e94dc6387871117454dbe5a48b4f09262d1a9b6c5150bad4dae31c885ca673148499c53698b420f0a9b3c70f268d4d9631d9346a6c7024404781b2a6c3004400980e6a6bf14b42225023849e408a15ac1a705694d760df82b8a6b715742c44261859e098242ec1b7061a217442d9312866713b419986d8a6b3147c29285d6a68f13d4774869926414bb697687b6a6771ebc174524389b6490a99cc5270bad)))) (q (q (q (ReplayFast.packedGroup 6 0x8648cd8d00893303a428a80951436346c26f84990199461628a912d0fe2202c68b8a1b22bf10ec68d4d7f8fea34ac0fc8c490a2613d463b88210ef21fb4212842301d203bc2ec8c1d1afe340410a8cbd2332087491d824d193e0c9c1ac8cef1b07079c52e4d7f90421de401d8d7782ee457a6b7c4f70bcd1fae3fa81f91a461fac6938d6f1a560f9435d85050bb2303a6b7c8431ac71dec4108c768fd71fd40fc87eb0fea348c6a8c3e51a551fae69187eb1a551f5e3eb82ca8fd713d42ee84230fd620741ba846b18ed34be3e187c50f9e1f9c1658d2f1aea357469d83df08ce35ac23c843f1a7b13d4279874907f60edc5e14d2f89ea0f842ee84228e9313cc5d7449589e6118432d83730e92125267ec4f509e2516a666c2171999336602191a0992711b463447f58fea07e2634c4f117190dd627883748feb1fd41f080431b021f3461cc77b24511fd629880430f921fd46c087cd0ef620846474c05871e34da3fac3df0fe91f2622a87c88feb0f8c1e587f48f930de43e484328feb14546ba8c651a9a286c6ae443389e213cc2f584328e6312745ab44df831231dc93c8d00893300bc63c8c76887717ac27884f30876040c63b449789e213cc2f58451092e1fd4219449789e21aec22884de886b33648c28c9e875f0254016438d803a477a1bac6bb09bd07e60fc8375289e34ba1bac1f90792360c1f4925318d107e624b8cfd03f235fc0fa838c83f30dd469781f925f230e21c6cc9309ea360c2ee853308461fbc3bd911e83f3125c67e83751a5e324c27a81f91afe0ebc21185d9086a1f642a4838c875f125c67e81f30fde1d143f2912d03f235fc649803306ea34bc27a84f100ee01d4077800718d20ebc98c83f51aa110d63bd803303e64ebc6c141f989ea10d424b8cfd03f20dd469787e50fde44b43a280771a7a514224bc3751a5e324c27a84f1092e30e424c8d7f0e621f943f7912d0ea634f463480ef180a358ca2d8d509ac70fcc6bb88711b0534f66c1880b1aa20fd4602c1f7150d202e27a84f10b2a0eb2398c499180a35fa24cc4f50e621f543e9880b0fd2126421185d90b191cc61ba8d2f0a9213d4279838d0bb2108c3f5880b0932481c2c58cb30ac220c469e449989e6194c34184991add0e361c685890ac234f224bc3751a5e125c97c8d7e892f358c3f287cf0fce20ec3f5880b0fde1dec1ba8d2f008e324c2798d830bba14cc0a18d6f092e117c88d92911aee144c1fc873118d10b2e27a84f30595358e27a84230bb230146bf8c0fa6f21632602c4f5086b517421143759926010421a8d6f06ea14c460747c18f9a1dec2f8474d83ea447a21acc9309e6118c3a687c086eb324c21a8d63008213d46028d7708d20dd43e187c50f9e1f9c21185d928b235fca2ec5dd1b055166279838d1a7a506e23c8b8a980b324c21a8d63180a13d427884f328b21f0c3e287cf0fce108c2ec8d830bba35fca0d838d1a7a11e42718b94871b13d4279838d0a9e1622a0dc4f109e62ddc5ba84b109ee126ca0d545b810e0ebaa2ccc93008246846c144358082115c1ba87c909e213cc0818434a8a303bc6344cd1a25a20e41d34731a41a1e0c8b681eb1872334465994510e61515e39084f8a8ab2de45b894538e424592a28c4f509e6013402f838f1a794e4627a9390a89f0f846c14c6f83d231baa26c5f304b14aae25984450882191c955515fa3721d448af811880e700c4039544b8ef61e0aa1ac49f2869512698584148cab0d1c3228702813f027c32a45818b0616042975447a20e0792a22c51d0a2a162aa21d26b04d951065738add287f183c57245fd8c0217f438153919b024e44211543d8ac6078a9c8c7e90f8d17de2fb85f50e0545de0dc870f27220d5a8abc691099a1b0206bc0d722ed2bfe06191f703162bfc91846418e2e455c24e914709fa13949c7463f8c8218fc297413b8c9e12748dd813b16b20b3c8ee543b85aa44123edc57b0fb62beaa1cc02507894d9e9b385b09887310c1f18ceca86f019c1cf54358c86123203cc30d075501de03c800100ed21661f78858a8670124912543187322db4a17c5690e05506e6b08584a833506411f941aa85b06ec11d542b802e007c03f541ba832032c27592852846127427f86f52836064c0c68215035208ec1c5841728532b8c4e19427883e2b6aa12cba70ae62e92a11c4eb09f55086289911a90c73cfc75a90f721c6218c856541f80c60e6aa0cc0cb09d650640c9818d237e48c41b492d50a360e12a0ec1b906a9506e1978192a8334a141269417819613ac1968192a1d3133421790e8a82b04c40a24cb7807e32dc0e35413a15e114c8505411a7ea1042a07c5f9087d50362df8824a7ef4fdc85b540b96fe275c20f8b8ea81301fc02c805f082d4fd61cf806308294f6602f807ea7170b0c9c5520fa41e0d5a9e1c5a5077d0ba619482d706b90a863dd87b70f3e1ea417482a0a49b1bec37885e6827704ec6b6914716b249329cfc5830b0245ea9c4c13105714de625081238e3a140208ec54508ae040c97b40058246001408e53558ac216227f4c1e9009e329665281c0949f040c0808fe893ef0c244fb4a1794e627ec1838a7c8efb27e4542830b14e1175e1848a4e865711b493d42e38dea1404124877d0dfa0b8c03d93d92786441411f849127121bd437d83310dae0e1430386d90c4a) (ReplayFast.packedGroup 6 0x10ac1d0847f090216942d084f70e0512062408bfd2322451420784b703650e8668b80950876346c1d09191081a13cc27b85e718ee11645ec43a18a3a168424b83bb0742139c64d449789e213cc6b78be2887711e42578d730a4a10fa215c43d0bba03a427a843b0fe61f9c2154433871e0dd4165842503f20ed421e84df1892125c68b860b0fca1fc48af84790865182e2ee84f50845137e1c782cb084a07e41da843d0bba14d427a84230fde1f9c3f68753107620d426f8c1d233a32f43a4915103e2327c288c22d16b1137e29a880b028615d432e8cee871f0dd41da808d070a0e1c1bf83c9071e137c6044375876a0234305876f0c160dd41da808d070a137c6154375876a137c04681f906ea11ac1c28c0c86eb07e41da85dd0d760dd440e85108c170ed421e8d2303f230141da42cb876a10f42ee84f50c161f446918d1307ca0b2c40684228fa30ed42ee860b03f2023427a876f08461f943f387cf10760b2c24a8d328edf0f241f283e92256012462e460b876a10f4046860b1a260e3c3eb460b876a177461781f9087a14d404684f506c6155416587d50fa61f3c3e891210fd220bc211857507d2182c3eb915e8c1714d43eb8d17189212bc50d8c690b22182c3b747d7870a0e1c3eb4435889631f2212c1f9076a177429a84f5084a196c21a84230fce1fb441d88350aea1d2628485b2886b0ed421281f9087a1d2421a8c768e930f244034425876a10f40468d1f084a0f941f48d65070e3162212c3b5087a347c046842509be0ed224ac6bb0a0910f62ee83e1272110ce27884f307ee12bc5da43b583f210f41da8d2b0e9214d469583c9092a35ac1b987c30f9e1fc416584331a76357423c87dd09c634f23eec4f109e62f5a212c385184d0ed64028c650fba0ed46b5843d079202340fc84f509e60e1461980ef084a1f943e787f1260210cc69d941b1ab920160468c668fbb02343ee8c6718c91f760468385186610f41e481f909ea03bc21287e5225a33f46a683f3103235d21dac43d079202340fc84f5076a11746ba83f907e631946a68cfd0fba1f9c5de8424876b10f41e4808d03f213d440f8805101244b43f48425177a31941fa8d4d076a33325dec0ef070a30ca426cc8508ca3592425c45d08d632023ebcc09189a1f5c3c1480d8fd21f4a21ec43d100f02341bf443d83f214d427884f31a5620341f1803d092a201c3e483771ad635346ae87c3087a1f3c6ba82cb095e34ec23c8bb4901b34ac0fc8535101a010c3e4480d901a35341e58b730e9311b4647443d8a6a125427884c908ce0dcc3a48d2f087a2ec2406cd5d18ca14d440684c907be119c24a83731a5e1d24292843d228920366ae8d75095e324c6474807807a30d467e43b589ea13c4045859f0769154638b8500886b14d4232803f103e201440688070f9e1dec42682cb0e9a071c2a88d1319de07ac21a480b8a9e1cc224cc71709f1125e668880a86fb0fd4929408d893207e41be849710962ef4929808c89bf177427a84de985f13d41e7880b0846308e3f387dc980b177427a83e50d76108c3f3883b0a092ef62ee84f50792137e211944b0fdd125e24c81f906fa125c26f8b1d89220f6255fc71b0bcd137e1be81f90922126442585dd011a494c27a84f107f20fd45c28b9d253a13e224bc5150a92023442585dd0092125c61380f9157e137c1f283cf1aca350c10c80951436341c0668d550d7a05ac58e8c80957f13d41e483f50846350c3f2912d1015125e42585dd011a144c27a925307920fe41fa84230fca1f3c89682cb1016308c6988d4516ae125c23c8d3e9097023427a84f1191e494c1fc8d7508d62e346718b7e903f13cc55f481988d6323a3fdc7790e8601da26fc4f528a902362a485170a62144c26f8c650bba1fec00a8047011a302462a81f723be1e0c3b887730f9e4474165857f189a196c23c8c588ff731942ee84f509e21b741e484230fca1fbc3e7912d0ef60b2c4058783189a3144604917f27fa0edc5ce87f58e42179a26fc38f09be0f241f38d7507a2353436e8515002602346b98d5c89bf0e3c27a84df0ee21de43e787ed0596109469d80e901de30cc270c04727b1137e2989172871f13d42ee83e9084630443f7437d893215240fc84df18c20df42a487fb0a9235ec1f484f50ef21fb421280ef252230ba1bec54918c200ec6bd83e90a6213d427884f306fa1fd40b584eb1ae21aec2708819103e1f3c3a980b30b36000c0038c2f01d20e3c9ec8d368feb318401d8d7b0fea0fcc6a487330ff7208464447f598c213d42788d7108021fd451883b7146d1fd60bc8c8889bf12642a48d7b0a6207e426f83c907f20fd46b88d490d76202c89687eb907244fa26fc4990a9235ec28a853103f2137c0b587eb0ff61fd46b847fb89e206248e28d0b0d7a139c5de47f589e21aec270881d107e085c2db859719911fae0b583e5079e35c46a48a1b031235646448d0b0eb31af458e44df893201242a48d7b0a2607e427a84f109be020404a8d490b2a0f3c1da912d1072466c10c8d0a89bf35ec27a84f3019a03a411f80f9185e467c9d98771195a1f3c8bc8b59009a301224cc51503f21fd43f584991a560fa41e78c491a2e286c68d843b1ac61fea24cc7eb0fea07e427a8d2b1afe46143f28839084a12641fb84de8933461442588390eb2126426fcd170b2a)) (q (ReplayFast.packedGroup 6 0x18aa0d1c1a3033a127467187dc833b068c67184f308662dd421981a3084a1c9438b87210e3a05bc04684f30c56152c2a381a10776139c0ce8bdd17d607e4165419d811a0eec25786070dce06740cb86e309e61f5c16585ad07c229345b58d1b1a3e0c3422692428867068c67184250e2e1c8438e816f011a18ac1da843317222e8c5bd8ba70b5a0b2c0d04433886602340b784250e2e1c740d186f30c56338c39286070dce065c37184fb238e132427384af034228bc5a18b7d061a1f92219c2bb0e91068e21287250346131c27884f308660aec3f641a3898e13cc212872109e2068c5f1872516d2120404687f10a8e35ec2b98aa28347109439084f1173a12742128725098e02342788b4b0fe2152c24081a31719120604686070dd6065c37185dd09011fc62128717098e194c0b7862b01191fb624e874982660522263c4f126f22e7a0b7c425011a181c2fd84c70e3a1c5c39287490922127437986eb09e2065c37184f317ce2da45f287ed02de13cc27887f116d11d2621287250e2e1c74263808d0bf61bcc30386e709e2065c37184f30e922f9c5b48be509f613243f687e50fe30aec15f9247163d1fb627884f3060a0c341848a4b22122cf23f2c6c324aa0d4a3a4c425011a17e437991c6898f109437886f5011a17e426383b70e92444c38e87170e4a13ec3168491076a0eec24e86eb09e62ebc5dd8bb9147e2d543f4826116251d2621284f70e91131e20884c708291d263f28425011a1b3426485f90dea067437184f30e421c9467184e70fe2105c06f87f30fda2dac5db8a4d0e9227b23f6c08d0c0e1b9c0cb86e309e61fb451f8b55061a0d5492a91c88fdb13cc21085ad0fda279a3f9c9f117d610845dd47f1884a02343f285f90a3e1bdc37a86f1098e105425b943703651fb66b58d5d089a323a3f2c425011a17e437984f7238d10962798425212a2e2a212c4ff084a425427884f309ca2e52219cb6905862a8a212c4f3084a42545cd4425a12a13cc21291d9086628d224bc86710ae4c4a219c501084a338c21984db011a125c329862b0c5a425430386eb0dce06740cb86e309e612443f283b504c22c2c3f48b4905ae46a418286c310d21d9c0c083e907c634aa3f4c2bf10b91f962128ce3212a1f762798b74886713fc046854722ca4254279842519c62e6c5ba84f3034212bc21985ad172d10ce046854b0865109684a842485ff059c35582fe8fab0b6c1ae47a190d61bb63df8354892f425424b45e18ac22d5a240c35710b6199221ac51b0a5a18aa1ddc3bb090110ce6ae8d2b08ae323a1ddc3df1aa10ed62a5837e8743151c31543758bf2471a165cd2b1ad6112422d8d5d095e35d20fcc3e10bba349a0d1cd2b1ad6118c64741a1811a152c21a8d4d079634aa046c3a10a020e8427d83a1076a023438b8721232a0b2c37684f5032e138c27381a116b62f245e28a41175216b41dd41a1876a139c27184c9011a1c5c390871d0de20e848ca81f90dda13d40ce81a103461b8c1ba87d5086616b41f48b6117aa291c1d58305060e2bb459c816705fe09743468d47049e2c640fe8abd057e353c3d08226886713d40fc871d0e2e023439087d507424654165843316c22f5454c86ed032e0b0c2f0443389ea07e438e8717011a0ed427183750e421f5427383a1232a0b2c21947d597a6183c5e84435879e0f8468b44338dda13d40cb860f0b5a2d7c52283bb861a4e72046c08d07420ed421986f30dc20eec390871d0b0a10d21ddc51f0a460e541dd4435811a1c841da8ce30e2e07e416583a108661bd438e84351af61a9e5c98acd16e510d621a8411072a0dfc2c286a688670ed41d081f909ea13cc21987d50dea1c743908717179a2fb45f48ce3177210842d689ef235613ec2578d5d17b635aa3eac3a10a0110ce1d0850103f21f5c30787d5076a0e8427a84f30e421c5c5e78ce3177610cc21a91aa8faf13cc5c547d587421bd428044338ca6183c219842117d510d6425884d095e10d423284591aa910d621a8c8082c3058401647d185b20532353c6a71acd0eee6728411082e0eec0d6864b0a5d1f2696f848a898f06a420784c68edf50e42974749861a02a41d543b589e207e41d085010e3a1c5c1da46a788c2349a247c41108261bf40d6848e8d471ccc913443b82ce492a1d0d379093a13cc1d0842509ca2e2c35181f90c1e10ea351c4f3173110ee2798b9a8743127427884f3172a0e8421d929d09fd10ee24e843a8c171a8c353852e89bf172420a43a1893a0e82240cd2307c235d21d0c4f317160e840fc84f30902125e27993791731120630784ff0e2e2e6a21dc4f509e62e02215c0df082d0e860fc84f109e612741d084e309d22f5c5f3860f26f22f921d0c49d09e213cc5ca849d09ea13cc5c0849d074212bc046837f085607e425a84f709ca10ec21ec5c926b510ee279841703621c0c3398b8b1736183c5cc443393e2183c4f7442b859607e42798d591a4e11545c543a1885612dc25a84af093a0b2c04681f909ee0dfc219840f081a10ec8ff8b5703662ff41d0803717e510ee2b0856918021c0a219c39928621584600442b893a109627884f317290ed65c68ba10c1e2e7a1d0c5410f922ffa1c7c3e318c90dd65d6860f17550b2e0fc856f076a177421e842505960dd41c78bfd08660f241e783e91a2e312404a843b1a36) (ReplayFast.packedGroup 6 0x20361c592b8901704c493348098c9e4bc2403c4af271d12d62d284b5078920162fe84448b0b147c28b85848fff12d49e147f3895e11123f8c2cf04f91f96322943a8fbb124c33547d5860e47aa3e0c1510616060238fc71f0fa91ece3a8877903911d7e01e83ef0a7a298c91346e180821d7a35bd26b04e51a8e11991788c270bbc13945ef863a351a1dcc59507711676385815309aa0eaa14fc30723d6054495b42658d4a099214ec4c9234d08ae0e6829d053e067c374822a8ab312c421f45279dfa115c80e41d18a7e0742287d03f279d12062e88b56869b4bec53242e585ca3b041f08e9686732ba4a1f8aea862b0da4745431387ce0f9474a431182125132187c53903850b961f183e921710a5e1f183e921690a5637e93fb056d0a4621a827e851f0f843e0408389021404379807d01061bdc09986e10916123402f809304b304449af9272844314f429b854121fd087e61d80028407405c81b84571ded074601d86a2832b4f7475983d121ad02ae291851b0b0d024e07b81b2810703e403e85010dee13ec275919507b2120409191c501264dbc041836d015618b421a832f254502ae07b93a307464a449ff8b7317262e345c789590b5a02ac182819481074a447458082815701ec1b6800e812708fc0498215037a4a8c0c591f70a4e056c109409389f613ac03e85010dee1bd41ec848102464714948816b01ee163404981d1274602aa0e8c62d020b0cbc10d40ab81562dcc9d590e0815743d475890a921e63f4c86f803d08aa2162049c0f7252205ac745929306da02ac289851d0a3e148c1df910f087e18ac20b8397103604f4049800e81574a44745836d252603dc0b58b5708560f048c083bf004600940d985150a4a110457f813d0c56024e197886318be44ea041cb7516f6124c5b94057837a50b2007d273031500361a18347067208945fe8093010633fc10a8219065e0cc465d8c471a5235e401d8597244e46643b88779044244a43cb8209051e34b402b800d18ea0404669829703a207340078899119a238c0b8834f0d6a4bb2006c597244e1dc489482090eea459c3bb87a70ef21d443cb9199043e088429f803b03ce003202bc28f1a5a020c67f8219188e34a491387710a7e085465d8597007635e41128345068e335c98f87e51a3231d41b385eb08b23fa402b400d8b2e0b9417385ed051209640068009020a156410180ab036e0b12055c0ab0372284a147c08319fe085465d8d290b2e08646238d790126489c3b8912904121dd48b387770f4e1e5c1129199043e088429f803b06622ff419c8347068609e413d8cd718ea33b417282e70202079c14482590a1e17bc3938053040605c465b4203834a1ef44138203160647942d842038e161c1c1634083868a0d240418cbb2616085c68a8d29188e0f749138d790ef21d440598c7481070c140fe808305c2335c42881758146086a041c345068e0a5466b931f10a2346401d808326ae0c5463a8d2d0ef246e45054083868e0d1414a8cd7263e34641b38851007635e41128bfd067233b40f381c10ee21de43bb91290ea21ecc10182090442087c2ce861303a20a44147800f010603f413985fb1a5a0c3c0ba81a5104e0d3435b8310861f0c4c055830f0d6e06e48b54613844a33b40f38345068e299a14ac295062a00ec0444315940e072214ac771052a44a47508088852b1dc43cb850d04b6040463a4093844a0d141a3834914b20c5414a8c470076024a14ac21704321f72049c315044a0d1c14a8d2d012633b40f3828914ad024e18a8c750202022411283450686328c33d867d1a4a34e468e81eb195232dc22f816b02ee34840498cfe852b0c5463a810101122ff4112834506720d0c30385430bda20843b887790eee1dd48948797237220b48b38259052e0a5408c816b02ee05c40b68cff042a0cdc65d8d290d5e0b9c2cb8d7d26ce184c110821f0e1a45aa18ac345068e335c18a931f1a3246f463a47e5868a0d1c98f8d19020631d23eed33719fd02ce01c817701651f5e29f8d1124191f262ab85788f830f8c1ef8eb88dd719e48d246e782620d1c381910505720b3c17b8cea8b6f165c2db46e3a4da4c32318c0850e4d17d62b1858889f3101c54444f58f82214a263c0ef24f910e610e91ca8867040c22c85eb087110962128eeb08aa3b9a212c46d08ae3fd21bac3f500920332165c15d09ce063a0fcc4cd10c906862679296832f20443ff416f8ac20e620b2c71709fd0236046849d09e613d40b78b80811b068427d84e3034212041c7808d02ca152c8ca816f0dce13d40cb86e309e60b2c5ae8a43086607e2165c08d02ca152c0d0912b002605bc28081f90de61bc429285f907861f220d0c165011a152c27d84f109ea05bc2798bcb034244ac02392dc834313a428081230de60dd4315416582de13d42788b83059605bc27a84fb09c62dc428a816f034246440b242cb89020e3c8ca816f011a1b9c27a81970dc613cc21282cb16ba10cc521448189ce13ea219cbcf1786181c26d830d26f218b45e682610fca0afc58b42cb85960232212c1f901190e3e38b84e509f107e628084fb02461b34315416583f20e3c695416182ca05821d7c045075d0eee16c8630859717e42fa91c683f30fa41f08c48834705740c6419da5361b0a0b7c16f084a023438e8717033a13dc0d183bb0a96))) (q (q (ReplayFast.packedGroup 6 0xdac1b788e5128a231c4b689710c1e13c420589cb12de18e4874842f03f2438c40987b509ee215c3b188270cc625d42dd856f0bcd102e463896d115a23944b28b83128a25c4489863b11a6102a463c8c711cb12fc45548d39776065c0fc48c786d20db459c48c589922af455148ad834225a21fec3fd12f521ae1838354897f06844b4836d06de21ac26484d509b6263425f88938de213fa435c95b0a5614640d0862b0d262594383830b0c1e1b0c43087a91b3e219c42b816b05be0da41b791f110d60cdc1a5888b11260da41b7824f2436480c18ac3151f11224e1a5888b17062d6c1b4836f0576050c33392c51c0a486c31d93d3118d21ae383830b0d26183c361886b0f7e224c15d82d7252a24fa449c30b0c1e1c1c34986c310c21ea4447cd9f049e0a023b4c76909ba13644ca476992f6136c4b641a1962a06822dec573243d0c5647288f3039a2312125c639264221920d0c71709fe47145de889312ca13240d0824b062a25d445688d3036e0c1c376840b92be25ba18ac1a10992224c34c84f1067a25941b5836d06de0c54566888b0e1e16f44c1895f074a3ba44cc94050f6a18e420590ba8b7b090418ac1a109924714449836906da16f4477889b162e23ac77488170ed20c5449f8cd501463a2a2dec1a1099247145de8893067a25941b4836d111e22ec5678b171162170c9a3870f0b7a24fa447c24b0992224c4b28315127e06dc183895f12ba1bb638788650dda205a18acbbd238a0c522dec88f1d15092e0d084c9177a224c34c84f1067a25944c7896d122e2c5c4be8ee90f6a090447685c3104e1074387824b112106862648bbd112625941b5836d0e1a068448b88fb0b7616f4208897c922f25941b5836f122d23ee4b6833d06d60db49a388e992fa4ddc21088908343259438684c9177a4714449869909e20cf41b5836d06de06844568acf06a6209c9a387b51162219424788b686a70dac1b685bb0b7a104445841a1977a4714449896506d20db41a9893f111e3a2c5de869909e20cf40d08762911f009c00c8bb48ec71c341b5836f11d2209c31c863b160625ba1a9c9650e1a2ef48e288930d32009c1b4801906da0c1c1a980cd1d16223c3b1941c86a70c1c449869906a647ac3b1c7bd03431ed447d81a086a70dac1b69377060e06dc264889312ca2bfc0518cd50ec21d8c40787b91dd221941a982bf11b5224e58f899f177a25c41b5836d11264ddc20d8980912725c42108892977b0da41b68bbc963f0da41b68b1f177b13a41fd4b1fa38a009c1b4801906da2c7c4b84bbb885e4b9248bc6390c76245a4cbc36b06de18e431d8996977311b4794497f863a097413e424b849624fa48ac3c9062b009c00c836d048a033418a48db86d60dbc48a89cb12fd231e1b5836f11b6272c4634acf86d60dbc31c863b159d265e4cb89cb12392ede186859c976b09140664b839706256c249937912c92e0e2488b8312b92ebe16b91a888ef11dca0e417f836e054c0bf4bad8d221c2c3614b8386d60dbc556458f8b1e367a159c6450565292e0ad82fa948f040c65b48fb962a257c274910a91a7091c49f44319496291a1d9d2c30766424c1ee8e8e86bf23ec1af927b0be21de43e58d8107960db41b790cb08ae3caa1d9c3d517050d7e1b488d306be1dc41d9938303910ece1b483b286bf0da41af83b38a7e42aa1afc36906da424c5d6836f213a0dac844835f0766486c7c58ea50ab6405c3b685eb0be642b413b8fea876744b48948bad043a213c7e3822d042e3e2c8558e8f00aa156c1ee803b010e10c41d94bad8b2a42aa5d4c0350a7e34440e24b8387de3a7a5b5c59507aa16ca5b4c1e91f3d23a62df85bd11d22b344b54b618a7a16cc8b4885296bf1be4378868896bb156c9ca4b5b86d20dbc79890ad16ab3cfc22b90e2967f1be436b4b3d89224ffa59cc4eb07fb032c1fe495f8266257a58fce8b163309240664b1786d60db4532488b847e222a58ac4e514092c4e15581e292bf0dac1b7849d091124a61b6836f125210ec4af4b0b83ee4782581c9cb12252bfe1b6831495db21247d286bf2771222e11e888a959f22844e588b6940b0db41b78a04929702a43e0488b8482222a4a2c4e71579222e56689451296107c4454acd8baa0dac1b680e508312b0687284571e812af60ae92a69547135c26589a4953310844c74a658b9210424c4c0e52269245e48b89cb131112967828f0b094a3c1a531c6911d361c1c307880f26512966300843e949b494c0c64a4b861a2822523cacf141112e638184b91009291677d901b08ae40ea521c49d07b1290619191f8947f04c416982b70ad315a43278b56945707347ba4a23893a4652362c3090d89286e2e48d0894174d8c98149ef8a8a27ba503c6990341175e51585d714460c3459f45d7860e175a4f8c32f0505188e04b80990b55187630e86230a5d27be0218c12816302c4879448ba0b2122c78084611e21122e231846520c104de09b848a93db1c645fb48e39e3e117478c48cd919a3cf42308f48919b118c23690f691330f8c01e8376852f0a5c44c8ebc90c70f844314899852e0f847494863879e425a42ccf1b08ca42da057c087015d2146670827c909b0f8482240d981be03641e1484b807a14dc2ab81d4906b113458a481f8b924df240ecc1f0db920660998643093e122a408c2c11581) (ReplayFast.packedGroup 6 0x1e2c06b8415115d1cde0dc873710fd1d760df81bb037a3d947ab88730b2e022c3ae8ece8f0b015c1b581cd0f0a209c27f478586d60b7c29681bf005206ec0de8f971ea63d8c29f85970f0a11147c946c58d8a22e21ddc3bb00f121ce1b581bf037606f47b38f5b1f4e209c7cb859f01161d7476943bb861a0eea0ebc36b05be14b40df8029037606f47a58f571eba14fc98b8f510086075c2228f54904f0064296851b0a52148c1fb876e87770a4447b81bf077609f23c2c5f30f0a075a3f0c90f061a227a3b4c8cb061a225a03cc29100ae1da403c81cd0fc11da60df81bd05f6056c361836b121e246c3b4889e80f30a4403c87e1837e06f417d815b06d6232c46e88970ed305d42ce407985220dac0df81bd05fa1a3c17d815b00f2229444e88b9057a1b141fe87638c0e0a0a362c4cd116501e61b5807909b613544c5407985220dac0df81bd05f6086c051814f0d8a252438580788d8b06ec7bf829106d606fc0de82fb02b6086c36280a3029e06041b48737818a13ba362c0a30b3a06f40df82fb03520bf437d80570ec21e2c40780d7108e250c1d184148d8706fc0dd81bd05fa0bec37c92b48d8306ec0de81e91e9d0a4638f88f9037e0b5c6c282908d530b3c333c1bf0376480a322c1332869173e7bb81eb209d015e473823f00ad170e0dc93a080af015c473458389c60f1a02bc05704822554446841f12c1160658593d487770eec141405781ca175402b4197832e21922b4c63d11a514ae27184fe8a43482c9c3451989aa2eb2276c0cb14fd0dae0b3836a89d706fc0de832124110eee28d852d077610d226bc5cf04750b6e16d82d70c59132e23c838a897f0e2c2b49104895b11a422b90388237172c14a40418082040c08d8378892f2b74247cf3110e62cf45aa440b808e01fa1fec70b0e6e0d421e9c219031d0eb606f849f075a50ac96e43ad803206b4a1a839510321c6c0d885c90c861c0c24f80df0bce160c96e860b2812005422243a5819a011496e436f80321a94354858086db0c2c56b436b837e06f4355830286d306dc0da888886bf4e1c53f4353835a0522194caf3061a283a00ccb8306be128400c41a1a7a638120ccc63d177506463f083ac80570cec0a984ac804f191415b401980322ef41b44021885e11d40cc91708033256c013896512d21c1c1b581910a561464315836f218200ac2038d5f003200841b6895f1252255c455895d082218e42dd9322832306844b24019865200ac29585190c560dac1b6836f074a0d4c27f86f50822006420390c1089e430a00cc019004225ac0c8892c86a70d4c1d2c4eb06d300644a94353803225941b4836d0c1e0ff2194c52b0a3218ac4b2836906de009c0d090a4804f0084013402b8a561464315836906da0dbc015909121361164789402b8a561464315836d074a0dbc194402792be257421789288033008400c84a312510066015852b0a320064315896506da0dbc0138353074a0ca619490d2874b0db41b7845517710d4e1b4836d213606863078968804f006401581a10a5614643158b1712ca0da41e583cf004e183c85c432988ae3cba013c9a5074a261a00cc32915fe13b40d083c9004e006458c4329a4ba06820fcc6a1064a47d20f2c63b057e199a0d0c96315fe06840f2836b06da07e49bb841b12ad07e61e48027003213b406641e580562594295851906d20db431581e50c1e16b486e83cb217107960d083c900420dac1b6836f127610ec2778aff0312106c4c384110df6085c95e41a180562594295851903ca18ac0fc81a112d107e61e4876909ae231446041e583ca1a841b4836d07a6086438b86d883cb28140158021126a132c0f281f8862b086436d41f986d20db41b790cd213e0f5487341e580560084502893506d60dbc217893103ca49bc93b41e5864a0cc447a41a18c1e4dfa015c1a1162e25f4124802a8343263c1b5836d083623a2015c41d112100864b2833d097e22b4383840b004222d448b8945131a13440d085ad131e2c5c4be93470b8600aa0d0c40b115a008425f891712ca1c1c48088b503420cbc1b4836d20be3a2c18480c3127e22441238a98834322d44a2898d09a213c4349833d0796490440787b510c2209c362888b127e23b42df8247131d05561e7905480570904476402192ca068425f88ad08160d4c24b89450a561464315815503f200ac44580210a4207941b4836f0629055626b860f0e0e1a4c1b4836b06da0dbc31c863b132e24640aa86c1211e123c46d402b928a0b7c015852b04e607e449f8329050507e626b860f0e0e2e0c984886710ae4c4c15f891d12be07e448c449789ae1c1c5c18acf1142245449f82bf092e4c221a9c8c70ec60dac1b789cb081622b426b89650e0e1a4c25f833d128a22dc27986c3104a16ec1b5836d08220d4c45888bb0b86090444d48c78ec6259425f8945159d1b061e5922d101e21841f086c08ec7102c45684d712ca183c2958519034218ac1b4836d0ec6436485983d521f91d8e1b5836f139622b44b2860f08160f24383852b0a3206843158b8306d213bc57f818916b647c427b8309127e0d74166890503f2241a361c60f0e0e1a4c5c1885510c24b1498486c3057624fc18291a883f3135c349836906da0dbc21781f9214a434c40783d510c21b02205c965115a1c1c349852b0a320684315833d1706)) (q (ReplayFast.packedGroup 6 0x23dc44e8ed31daa38c476181b7244e0d3c3b887750f7a44a48b38767260e4d4c90a402981e202ac3778025066a0cbc0128359057608941828057043a14b401488f712161c2c1a887bb0f6e1e7c3c592cd01ae240c47e8133103211140ae912310360eb412640f181e202ac16a891083ff0094182873b069e269c0dc8249112903c601280ab06b2086437780f105ba09ec1488737037e06ec7268e3103fe396a148c1bf03763d9c7698fad03ff040441085ed03fd03c635488f88157009437781bb01e2199c159874d1eee14fc0de8f4d0b2e086472781bf1ebe015c10e92270ee21dd48949167260e09441488755049a02ac1938f750ae624223aac1bb037a3d342ec83e922d90a46012830500ae2b9444a887d064e1db4148894c8e9b009416082bd15ca0c9c4a6466781e2009410c86ef037606f407482490156199c0fa8e591eb21d347d4466781d206ec7278f770eba1d52159c667004a0acc19388f0856703c4490802504321bbc0dd890f0586393c39b8f7681e306fc0dd82b301e2244239bc53f00760094478922706620cbc193831d0ef21dd4491889f121e24343a891671b3a1edc3d4925f0e6e03a41248af90b5a247a39bc057043a221412680a90bb245b2078c02504321bbc0dd81bd01e21cdc7a68e4f1eee1d3601d874d0ebb1d443bc92268eab06ec01d81bd1e9a1d361f48af88e6f03c415e8737048a24f239bc02511060c9c44440f18e6e03a401282190dde007c0dd801701e207cc03f8d868533010c99885f081e3015c06880e901de03c4377801f0376005c3a6829900fe37223a6c01f037606f400b807f1b6d0a661f4808d00ae165c1a0803b0a7e489c8fe87710ef21dd4894875122ce4c1c98685b30d2605442df87091d321e3414c93968e6f03a400f801700fe009437781bb0432393c0778db88ddf015c0e688f90d522442362c1eb1df51b0e33389108d8308640124613a76a4ef22cecf4d03d63ef22acce4f03d639d2294c1ab0e051466186851888630d2c21845218c021562276c10f0c25126e1699414879b14e43a64375812a0dd21ddc03b26210eae385930886d707dc54b435f8a5a00a48ef848f12b101e637c82b8804b01e48e288a906be00941248245037e06f403c92091192232c46f87d50f7a1ed438b84ff0a02132427288d711ba219424e88d8804b01e438b81bd0a3600940dd8a7f01461d8407a80f906d213fc2808dc7276e0e1c04482ec86d31c5c932435f80f206f4290821a85331e4c3c881a505321bba148c5c11a05075e01a8fe882eb1f7c658407983ae01e41488249075501e60eb84ed1152259c148893d05220da403c8057043a09340eb84ed06be06f410d80a312720f240ba8d9d0b3a1ef43ab836b110e034407986c10b3e022c59d878904110d7e148893911962384464836b112d075e0ba807905220d7c1dd88cb11c2232446e849b11aa13440eb88970d8a22040dc83cf25810eee0ba807912ce0a441dd8927061224f21ddc95103760f3c1e58f830776417c0f58d5321050d7e03c83cd0522015c10e835f0a5209321afc291119606f4124835e879b05d403c829100ae08740de86c3049a086c06189390e6e238446488d5112e0f340eb47378522015c10e824d037a0d7e10d80c312720d7a1ddc3bb1bf91b0e1248529837a086c6a0938682eb01e41488057043a05d436188cb114a1b14126942b09da350400c89410a5a146c29485230ede1d72361c6c300320a4449c86c500ae0874296851b0a52148c12684ed0eaa1cdca15849b0ebb146c0dd801722561d740f493cb1c051d767cb83e11f0d1b0e3b1875d1192228c36180190522015c10e852d0a3614a40dd8523049a50ac2768d410ede3df40f48df48ec700641488057043a14b428d85290a46005c45f86c5049a13b44bb8d4122561dbc82a83e120d91d763ae86c3837a1b0c45447618492146c29185888ebb0a4402b821d049a22a400c942b0d261c2c296851b0a5206ec29184ed1a821dbc7be8df503d2237444088d5283a13443de87b524811d566a0876e8e6f25dc184892a8d8b06f4361c0c30435126e470830911910eee0dd928e82eb259c148807902d624e40ba83bb119623240eb84dd075623521ddc35f0757015c10e81bd2696086a1afc51b0376148c0de835f043603e42c493b882eb0a440b5893902ea24946ce87bd0f6a0eac92e88471266138c124835e8757136c497417585220dac1dd81750756136c4a343ab91960eac92e4175837a05d21ddc29104920da21d5c1510f821d84407922d12921d943aa816b00ae06ec271824911124e1c06880f303d239421b5c7210d8a075e3858151037a05d41d540798522015c0df81bd06d60bf417d86c30d1e1bc40a7815b00f2253c4708923134622fc15e81b7039a075c1dd86c509550eee40988170f3e1efc96683572742267438789a907b2126c4d541d780ae01e447086c312460734148894f057a06fc0de82fb02b622fc0a782fd0de20b7c10d80a30776242c3628873037e0b7c39b876303ad1cde29f91c1225220e41dc46c5899213fa1ddc1b7037606f41a78f4f1f061ef48e0853f0ece44a43f5818080f306fc0de82fb02b60bf437886c30522015c03c87690fc207341dd88a5057a29fc3c281bf037a0bf437d82fb02b60a44452870b07460dac0d486c50eba015c39b83570f6e) (q (ReplayFast.packedGroup 6 0x2d60fb80b4878f02740b083c692434f1c7c7491f879244aa48ecf77204e40cc48dc59f0116101c8938c44839b07345824659a682196248cc3c9264d245e5bd8a53150d109e2038afb1846109a48ad339274920460ef81dd0a2647423efc7df15ca0b0c408491394de2a1415f8aa49223157c328490f8c92491a486c40309c616a2370c46d0dc1242e0d781449213481c967466b8e1a19aa483c8df1e851a961a2870319ea1a922d5c6f90b550eb61d686848b5716ac32446ab8d5648d2181c15f0366042c18149058bfa477a481ceb10cba3ad2480c067073d1fa688381dc8da318ec3f446cb8d961b42262c4c5087d23fe033839a919f004446748fd859e491a47dd1cd13b523e6234882691ef209c23691fa8d4b1a9401448d98a3a2362058d2c9016123d622b846d1d5d23ce2fe88f1821a477a477ce391c92115471f46d18da21c0a476ce710cb639d2475d37b1e5923a671c8e4707aa38f2473c8e708d211ac80f48e7a03211b482648e588ce3be2470c46d08d6429a46fc46308ca117c85948dd9df2413422c90388c93193432480288b4b169438148db919a42aa46cc5250ca119c633886770e05235646a88d9210a197c83d48d98cba198483e48d798e620ca46ad011201a196c80448d38b6a3a2a467c51303c5232e2b58b12917b22f4741452f83c614bc05581b2919306a40c748c78df21bc434348c5830a06ca078c3ad01e1075629b81d49183013c2ab9350917f04fc0d948bd8cba3a1a45dc0f5036506760a98691033922e602c92d0916f14e429f8ebc916b015c0a448b3938e277c15f89cc916305ec35f8a10824300e48dc8751024122be2a1911e915b05e429f928091571ccc90648a99fba1252452c53f0a863d22057c03b015d228e2ca87d691432d1420f8b4c913f18ec3ce489d85de0bcc10d489ba4d609ba3f2d1050fca157c2c548978bc64d6a25ec4bd0a5122563f2887d0b16157c37348918d7e1412446c1cd0e160af453a835685f30be4109488b8b2a0d9429d85eb22a645ba444c69f02d10dbe1a2836f0e05221e0438788910b058c441c15f0059140e88e8502910302741e2425982ba096243fc13502291e760e682c10f3921f61a38131036521ee346938e81bb03740d948798856502227ec71709d213f2439c4db0fa90c5e18b8bae86e715141b948698352460488785cd082d219e6ab821a908f15147ce4689a40619fe8ee84428c871c341608573254a19fc332449f8c86127c3444827904e211c79b84671e29211e22784511e3d209e7998f428fd7026c0d947e18a7e070a3efca5715ca0afc52d47d58e0e4c123e0c1510d2606723cac56117f10ec628483b08f2717748b6478d8f2a30b23c4d22700761e522c4c51f0a2e16223b6c55b0ed917ce3b9911d2689096e2f9825a8f0b08b410d476f87f24c622a0c541198d1da628f862e8ecb00d496591890eb91d8e1f792508ec3512c41b475d806a013c0f480748eab0a245ae447188e220c2313c62714791b86370914c8e9b0b0c58d4747856e0ae41678270873b1b741bf80110a260e7239bc4e509fd189e9c08a26804321a43da88671002008230fc6270c3e00a2377cb591ad91aa6139826f04f21a3208fc4d5023d199e00b88d68c7f005c467461d836a13744a5448180ae051a033c0671a09037e06f918f23561204209460d82ce1aac18e9332863f14bc0c64079863e09740558078864347b40c5421181c600b205fc3210422288401440b7816e02fc02b411f82a645c4946929480030004004811e8c170904985457f8d3e1b5a2bec6fd0dea1a1a281c57f0a0615f2019c03300e915962b2942e832f065c0cc401980321872304c01914a1096600c8258875f00641d745c18032182a0b0c01902c1003e00c800e8a5f0064939452d80324e7a1d6c0190c7d0b9e00c93d08567006490242a3803249d2150c01919c90a4600c8cdc84a30064969420180324b520ffc01925ad04e600c924881e300648cb40d7803245ea055c0190271015e00c9114805b00640164029803214ba00bc0ab002e009413d88f8802f03c4143802501560d6415d82190dde0c140df81bb037a00a416e8331002e3da472d8fad19663d7476a803f244e040429f85970ee21de43ba91292372459c983811904a20b9c0bc8057129a0ff44d5405780ae18ec06b8879129e1db438385c12659035e012830500ae0d04387835107fa1edca0685b0802f03c414380ab004a0d6401482dd063a0cbc19882bb0dde0c1402b8291002e251c4c88993125e21ec459870f06a218ec30686090d261eec3db82a10f3e1e2c3d481010546497c0cf8201045217043a391b92649005e148802501560d64078828700520b7418e832f06620aec377845908d6005c3078966802f015c28d81bb002e25344d588bd126e07fc0a887bb0f7a1edc3cf87b50f164b348b880d7133626844c2849d05650a4601280ab06b203c4143802905ba0cbc15d82190dde06ec0de8ed31c623b0c2cb92270ee21dd48949167260e4d4c14883ad129a22f498a81fe875b183c1f491fc852300941828947132222cc387931506a100a6078802501560d6415d86ef060a146c0dd801700520a4416c88f711fe22740db834f0f761e7c9668903093e446c90b92208567338c8959216852300a401280ab06b20aec10c86ef05b2009418281bb037a) (ReplayFast.packedGroup 6 0x2f4e818865b20692f3e4dc8a89083e2a425e6ca95248a2a3a4c8c95713212f2e39092388e471c8c1ae4bc992564412325c1331ada192c0f14bc3882e2ef62b089009317262c56845c18b8220125ddcd8903ee39d25dccc95202d12f625e81b2975f105c071923696df2dbc7778465203d2c866b0802892bb25745904b5f8baa2eba32acb5f0ca92ed607789b8975f039411d45658e0615943284b8383e6079c6e24b6f88c2118c77f45419df6406c82885411fbd19fe33f931e96d3042c139461b85e605a230ad2670919141e30d85070c2923b64768e7896cf079c6cd4489a20e48da243d1472222121c244856b24cd2ca66f486bb1bd92b560858270944b1a348a24677854210422ebc77d0bae28942b98676945b0f8c82f4677945a2ca41858b6e86530ca456a46718cee17dc338445b88b6237a5b2cf8b03d642a2592cb7d16860c345174a1f969e15cc5a645538aa6287c5928b6695ff2bfc1cf46ab8d56085417f4b61952a0c344fd4b5ba5d62b9a5aacae115ce2b4456f8a0d023f10bc08f4b3d968e2e4c1868a32921b24341ff4a258efa175c2b98a249677420c58cd06b0afe3a0a589cf8916262c62189c28f0625154e2a98a1e86270c4c85883e91d212ce62f3916526d12c7e58f90ed089a3d1a58fc44b08ca3cd258dc44b08ca3b2a58cd3f11f112c5e15985e6962b07ac7d64b13a7e65002585c1eb20fd207e40f85e68ce31ab43384b0383d63e3a49fc3e3127d28b65128a2c960329c40e44affa35a159256bc09f226d2b3e0d3818a934b182c10d48f9830e06ca2e6c4130856173466f46c98d923582342c6ff0dee1a1247bc34702164ac22d5c6fd0b55042e08589a4904f23dc413846b11f12b3638e87170c5923ae1f78e5691d323a447583dd07de3c4a563c5a5077d2af66b985250fe512f625e89969263043c085893104d92a965728a5d0ae62b8a542c5a50789296e8ed8a8514b5299e5338d8095474d642fb45a58b42169254cc3f3222d041e29c8106952f1ca45ab85d12355168e2d385a30ce129c60218a70950b476c67c846921f529fe9b484b5896a1c0a53dc2f3265e09ca53cc64d247529d68548f3b08da43d2538c03b007e38e2537c15b133916a62d4930a94db027c17f930a94cf456c61445a985fe16a22c1c5830805298e5408aa1061a27fa524c30d164528a664a88de943f287c52483091451297e5438b7b0ae62de252dd0b708d642ba52bd1ad12ad294e83e8f0908d641e21b7c71b06dd190e31e86428f2714cc3c9474782621d1a010c4cd0041010622b8040805706dc0154a1187de2842007c025001d238623288e094a314fc2db41e58e1e0792354c5fb0d51182631f86089443012492b49458bf6331206ec34901b91cde38b87368c07180c4a24a13895e0fcc28a83c50046145c22249578396255a279c4f3254111de0da8476805713c40154a118b2e2d82501c4cf14c5241e08892aa854706fc15148d38792234a471c3e1079640ca22dc45b120d237e50188df11c5283e8fb88b49407429c856846b1e2d269e5018eef089a40521efc3df134d160e2c183fe8e9b1d3458082c116c928161679104920f11844834a038892118c77a44ed850213b4142427f859e09fa484c9090b15280652f898b15a523e622988f921490f7e1ef83e5203927e61df83c10a3a27de00d917893eb123c54549cb8c0a4aa489e49ab953e29b454049a9a01e0f8480049a7a0960f8480c49a5821e06ca2bdc57b24da45ba4d1c9fb152a0c3453e499f945a0b04509477d8efa267a4d0ca7114ce0afc53c479d8c761c1c3ce477d8efa0c341838a7a933f280c4fb89f886db0db45634265a61609948f74887860e2cd22bfc3dd110d14b62bf816887af14b48fa43d587ae363c1ea8d9687af0fbc1eb8e14933b026c10947dd8c721f7247bd1fb11ee484c413499b865e0b724ccca0d15a20c345734997821a20124cac52d23251b6638a86d8932702741e0497b92f605224c8d10722f117e62fc8282931f0f3c701498d836e0d5a4c5c2c315c9261e92686d8930b4f840fb8b68930718e4387835110b61f724c0cc951be125f60f981e71b7525ee33c828492ef25dc0fa81f31bf525de80681f71bbd25264a481f503ce3e024bac46d08b2415a4b8cda303d23b1a4b7c70f06a125b61f083e91cf525ae0af825092d321f48f9920292cf39c41f4904492c708940f3896292cb21f404e8250910b0d144424963844a07a460a4961a31a37823c6c03b0f19257e94f81c8816f051405b939a92bb07cc0f38dc292b74b6422186aa92b3072c0ef8957844a479a4aac00d07c602224a7cd0f129d0ff630783fc92a71a441fe49518aca24024a7cb59259e0e62377c6ef101125360fb81e91f29065e5398a69151e2a340cb8a8a9297417478690850a823f924a4cf6b03d64032442c885117d13060b084c0928f110c247494585ee043c1394943868e02ac01681b3021e0ae2440c16111012506139827c927f0f2c75148dd88d6237249ec25d11f9073654381cd156924ee7b681eb203524e60f38faa926f0f7c1f18e72926b3d440f58fc89267172c9fd4931868a06ca00cc02500321b5a497ca0113ea0afc4fc492d8dee1c042f348c18a722302495c6f317e924a61fa9174924f0f3c7514925a5fe1a1a05ac539006a02d2460c1f11181248e289851f0c55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4e04d8a7a8a5f0fa43c9423780c208da18dc31b13d913ce0dd852e89d70b644bd419d89aa067205fc4eb017d0cfe19f84f280331c4c00c40b1857602c2405c80b02893226287845503de3e220becaeb02fa05ec71a4c099c863aec22c8ea895d73bb480581791ccd2b5e56b8b5e95a711540fb8e0490133024702410da71e10fc222880904660432565caeb15a60c245654c85a4764412640d1791b8d2f4e5e9902c98fb1dac1b688d515c931de79783d11c91307602381cf1c3607ac6e0494d808e30744a681ce98eb10445f7c6f509fd2d0600a8b409757107c5d54be997de10bc5f44c7383621c0420a4c69882a104c2e8839e98cb01742054bd18352220420940e3a26e2d640714a31935e28e44f9c41f146127964f28421083a2f424f2c9f308362792630c44d08ca41da342cecd1f4646f47cc4237846e0772324c64905b910661a3868505b90f6e1ed8418897b11f423d84bc98bb0b3c16a862c878f06a420b83c698b3084420b4c55868a09aa628cb8f0ae62e4247fc63f186e0eba40dc81b11fd313601a806e84d313dc55140ab84d202aa624c43f091d311e17d8626875b1c741d6448b89162b7225ac4f7096931165ad944123e130ee05d80c7005930d605d80c7090130ce0fb925097932a8c3174a4995922b441838a0c8c93192455540e38826104407193c4929f441c154930286530ca41b68bc9104d02ae3b580aa910f06a40c542f7868e0e644a794311a1e0e6c28f806305ed189e313888714920b7c185862695e32d345d2830d14712bbe71681e91f5528260fb81eb1b9510c60f58d9a86db10c41b68a0883af040c1b381d684230384108415fa412474c0af8944958b042c35b4aaba7120b724a8ca3b092628d244fca6115de2aac578889f15891e1e290878712a230be25993a2985b0b542c64c2b95c6270c2108ad8984f309c17093b51ba1309e6ed81e91ec1308e6de81eb1c15075e04281d6913f1c3444f4c1f96fe107c4eb45538aa613ba4f5cb8f16e610844eb49b193a227ac18689b08aa71a342a94c1d9c2607a47c94c158cb64efa609d09707a23a4a604cc6f1f110bde0d982f715a902ae05582b894b31a7c52c42218442150c29c90b6980327845d2841f17112ff64f084211749295e52b917891272e4c51984d517190bf644982fc910f221c5a84a0b941609325f6c23b04992cde5d98b5306122cda5e4c68d271e0bf417d86012551095612a8bc897c7383c0f48f909793077c3f4860312ad044608893f892633d740f58fd884df24c41374a19a57244445af481990322d5a505cb5f2222262243dc87b263d17e69c785f9088926ee12e893d0df20bf24d5c1cb044a0614883899f830a282a4c3c9bb0b6522260ef89570d42072c11281df03ba1fa44ab801b003a22223f5d1b11c1a0fc46c643218fd60c82330cdc714b911569fb92111e6a115478d45278b2a2faa0eac1d5094205320eac63f0a4e19841238bc303aa2f243ef492f8e2a261a1a6c34d15c907562938dc70cc218fc3f5852703a923be47788f591ea3a3474b415587c2055215ec2bd125d1d363a689aa8f0f06a40d889508cc3149c5e486608e47242c5874661848e2c3c3308be30e46149c9cc8786857b267c16182bd14312f8e5f6824717c52fb6293814d0922091c6e3814b151a2a4c54a89fb14fa4dac54546618a4e371a32fc65f0cc23afa391c2190e4526a654a8a03151d1c8e4d4872317c750545874b61944e2d2c5a48a0316a126a62938dc718261c8c5f1809516722a1c53e871516c226a25f1c8e3150d1b2636486ea97871fac5e140d781ae1b5a5e1c32f0641242e32491048da329f45498a69152a27ec3688a8a8a4f149c1238be3121650543ef913b15b1242e10b8be3288a091c293814b0bc61764485941517861f7c8ba88e318012f8e2f284ff02962f8a5f3d44105c92f8e2f285e3121650540a2812d17fa2f8c36385f717cd149e63f920b0742091c94285d91812304c5f6898b0a4d2fb6905821513162fb25e1d1ed249e2f0a609c63f017a03241734c098bca482c63f83a1288a13fc271814b1812303410d831d0d5a2f9e485941517cd303610a8284981331fc90583a126352ff62f285e3050a0a049358bfd04e51fae06380bb05cd025e04b87ea980b493c11d479b87320e6c28e879a934b0cdc4d24527a882149a5f6d13b17da268c5ea4c01992a378480e89611f6a473c5d44bff88f612e25fec91105e246da4e0c59717d526de1f78e08935b36b42368e2291cf26dc4d6830d138123964738eef11ca3bfa58bc0990789075612485d9227607544dc49bba2d20dda3c3c5d913764db429c8bfd0f0e07124ddc2490bb207544dd484b8c7e1c5458b41d597fe07540778de1109636e20eacd891cd200dc0ea8e4e97ff37ac0778e7497fb1de43b987cb223a15e42ab8f6d1132393a508c099036507562ab8e7503aa39a2293d0531f82407c6f78a111cf10c06293903c80d748cc17e8263060200b40d381a900d52fde80d81f71bc12fd61208b58826f09cc98f8136819b4d8c0664b5596aa2b725f9cfb3200a3dac48d900297db32544b04beb8a7e34440e44be7922246da5f2c5fd087d2f8e2fb83a08c2b35b430a4bdd80220e7a4c5c98b14b922a629f88a903892f6e9fa816e97b34a7c0e248e391c6404c80e4bd7a4a2405a5ead2512001) (ReplayFast.packedGroup 6 0x13245458167065229cc5498a7d151a2a3c0db86ec82cf059c0df84591e8a1e2472241679d7e49f47ec40f5818a037605593a881b707d40f98e0a81571284055409b813614a42d382f881b30e6c1cc8011284102ae05580d9076a05040a18491048a037405180f50172085c10c82f7093a036c0ff82cf04ee059c21585cd17dd059e0a78089049216341c582690992099416484ef02ce189a134c2490b1a059417e825784ae1b42132c2e3197507fe04482490b1a0b743168769159a059439b85cd07160e7c00e816924120a9c5428a5d10922b640afc863079e0f840fb8e0281b712740a080dd01b20bdc0a78219004a02ac1da80a30112085c0608245047e09242c68143092207fc167827702be248c1cc81df01b61b4417d82578c4e4ee20afc2770492163435781650e2e057c26488890592285c30988490666165c61383e1008644620ffc14f0492163416e862d159a05945e484c90d8e2c9c29482ab054e0b249048a4881bb091412480ab01b20ed43038143057612448c780dd043616d4745866881bb09ec12b81650c5903660a180c5047e463c055824901b2086c9059231121a4cfc31689230a9609943158269080103661228143018a08fc8c780ab049209ec12b82dd0c5a0d1c54b91be815707fc24e8245015609242c68141028603a417b918f01f60374131821b0b6a0bd459d80d911a62c9217ac7170dae169c350863284c7050c0a082f701f6092424e82450b1a0aec18280d9052e2dcc5bd8b4313062dd206cc6dd06fe207400a85150a2e03648ef81bfa19e3aac0e890ea81bb09240ff8a5f093a09140a080ab01ba050c8c780fb07da4cfc131821b11a60dfc40e8515037e18cc29791e305ea0dae38b86d6837f09242c680e9037e110c1b54263828603ec124933f093a05040ff8a5f0a72314412280ab01ba12441318aa5059e1fa429683131d1613bc25788088a5b09242c686dd06fe005428a851723be0364368858107a22532131c24906622a920ffc52d060a00941248143018a4cfc24e814107da03ec905918f048a02ac06e858d01d2440c10d890d0a5e266431389a3059e0a0c13187e9088607fc2c08849193e307402880710e561dcc913452f8492163455282cf0fd2268c57885dd109114b61248143018a4cfc24e81412416463c12280ab01ba1634248852d043606fc2218a7b154a0b3c3f48b6c8a5b03140a18249267e12740a0920b0792091405580dd0b1a124407482150a5a14bc16787e90c0622dc6ca873f1cb1180e36888490c26154e04287888a5f0aec19b8b5509c6256a296c2150492050c062933f24160f2412280ab0a5a050c881814101ba09242c68491059e1fa429785810da114be124858d01d21b444248613108214ba296c24915490ca64fd8a3b0ae628e217bc0a324a6022445d41bf8492163414185a90a5902ae11f8ccd035206ac4a5810b037e09242c6814301d202ac16782d704ea1c4c301821b10f6494c09c804d17e6314453d82f702ca2cf217bc4f70dae154a055c94b139633340d481ab021606fc0a782490b1a05040a18245196a0b7415382f7231e028c05c80c124a604e410b8219128615341cb8329099213dc37380d7054202ac1b682c8865309242c68165104e0ca46288a7a85ef252c12282dd054e32d466681a9049205040a1849d246202e40609253042e08644a1879b05ee13dc38b8cd10652416a4a5cccd19aa494c124858d048a085c10c8283154a252c5249209133133560d4814301f533462c68a5f14b62dca666c1a90286031407d4bf384422b4c5f94cc98a1e079c7c44ab1951a2a3c5498ab113f531466288a8a998f0924905816507e233167458a5e997b0a449434cbb8c4232ea46bc5330bba235c79242c9a77229f44fd82c9152132ee36386cd0ac932de36686c70a512fce39a8e0491c7238c5f94cb38a8a462a44fc89f15c9328e2a58ce086d7418c6fb836b20e9250e06d894296db4ee43684af78bba417a558ca0315292abe80c84ad1df12a8e0e58225282a47b4a23457f9cea413c2bf90308ed3144c3b4452d849203a4651431b863614b254bc6cf154649c24a1d35d128525a61699203220a1bcc2ff896906b922065ab8a970a3a148c44048759ba24704701481b81ee21f2370caf7155e2ccc43a8b308c37406c828903b0c363bea360c1e71f19186e08186e087e312dc4c9423b871608ec5af8b6c87db48c48be881a87d70fb47498ebd07d63ada1f6c3f1216a0fb487c43f187e20fbc857425f84be2592308c34710fa042c30d426d9df639d4558904e831f1b0409c4157a57e09b40c781ab02ae4f9c56a426d84ea060c43e826c8a6b14d4308461b8136186a656d1930b1929ee53d90848c23196c3084ca9879e32c2651caa5167502861f982150141327e86390bd237a3c8a5e6ca89152227ec5e68a8692d7437c87a91bd1e75058e0b1896a992704c40a348d982b2443c46c8a84945b06b408a821092db25b45164c8f87c2365a4c7c98f1c1928b65168e8498ab3d141f78e4498273b4c1f78e3097bf383470183dd1b19226e30791769107315444d476b88a6405217dc2fb0ed6220a5eacda303ee3c32585cb0b1efd29ee78691bd20e927b683e907108b23c22428c851050924fe49f8c1292f725dc5ea43a98e860ea247fcbc713d2107c5ef445b8922116a3c9cc9b11fd)) (q (ReplayFast.packedGroup 6 0x2edc5d3403d88fa23c2007c55703b5003600781ab002e0034061818a801b003c0d7807b028e05241a38343002e05ac074832f05ba01f497f867b0112003469c803d12aa087a03ec00f035e05240a38343002e05ac074841925f200340448955007a32cc10f407b816e03e400b9419016e4a44007814304924de4060400f816e03e405b807d00f6005c007832f016e01ec00b807d001e03ec04183852522146c100831f01ee22fc05088b4810702dc07b807b002e01f4007833501064de43164083816e005c04180b700fa01ec00b813f117e23e41008259104e199a07dc0b7002e04f407b81b30c7e080205bc0b7002e058489982d90186005c07d8111110d02de31f80b682c3005c061939b028a005ca0c80fb247e128400b80fb2462062c91f8249154a098a088c3591335031637a86fb0dad02de05b801681734be4011c00d12aa325200bc01700461bdc28040238046005c12481230b19024e3728664804708fc0628017031e01f404980b902220e1497f85170a3622d4011914325c5044600b818f00fa024c05c8249048a044431f88b5004605248a1813325de2c3c99e8161134e080a0b0ca8b156e31445158b088223063c04980b900f6044209cc2b114f2491a088c245002e09240a49143025a04cc587835f02720a04221894718a24db430d40b98172031600b8122817309140498017031e01f405c811101f218fc06288b48223005c2a8862c818b005c0a48131026604b40d3806d0492031494883850a2e09bc2a884fb014231f2062c7df018a09ac4a3820f23a607fa062caa50a8102e607b818e8127063c0499291018a0e1428a823f048a144c91d854b0a36145c09e82bb00da005c12480b905b20b3c07b81b3197a0a440b1899d04360c1419881ff0a0213ec38286f30992471c088936f01be2c7c4a8835104da1eec3de87b70f3e1d9c3da878b02fe1b842268a0682231b444b581eb0d0902e612280170246063c0499291018a08fc1c2851b0a2a005c16e80b902c626740b3821a8173206c0c74093831e03e405c82d7059e0b6411f818f00fa01ec0368017012618fc0b081630222094410d81a9037d094600b823f05b20b3c16b81110aa213ec277890d04350446124827b066207fc247811124563a2c2778a2883ff2a2c5a38ab7146631445c98b09036e223205cc245017106fe9c29448817306fc012823f031e005c05c809302c6292410d848b0b46267205cc18f047e09240df8025027a005c16e80f703660a440b180b9274629242a88c5d2882123c6289084837f091400b8123037d024e0c7813d012506fe0c78017037e18fc0b18166837f063c40d82dc831f005c0a3812d025e063c9cd41678aa20cda07ac6a106d5037e5468493152503766eb8907155902e68a389cb0ddd02ae1ea8bde802f02ac07a8017035e06fc05c824901f21284060c58d02ce33dc6218a5e817300341128345068603a48be821912c6151439f8c1718620f844fe4017894208fc00b80f9002e02ac06080b9043200941734017893a02ac12280f504be0374948813f00fa01ec124858d01ee005c0d9888505224e8c06f899304ca07fc587825109de09a427f89230de63212128c0ab027e0a5412480f5093a01ec03e80df1326099412292910b1a05941288cc7196e24fc3268a01247618a415886110b550996948858d221a2dcc52f8a4481bf220406f88790b422f4212fc0f501560914248825f0da202ac07a825f048a12749d4807b00fa04fc07b81b31102092414382950d862214148877d08562f3212fc49d275201ec03e813f01ee06cc4409291049216340b285cd07e2331c49f8a8684a309242c68cc508a906fe948814481eb02ac062823f01ea1bfc37b917d037e097c128800d19e219e411281e718e20cac67d425f847e03d40df80ab0492163467841bf894206fa128d2f9124906fe11f80f5068e0d0c248920b0da1059e1a38343161d03d62508245018a02ac124858d01ea01ec03e813f01ee22fc24e920b02ce005c44282912746099412881bf08aa2914491923b0c4e2c3c1719105169e28ec5d18ba715722e645cf8635059106fe03e807b01ee005c442849d0492163412280ab01d24bfc1c285130a2a145c91d899d04360c1419b828109da097c882857f037e18d41718b4f14762fa45d38ab917322e7c164c5bf05910b8e1618b6085930cec388932284a3482c132807d00f603dc00b88850492163412280ab0652287c2eb825104d2181c491923b05922c3c47b896524550b260db834f0f72211413684cf175a5092136cb9f0ae62e72134c827191213dc52b425180fa01ec07b8017110a091406283c9015603a497f83850a26145c91d8949066e13b447b8251010207d43c6855884cb09242c68245018a02ac62881ff1df640ec081826c83ff2e441618b4682cf482c24e80f501ee04fc03e807b049209140b3808d04ca07fc21a888505221df455841ff893a03dc45f82490b1a07fc22a8c2f14b507fe07b82450c7e0924194849d027e01f403d888505221df40ff42658cce2a7c5408a5513fe2a6c54e8a631542221438681b70b7e18e48f292ed14ed07fe54989a91519059e905849d01ea03dc45f813f00fa01ec124858d048a03141e480ab01d24bfc1c285310a2a145c28d88f1110a0a443be899d04360cdc14084ed0216097c12884010102) (ReplayFast.packedGroup 6 0x7dc6da42e186220ec47a3840b00ba3b5402f8f2705c201342ec8f4903d614e43e4882f106e20cc3e7877b22ce208c898916f0b6610147248f2f0b2224a2205c40b1e4e0f54170440b84920c44212840b1e3d109692883b11e8e07ac5fa8ed4862310941888f1e884b0f24948431184920dc41708f2707c6392402293d885c33c7c02183b11e8e14e42ec82e1020e4d12170c3b11e8e07d477f814307b1035604a863f008a1e4c02b88c4815702ac12080d481573d24213856303be0a940198287246e007405581bb076236d464885e30bca46dc01a853f03921dc43bc87970f960c448d08f371e3e15242e040d5992208d41168ee5084a0b7c06a803305c23c447a4821d076236d410c91cb1c9110967a48425084f158c61681de884b0ec46da821d045a3b942cb8035114a0814894926281ab0a9406a8bfb003a1adc34085e5240110663f3842288030f943b78f4287db017403f43d5808e01fa1e3c5390bba0fa489c87d687634be478f83b1078d0f4610b8ee4878f4be464a8f1e87630f847a443918bba3d221bdced503e2155c7a4876122a101960e582251936018403288c486e706a48878c6886db311456e435f949e04621a8d12d0f9e014420383b1072108ee1c58b5f283e08ea1a4c91d1f7d0d0e1a48343066b00341264333801a03ea195c63f18690ca631f8323148247dc0638056863f003418f815b068a290406391a2863f128431f8c3514810c1e85190b908b23c7217ec1f512750bee01d8af885f307ac093424b867a092a103c007009a081c10e917885eb0034222843f01f64b72171c6f90de6255c05542d38bd6185a164ca2f16560c1c5a142958e1e0b0c907427f867a133c125c69909e2092a131c1f70ff60f32122c58d240e075206bc2cf23d100ce019803f1dd500ce06b8f6900663ff42ab81eb0a723ffc2ee8c52815b00349ec403381ae3da47758033015a377400692f91fde151423184251fee050c3ca8fe105023fc40f3911f0ab601544e1877124a210749a740ad81ae3da40f4804f04fe0f2405682631fdd02b613f83c901ae3da402781e91dd60a547f980ad1ff20fe41228e64815b3bac13f82951fe60f2406b8f69009e07a401f94331cca03bc0438179015a1d2c3958c4c852b0f2406b8f6903d20fd4164427f852a035c7b4804f03d2098c1f08ffe84c7151465340339dd6035c7b480331fe6098c6ee81e9009e09fc7f7854905a60e0c73280ef07a202ba169c5491fe60b4c6338e6485a70f2406b8f69009e07a4122c0ef015d00ce019824507920b4c6ee800d09c24f647f7804506e639943e6877b244e3ffa169c24507923bac06b8f6903d209fc7f7854922020b261f98e651ffe3fe407788ac848b09146ee827f052b4c9c7f7427f81ae1d947b442459aa60912057c03f015e1d2c395806e84c74be4122d27b1fdd00ce93d8fef048a3fc497c8ddd01ae3da402a8eeb00661cac3b982630a7e3ffa131d11f1dd5091606b8f6903d24be46ee40d781ae09147fe82411ffe098c1048cd91fdd098e7ff82631bba00d429f8c6a848b098c6ee81f7006a035c1168fb1043a090411e87830ee23ffc89485970592081473282191fce177454183090489098e7ff80d7047e01741168fb1043a01fc63280451fde39941f78d8122aa35f20dfc53903ee17cc3c140d781ae3ff429c8eeb007e07245ac8ff101ae3ff41318ddd037648ec28992ef0a3a243c0a18ff7001a0b4c12685d91dd600fc7ff81310aaa14e43b887790eea1dcc89487cf23721d443e59167223a15d413f800700120a547328219042e3f9c7d881190b2e06fc18585b0852b0fa4059916d1fce08547d8427f96b23fc497793fb00ba15540dd8ce907220e4c20284931f8a3fbc02384071fe60f1c508894e84c714e40fb932a81af035c1718e650ac6077c10c827e81af158c0ef92190b1a48f46ee85e30bca17640dd8563246e01341718e651ffe14fc01a8219048e085c7f38fb10b2e0a547f7854901ae058c0f98fe101561a94131836c85c748f46ee82e307d23ffa171cfff0a7e0bd491b82e3009a3f840f982f781de1cd217acfff043a08b48e58fb085c700347ff853f05ea0b8c1ac8215049a3ec42ec8c3f22d90b8e051821b16b23fc491b801d002200347ff81bb05ee09342ec82e30b5203bc2138ff285ef158c16981de85eb48dc00e801116b2158c0ef81bb010e02147f98fb1042a16a417182d304990b8e2f18c588593087411682c880ff003403f407381de46743a08072859335f47d842958a7a0f844c3400588c617c48a08004852348343eb87730a1234d2137c09d117d09b62a3867904ca0e82061c0c3133d09ae10b8bec84d31bcc59f42658d9a1b1c2fb8b2084c7032c063912a84bf1c3c3324259837203ca128d2c71891091629f8bd8843f0dfc36e851317b9083e4e98b7522ee2dea104c5490be9080e01e81b2833719f46ad4181a61a49b42db40eb833603ac0c0420182a6461a0ffc8a11399076e20285b51f7506fe2cb8208835f163c6ce41ab85120dea0c7c8eb1f41059e38182a72885058e01a92da82c32de44e98111883e2dc207dc015003a01fa073c05901cd03de51e8083145d03060d48a2c816f27544e489cd13c223ec4e940ab8556077a050ca9515161334547408983ee02aa041c4dd09a228da03ec3f90db501ee51d8b4f173e))) (q (q (ReplayFast.packedGroup 6 0x11de0f58c651d8d119e21592911e0110de233803688570a64787440987c2494219fc54926a9029e2038f02810f3b1c78185111db1014e11a92368057482c5c9802b048200ac92e84e3171a00ac0438053014e497426487210bb24de4006808d07920cfc2f385bb13ae06d45a38b910e0e1a441868d9d24b21ef43db87b90f6a2094422922f095218dc4458518867f029c043802b07b21274248937924165064006856f067e27a44f389bd13a226c49d3433fa6f22e4401583d9093a0cfc31c8b8a867f029c0da856f010e00ac1ec849115160a545a340ff8b9210ac53240a7a83228ca043c2470057021c11e802a810f5064519920b1726021c6ce8b46810f00ac1e480a7171e021c6718b8c814f1ee442287bd0f6a1edc9bc800d011a054c34884d5245a12a41d1913711fe1c1c0438b63178a0cec186851908124acc41286371115021e0068c1e805700ac30d405386760d04559402ba6f2482ca0c800d17262adc5198b91171e03442df81b50e0e307c20f8ce311262e340a98691067e2d1c0158b3d23d62edc21b84770f7a1edc05380ff0f6a1e2c916877f00a6021a19fd37917221c1c5118b8b067e2c24941832715b9186e00689d68a0f00ec29f818086870c9407a42f7901249ea169ca25043508961e68777105a197423586bb0a0d06c63bb882d05a5008e0118342817302943934023804624b2057c5430751008e05c861b004618bc0578c07186218cc1f981d1184102be317802306ca02bc30d80230a921c040d88415044a1964625422583621c0420a80af0c36313c11281e909f102be057853f044a07a402782f6815f186c0118c63123208940f4804f0c5e008c077863307e632340578d4a8c674c9c011462f8dee13fa315c0ef03d90d961f99326810f0d94043872c8c3750cc0114617801a09aa28dc3f30a350e962cb83a48913328424441678096511437f86f90dfa1bcc31f82dd02ce21f43278be510fe13c4308ce8b15b1180e36386cd12ad17ce3628ec48baf1c444c645d19d92050c0f48da48b9b084420945c18ae62a522dbc97523e116ce0dc863b052916c6290848e8b5700349ec89072345169e46f88e108b611a487845a394a6119422f90808b4300341ec81608b37050c2804599937210745444393872611bc66d407181de00c43a287530b3201c22c7c3630ed915fe1f98a6c8aef1794340858485530aa43f44545a55a1e3a114c5bf0451024e36f80928a834de457245358a3e09840f1452f808e0fb2285c65b0a6a142c2bb452d870a144c5fc4529905a21b2219c3e909160f241f28eb708663aac28dca132256004c00a8abc88670f2421983b51d7d13ce29f81c88867391401f83e51d6e14fc1e4843308b2128c41087790eee46e4416914b18164eea278c09904220f0a1d4c03f115e4bdc1d4877889a3012448f401782664d8c00b448b8792218c929848a88671fe4219448b87d2249a1a2c53d16d50806267820086070d1418140dd893a037223ec5490cb1109638b8424868f0184351410f821e1c4a035c02500d504361a3810c889b2ffc48244358d9e1b221d2c53d130d005e00b83a4885715845ed4427884210745c244258d3e4e3220cc33106d1102e3868709174d10066048401006e114c757440188a211ac71f43ff88a236aa0bec17d15d639cc0bb8ef887cf17745d4402b971a2e4c5a3802b14650e5e9bc83958ba210441cb8513070a0e541e8cc7b07fd0e5628985d1235610441cb8385072a15842b68c73226e147c1a883d107ce3a2c12691950e4a124407d8a5f147e24143178455113d0f9e2e88411072e31ea1e8c5d1082215841cb839506a246ac89b824d078f0b5c1d8c32723510d46390881e8157465412640379e9200dc14c8f1e806f02ac01b83e724d202ac1d883e7078e00341e883c91b6a324477f924f23da48940248e4901de4de424e887d177a3c9c028835111663cbc1f991a687cf02ac00683c707ce39243b784fa87cf0ec45da8db487a34c9c05543c781560ec46da8549006e07a42fa8ed481d32e5c5ba85ad173502ae0558db5008e3d1c7a485dd01d201fc797803700be22e462b8f2681d303a472480ab1b6a0fd494843918bba101c1e783a7083220ea074cf4901460f1c63b8f2f00763d1c29c85dd0e6615ec41e80e907210f1e0558db5008e3d241e38f4307e61b721e3cf47015636d402383c703d60fb476a43c79e8e17741f38539241a1f5c3b98509223a15e21c8c0ab1b6a3d1c0f58c651da902ae0558f4886a3021c01880ef06a21cf2055cf47015639241bdc1f706231e0c170c773223a0f1a055c0ab07223d1a055cf4705c23c9c05580491922085c7a48ee50b2e0dec0fb8ba90ada01a41e78f2f012a0dd45ac823309e502ae11f80aa85c306fc7a340ab96b20dea039c3dd0af500de1708db500e63c7c01b8f4923421f343bd853d01560712039c0ab1e920b846da82490bb201cc77283111c9200c445281c50ef21dd43a891670b360fa4077816b0a0a1abc123821511ce3c42188c3d100e73d242cb80ab05c236d42ec80731c920fa45d44073815601cc7a4859705c236d42ec837b175210047a340739e92165c05582e11b6a09242ec824117ea3c9c02880731c9206fc5d48f4707920f9491b80651e8502ae1708db5015607cc77f40ab86223d1c1708db5015607a476a431185c2) (ReplayFast.packedGroup 6 0xe2c0318ad70e661244110815b05d2202424d8c51113d056ea0c91c5000a127401e84e709ee018c1c58ad706690566a20803682af001424e803d02ae06b4a0c87650289055e002849d025e00f427b91c509ce019c3818329257d04be002803d093a0e2c2739419238a13dc0318ad7094200340d4815b0e06017c0978cdf0e7a103428a849b112a4d0a097c1a7000a00f427b849d238a139c0ad870300be0514a0c80110dba0e2c0318ad7030a06a439984a109be3a2c19a82db05d2498452f845515d1018e3c383990ce2056c8d6403d800a1274a0c803d00c60e7452686dd06fe06a40ac815d002214541e28c68807b001424e84a1283200f409f805f16ae1ca428e83730366103c1ca4063800a127425091c52832018c0c9818d03460c4c0d4868516e6074c4134063800a050427f86f524ba127425091c528320034097806700c605740c186850622105488785251836055c4138283138a2dcc2108b8e862300140978063093a019c0c1814109fe1bcc8d3838b094247141cc851f1246055c1418aaa825f001424e941907360e7c28e837307a500f627f86f1000a1274a0c8145249e47b409791ff1a1a343c28e851f18d200f42619144829318fc8fb8480815700fc641402f8e4a0ba2002c005065e0cb41958149027a13ec376800d06a6453c273849728320f6412680e507821842002c32b001a13ec1a9821b000a08341ec80aa800b003419584fb06a6086c0a48a41027a139c8e28097048208c400287370b121ab2002c00d065613ec1a983db0436052409e8a41012e08b4118823d0482139ca0c809f005e03ec15d84c9092e47140b593c906220b642fc83ad0c0e09dc0028b010ef246e43a883b314be0d7c2248eb10d724352224c46308923cd21afc35f1e350ece47483b308c60d7a002cc510ad223a41d9848b000a42d22b4cbb117662d4c59b8952875b0cac0a484fb001a03ec2739419238a125c1a98a410436027c09e8097047a08c411683110bf215a2188c63f062215341d68649271e15a21edc4fb0656003433493d9030e01fc02c814906a6290409e84e7092e506410d809f07b63a2c2d04569891e3a2c5b943db93120f6a1a9c045030a19a20a4c353065615a463d84fb0292069c0c587ed09ce1a1419784fb092e4de456e91b5091d15a631f8011003622d2135cc7b00ba09aa24bc32b28324a42195c4fb25ba4de42b48497065618f23b7c41d16e918f6572849315bd15a61958adc892f4de4273876f238a506424b832ba3860cbc195818a892f510431690e3103a125a18fcb4716922d445a58afd033215a431e87fd1646215418f9313169d1e1e033839a8edf48fc342474b8de61402130c74b05f906760da819c817f0cc413089bb017e24f23b6cc0300a231b21ffd1af006e0ffc6d747658e522d5c28e839719be103c36145598ea6156217ec2fd12751b061e481430eca1db494882fd85fa1b023b6c7650792050c948893a8ecb050c3b283e10b9d1d961f0876183ce07d47d4475383ce07d472c474b8e96173c1f785588e97079c0fa8e5907de3ea2011ce3103d6391200bc023002d16ae01185aa8553008c154474180462da206ac02301a9030e01180c284df008c137426580460992136c02304d900f6011803c8e7b008c46c4737804632b225ec0230979033601180cc8e67008c3c344b5804612d2396c02315891136011844c8e57008c5f24435804610d2389c02311891c1601189908e07008c57f456580461592380c02312091bfe0118ad48def008c5de46ef80462a12085c02302151bb601188f88dcf008c47845a580461692370c02314fd1b7e0118ac68d9f008c4cb46cb80462652364c0230d951b1601189008d87008c45f46b780461fa2078c02301e11abe011910680cf008c03344b9804612e2352c023100916e601185b885db008c17646a380461ada342c023274519f60118ce68bfb008c2fe45f7804617da338c023286119a601191a28ccf008c6b0465b804646da02dc02300b5196601187028367008c0d94637846a4fea319c02311e514ae390852a8c5f2dfc4eb841d16e5080e01182028a17090491e44e180be31ea260cc7f074110de23484368427477c01193590bf9025e01180970425129650f8a7c890b06d40db800d139d11de1c4906885e7008c07d91a305e609c2056c04701590f6e98583da88cf18fc507446188c2118c01b442b88da36c2188c0230ce218b2053c5c925722eba043c42b1e02021c786854918ce021c786842b1e0238dc05392f91b45029e78792270ef21d44787919d1db21214003853f00761ccc78280ef0e6a01b42158f01010e3c342a4802503e625c47769207041219d444b836f0c15021e0538da30f0615bc0538bd51e1e0c4478583e50bba14fc3ba877322ce44748b68f250f92021a188c56f014e2f546d18f0f08ce0c4471b44678ade029c5ea8f0f0bba119c21592531e01119e2158f011e1e0f241f983f91e0a228c71b40a788563c040068f0f08ce11dc1f983f91e0a38dc1d38839225a13840538afa88ef10ac780800d08ee119c1e48f0f0a7e10ac7808f0b0c5e38dc1fa8f050b2a177431980370d7616bc41d911d107e20b436d8047004a235c781805f0a163c242968143094a13041428af48a171174285463388564bfc780462f88563c040068f0f09c2319478182f91d8d)) (q (ReplayFast.packedGroup 6 0x214948881d1d5a43ac70e878303ee1de43a180ef00ed087e23c821e825f00fc64e4085876a494c1bf86dd103a0e7499392912206144c298801100260e7c23f8479010a0b9c09785dd05ee0dec12942f79d5210041f28b72825f0b9c0978d9105c30b84906412f8bba1e0c3b9911d0af214248ae812f081a12d2173ceab000e386a042c08503ee17740f58d911b820fa428889c11ba502162198eab1c3603bc0f487891f3602142888fcc84a7386470f83e9115108fe01b8461108d05f6106824c816b1b8c8b6400385ee3bbc05a8003286638d205acefd04a63bec77e85330bba000c71a82f71dde02d42a5803702fa0fd41fc8ef31df2165435d85af1076447411f82171dae0b9c6d080f918c908fe77d8efd0a66177476285f30f9105f617b8eef0006494c71a40b585ee3bbc0018c671c69000e05a8efb0006368477e82f71dde011c0568ef105f20fb476240b58006368417b92f91ddd000e77e83e901de000c10a85531dad000e77e823f1de60fa417b8eef016a3bec07780a3244e1de43a8800306ca05f211fcefd07d202d477d80ef00620bdc777853f0af61f6c2ec8407067e3bc205ac30901de00c40fb80b511823bc47628b5917ea08fc4df43098bba3bf217bc2991df90ba61f083a480c7018c3c942538792094c40e8ef507ca3be428d83cf1de5094e1f08eee82eb094c20381750fa50b9e2cf81f7079e0f9a16dc66f0b4a00a2003c0ef0a7e44c439a8779000e4d22165c63f07ad0ae636386cd0cb10a861c580a6852b31041d3426f9ef24142135c44323ba25e209ac441088e1cac00e8135278a0ae2132c21516bd092e0988cc284731a8c141420f86c20d8c84442038eee14348ac41d9806a4ec20e9c45108a600da0d2cd690286092433c85470dd631fc07d84c10b8e157c3b487e5086a07644a041a388fe15920cbc2af0ad6078c00e86a2804b0094190418d820602aa046c08d22d5062e04681a4830f023439c4185811a20aa0c1c08d1051059e31086290541058e11c870482bf1abc0f1415d88b6237c2d384371e71056e15289588053151c2fb80288123040c22992f6811f023c04886c282b3199c2c541578a6e0de2088cafb18221f8a07ec4b3040503a629e8aa88177026413740b7a88a31fc01283a10a8e4a24312826480f315143bf4063818e119a020cded07d2362201ec08718c227b2017c5a3010d001600280410286018c25091c5001a00bc03c80b7007a18b205bc0050082050c017931b283200340318c2a807b0cbc1a984ff11921bd4135402fa83200bc01e8ad880f30cb48d4403da83200140209291238a1284017862d17cd00be017804128324a4401e832f031621a4745402f805e5064031803d001a093495c81608083018c00284a10b1a010427382cb0432068a020c063007a001424e84a1238a50640b5815b0082110c220940f01fa08844f880ab02b1010603c8041283200148e284a118364514316802f2266181c031849d0922003431f821704322f0c15d8277063e282c52580bb016e030e213811116f102ee07480c322ee2e8c5bd841b170d010603c9419238a0014250849d007a018c0ad800d0c7e088406380bb05ce015c02086a71c0a2b4c4138c6f02c613dc3898f89009a08cc17193c513561bbc208404180f20034a0c8005093a00f410b91c50942018c0ad816b008244cc017824d1432502c569936480830884a20815921de010485c4079a832471400284a1093a00f4031815b00f221a40c5832f0c5a51041728ad880f3440ca0c91c5000a128424e803d00c6056c7458b7316ea2ddc217815700f1056e92986dd06fe20748818013002a14541e2844100f21a9c0748157948204bc5bc8b7d16ee2dec595840b0bb61334125412f87d20f3c74e40c393c2274c2d689dc80f33ab48758e1d21a242fc0fb80ef080e1db2033c1b90529018ea0c8005094200f492e8d410e42018c12384c9093a12448e2800d00ce24ac2f38bcb249a1b7c2e385c500f204bc0ab81ad26c20d1c92786dd0576056c0c480c3257a0074220815d140a0c7c0cb88490c5e2c4c303815f041d057652e8b5b2771056e4438e8b065e2b620abc12f0e42019c2f385c5179601e42e39419000a49740ab8a210dba004410d93c5030e0cbc176866082af00140ab81410e261bb410d415795460752097c72100ce179c2e28247179601e4a0c8d41000a128401e925d00c624ac36f91c5001a050c09f92910236453c1a9893301ce290474586ed14d62cac4718b4306122df2033d419000a128401e925d1a821c840318247238a003499384c1288a0efc033812f028604fc1a992bf0dda3a2c142833914022b2c808412f800a1284a229419264e090403c812f030e061410d412f85da12240ea4079842a085c537818a80cf09040d48d4128320014250803d0e42018c24e85e30e56471426093270ade1244006863f26c21224334924f00ce0c8c8fb8cb3025e01e44048ab715162c245c88b930f3a2e2a097c005094247142609419264e32cc6a08721093a178c395944114ba0bdc5f140679a82506400284a124ba1c84a22849d0bc61cac63f91c509824c9c12386ad0cb2199c328913302ce06241b640638b9229948b28417288a2c5a01ec005093a04bc37b806706a200140ab81432832127409786c50a260dfc01e84f7238a139c25089230dee) (q (ReplayFast.packedGroup 6 0x1fc87f805d16290ece1d98ec1001a26e41e08a87015200144fd43c18782011c0068669015a43dc9bc802b01ba037a1d9c3b315150f0685c83c1076627ba1e0d0b905ca49421d9c03721ee084422f925307f243f2058c0b10d162a4a1d6c53f27810e960fa81f31b290e8629c92fc873f323c6c640c1893a1542025c04b018105560aa906d0796417a1cece4d03d6398a1cdc4dd252a0c3493f43958fd6364c4db8e26871715f455f4149a88a481c39141479246078a063c1470292031c5674387a55e4412058d2c90162018a05fc0bf1279065e37981968553069c15441178e22045a0ecc04303b10c6e38c831a80d70c740354381858616f21bdc7610b9d03561fb80d481d706d40754139826204e21b9c4bd0c650db612e82b086c309bc1a8846d05f90d7e28781f508a90d4e44182af01ed09be13781f512710d4600181f503ce3b4219fc53523bd0ce6220850e865b0cb47a08f1b089e3cd2196d41308d22b02194cb5707160752191c1ad0dfd0c8654889b908422a1a05fc64d017d05fe254817f08b2146218fc60f027d0c469468d9c86134a4499387211796179c2e386dd150e004464042f789424c9c1da868a85e7324c16e419b8a96066a07cc0f9229e4e4a16dc21900110a8e031846300050a4604f821a84971c6c2c4422596de018a108c8db119a3c7423290b88053178c014409d8c7e1732016c211005a027420a41ef8b96171c2e489f726d106c691b93c50bcd06960dc813e813b02740d9413f8e161e845d64127a84644aa03ecb590ace105a017c503107500661fa8868801f091c16e4009801a0024023911b0a2e1b7497f814300fe19a402c800f05060b3c3a084fb07f22272007cc650012050c97f92f9001e00bc36d8a6115e64fbc58586bb2805003e023800902864bfc2d5803d15b9002604380472236144c97f92f9001e194c345807d0012419c841900f0aaa00fc0fa8caa8013011c00786dd00120fcc00c407d8a5a206200cd2f925fe1a2c510807d00323a0c0e8906a80fb399c0e890048033288402386dd0ca6021c1e4911b0a6207d41e68773223a17747928291034a39f2004c08725fe0a1497c800f118e011c88d85150a260064298865300fa049c83f80092015049e35d846b15e50026043803f25f24bfc023911b0a62003c329807d050a07d441e8225027e1dc48398c651efe09ac0048fe280fb421c8089085079a07d43b9911d18ca333c7c2400fa5fe0a1404380470dba4be400783f500fa0f24a209087210a41bc2ee803f0a4d003e97f92f9050a021c023911b0a2e01fc632804d1292230c4da800f0436049c179803302020292093d2ff050a4be4093908318be403a093d2ff25f20a1457288d5010e06c462f91bd024e401c296900283634bfc142808725f240347c091bd241a41d43b8852d04d61e6483287551fc9069697f8e870a5a39fc043813f836222ba007c00f1d06399c0fa8e85043604fc0d284091cf506960078e831cce07d429c92ff117a1f843b9911d190d04fe2a785571ca208b491d400f9cce003c09f805d10cd04fe6c18e50801f003c09f828509d606942c6400f810e3a0497c8e7b08c649ea004c7970f320a240f78cd30012003a121c1df04860b720edc56108f24bcc1cc801d23be145c3008c7f087a16e20dec679264e1bac9058922820f07cc4be82bb12ee041c6fe8df107c22602083d327020e158c15d86eb0299041e6ff81072866362a083c5631bfa0f24913877522ce041c6fc83f303a237d2083c549225e1252074ccdf0365018e0748de7020e03e40de83c9208a08641e78063205906f60ed81bd2081076e08382192012411435f81db007e000a0edc107042e3eec8228a5110861dec27941bd9772041c1c08386820f00344b3824b03b6176416d90450a7e39c401d810703b609042ec82f7208a06f4738803b01d2379c1c0805d24764bbc28e890f0546182c293902c820f410c7b99407020e1f22125c0e91bce011c5dc41db83b60b6c17b80e91bce0c24a03822d049a092c977430987920e04184911b17ad0c261e480e91bce011c5eb42f785b6410c29c8fbb1ce200ec0748de7208a17742cb83e90fae316ca03852f202d076e18482f7202e0b6c82190450bba14f402183770f8e459c1a2902d0a7a0b6c8218d810bba1f143e387e722ce108c8b681da861303a46f38381109a4c7480b42f781d2379c1c0931c85b703a46f382db25f2405a16dc37105b503a607482f7208650cc16dd045202e0f845dc40e985ee410c03682db208a39c4018901701d201c43e642f7a08a0e0401a837b0f0639c43bc87750f96459c8d083a7202e440481642db9bce00d41c082db0432085c8048fbb208a0bdc82391490d7a1dd48b384d114a10bde16d90450a7e085c7dd82192012379c01a931720820f9435f82e794a21e8c42142db85b639c48228de70702001c2fa895c85b70b6c1738e7085b7411416d902d07ba379c01885d901de14fc2bd42db8492379c1c080ef137218fc4ae82410bca178c903856323ae0b6c32a42e78702319a129caaf095a1daa08cc81513260f0484c86230365045e387870b17e1029601c81170232029465241178eb61ddc97440b98072045c05c421f968a10744e640f78cb20bc433e40859c2e101c7084083810603dc26a84d316f9020e5bb8083174101de9299327043e) (ReplayFast.packedGroup 6 0x15b48ea911116b204440fb8085091e05741a380690d0216140d984b30219076e340835b05e501a60f080691196123c0ae865902be1482088c2c11c1e36942328e0681af01540a183db010a488c088856d2222035c16a8ae50ae62fd4571411180aa050c91183db07b204420c8c48f02ba17f432c84b104a104460a180850422123c02e85dd001a03ec571864b067d021653a846110b101560e5808506c2064402a83db27d901560e581e90322076c65981eb00aa0f6c78d40818d7a0f4a02ac211091e0574232803f14ea044422185e11fd6083c84481010bda01541c987710f2e1c9c2c79161010216442cb859505be3f1c849930b095e4b82088c00d0422123c0ae840d211213848d9848301f63a3c20281110496424a206c3d9071219142c64393a45208420edce0727b62f8a0c8ccb303d607a40e581430ba206840ec8e0b17c611ac704926903d207ac70581db1c02156c1b18e0d0bc617942fe8393088610fc66d8ddb0946380c1bc85ed0b2a101c0c8439383d207ac70581db1c0211bc4188c390fb10d8604281cb0a1e08944728361084e00344b085e30bca03ec144424b881a1fcc25c824b18fd021623081eb03d2072c219842b010a49a41c940858bc61794042839385320842042c043086e07a40e58143034217f40ed808508da36cc6d78da707c246842ad805514ce1f0c20387cf072636a2042c0431c2238bc714855b00aa0f848d08a670f8602143e783928867072c001850f044a0d84213800d08da076c0ea85e30bca007c81480fb07c211345338407206910ae53a814308562bba160c46113590a2638086a508f60a22135c42706c2332421981d5049203ec63f868905824b8c13542c185022b941608ac288670754124871b01f6127c2f18700884f303c1b0442383ce372a20aca17197e268a12dc51f0ac61d3a07ec0fd08890226044893e8213042412d44118bc6179407b440f801a0cea12ac2a506b60952205c0cb24a507964b787bb10ae0792087c71b021e45920dfd0511bde06fc81443a5874a2eea204c0fb0cd2453c0b4440183b207221f6c0ef0f490f9e9bc858a87bb09b41edd37907b216321ebc0350e5e1d7212fc63b04bd02de01f89c0805319ec2c680b70c7e00a212fc25f10b6309205bc3d704f619ec13680b709310f5e33d85471ab6151c123867b05ba04c448443d38a7e257a014c67b0a8e248c60d80290b0d094e1298002878b2d3420f89cc876706e40db89b284db19e42c686eb0cf2157429194450a3e09b42f284fe85ef0abc9d64245a34e1b4c8d441bd837a151c17b8679076a091217bc1bd00c60f1417b8b7b0766124c0a58b74876706f41e28b7285ef06f41e282f71bc20a8c5b941bd876606f40a643cd807622aa1e2cded00820f941f08de9262e37821e0c3c919290ece1e4838d992a37821c0c1cf22350196006806486f34f2c4c7423984720b721b7ccdf162e0bb2078c51f0a4a145c0788c7e802f127400b436d80da505219dc24d06b2086a18bc42702c100a62f280288623082c5af415f893a4b72096c4910da10456119887d02bd01f6096811480c30774030807c853b03fca2942898962196a08ec605023908fe37984fe84530c7410589ba840300344eb82bb0e9a00342ec8201030e0932100cb4715160b0c20f8bc6830f4ae43f684be82732d3c1868a3a80cf019c14e813880cf0c7c9bc823f16a22e6c59a8ba7147a18e4249815305120c144cc8067174a061c2eb819f85862a520c3c42f0f761ef43db88010f6a1e2c0cc847504022c440cf81250d1e0b3c12e836d10be072c1148aba80cf26649bc8ba70c722d4419d800d13c206e412089a315760b0c0338c2501a215bc0c387b685132d449bc8ba70e1e28f400689e102a6124c31c833b03720a245d28241152a2aeca0e806701a21edc2b78ae7030f061c495893d02562c42144c4930c7206e41c08a94847f0c7c9bc800d099a08fc9b78951061a0a244ec8b990c1e0692144c3111d3508fe348823f144e28ec51a8a1d0c1e18e450680210faa0c141448a15033233040f2423f801a08fc74d8317102e2d3c4ef87bf0e160c34a0e431f893a1d2c8dd43179d36204c4008199101e21843078a030a320c144cc862715fa0a2612e87f0847f2d245cc81b7061a0c7a09cd1951446124409c823f165e0c5c56f423f847e054c50e8317141908fe2179171102620040cc83c715922b0c18c928282732cd418b8ae682530c3c2f892e91e35047623c838d25e5043e31f867506dd023609c92ee80670544349808c803f007c1ea803321720b9464a403398f6007e11f805f00ba43247d680370066050c82981e725f232cc00f911e806708fc87f814300ba3eb40f5803700be432482983cd003f1dc43cc912d16ba04a41438289043a00cc00f805d1f5a017c8648059047e1b0c08e810f24a60fd47ed83c9269a437200fc03700ba3eb402f90c900b208fc76081430d86414c0f3811d003e4be40bc83ad148e43bc1c2851701ba1b9a08ed05303ce00dc65990b9223e04743b890ef0f322d741438289006618142768978803f017c864801d003e004487e929107e6173427c90dc847f0ecc85c8cb321ee00dc01f82110782017c02e90c91f5a0de411f87c300661f3c418847108de110c87743c1876632cc85c8c7b1d8222643e6877b16010ece1d9804725f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac1ab87bd147a10745c480a90ece020c5d087a502a62cd497383051486514ca2280ff013e0b4a06ac60f0c72124c0b940bf96fa2dec4e98b7516e6124c44d40a392de0d3c0dc89de811f001409a4079a6f2057400680790292093203cc005147205745a680bf16f22e8c03c8b8f0fda2e5c31c849310ba482c5d24079a6f22b8c039833117460aec039830500f22d344b787b9108a2e3c5d2832f063a28e40a58b3080f30c9c039cae305762e3c00682d705b20b3c4ee8b4d17462c340dc8c250f761ee44008845000a28e405f8b7902fe01cc5d28af109b6183c0a5813f166217bc5ce4073971e0da427e8b9d092212740cc8b9680e30c042ee8a4480a30fbc01a8c3307de0dc44c04035806a002482e8299210500d6841807300a24ee403c837d0a7e01449dc8dfb006a07143b8912d00e22a4403c8f8120d6122c39f841f1962023a028c0730a7e01c46fd803501462a4407382171f86165c0e28771225244b402887350842107c06a40e7800e3a0a051c07300e237ec01a800d12ee021c0518e8301de039c83f811b1f8610e419d411b801a08b412682550afe2c62073c53f0f6621c2051c08700e614fc6fd8035001a085c7e181c90ee244a489680a301aa122c1f2837520fe05ac28d818d20e903560068cb120d6102c1ba40a386fa41ac4278407043a2d6483240738a7e37ec82e83e109e9014602882070ada4192038cdfb0bb2420c29f807320ba0f8442987cd0f8e459c8b68fc3042e01c2039d0830a7e37ec01a80a300e6086c06a83c924a501ce12090830bb2085c74180ef00e641aca2985a881ab420c2ec8dfb006a27047e140a3a10637ec0518e830092085c7e180d50792122c1f2907f0a36445c53d40d58bb200d44e040a38482493406a900d01464ee4390815a8147028c03c40d58146041c03c40bb99e6021a047c2171f8501fe9c58a8680f3420c74180790012001c6fd40799d061d8c82e407180e23a0a022d3790322023c022824900f231fc07d83d9093a09b400191df00fe40fc5b94079811e514c0c887210bce171c31b85c50b762f2c49580450492453c08d91050176160c4e98ab516f62dd458281cd0c7204ac03c40bb83220924001872109fe2f2ca29914f01ce179c50d8637008a085c06a80ba8323091c9bc80ea830f08945b940bb807e17641a493e517d5023e124804707b2446c2a48045061231944959105093a144c5ab85170a564bfc015920b250a03ec20492e305be019c570404587924a44123824907b2023c2e4940926f20114075913a811f0f2412480bb011e00149c940bb87921c84745831301760f0c37087ff16721454339815880ff14ac01587ed067101760c8800d00ba023414094290fda203202ec19100ba01fc00a81bb0b1a06ac0d3802b030e0d7a0d3c58d034d06ae01587ed128d06462c681ab03b606420c3c605030d076e01587ed088632220d5c191034f2a4c548802b0fda110c28784550cba177400f419185020f0417e8aa5216e406c78d8f8d1fda00fc08081aa830f4e3c0c383fb08060ebc25d805a830f03f4403805907a1053e12380ea810348a404087770a1a14a205fc00d13ba0f2418b8a9126e22e8c0db834b05860cd461280e50f7a1d9c05f814f02a24ae443e8b3122220c4205fc0e5001a277405481b707362e9438b8b8f09b24b9c3d28ae3060a2cc41058cbf0d4202fc18892090606069c43b836b128a05120bfc00d02ba093204dc2a9013606ca0aec3c715c5037e002870f069627ec06f86f90d1e05fc34f86a1151e29cc50b815d0f6e29743d4902311f905fe4fd834b152a268c6ce925510e5037e329834b01be2974167807b14ba018c24e8a8d22ee181c3078a950e2e0cc436b40df8ca6124406f8749059e29720aec1b710d5052e34988728293052415d814b001a03ac2c6807b14fa0f146e3880d168905260a4800d01d601ec0ff4149961e0aec0c340e981d229ca09cc27f00cd046ea29930e81d703ac15d863f0292144c2a4854700f629f45a7824907b212745a383290236245c10f80a704d5046e1ec849d16922d1c0028a270a56482c5a58b5100ce0c2c50140eb961e04c415d81450262046c3fa40e9952a06bc4fd407b800a00340748b0f0576262c0ae807b05862a544fd89a31b3a1ef43b3875702722a1c26e80a901d60db412c4139800a27ec6ce87b9108a00ac26d887307561a445398a8f127a138c11f407b837200145d3813914761c2c1aa87bd0f721d9c3da884500f62dec01584db032205fc5cf4191801a14ac67192ba80f72e9c38581b9000a04e41aa87bd0ece28ec054861d00f6183459940e9961e0aec38b91c5001a04c432084ff0aa2482c26484e502ba06445bd8421083a2e8c5c39165053a511458b80e883231c3c1618a8713f6166421080a915221e948b2826d03f229ca0aec9b90586277a09ac1b50372289a088c6b303820c3c01d8e92821b00346154085801a19a2034c5430759018695c806080ab16dc043405381ae0154911811103ee0214034805323ae50f411a801d021a19d4120858c821b158c2478615032215dc8ef405380a605741558d6d05a216c432d858c80a7158c1a3848f02ba04340ed81e1055635b40c8823500a604d400e84af0826084a0f0c1db091e475ca1e8235003a4b74380410d8ac617942f18191055619d4121406997ea) (ReplayFast.packedGroup 6 0x2346f081631bd606f4a1980511bde37b429d80f70db637a40bd86bf008236240c98039116206046068dcc82c7014407b8de902f602346f08ded0d7e01042ee816307ea3624657889082c70c2451791c5178103de0468de101ee058c6f183f30769058e0468de101ee4c5c6c481d11bd903de07b8d89000637bc020808d1bc237b40e88de307e6146c6f2845916e503de0468a211bc101060468de11bda0f941e780411bd2378c98b851b034e37bc6f2816b0312000c3ac8050811b37b41b88de107c20e32013d1a9064e02348d4824701ee06b401382b1056e16342ff831904e20ccc6e3823681ef25a4046d1a90e4a0ec404680f723e60bbc675851f0c6e08d455140f7a3520ec404682ad055e1c940b186fb01ee0ccc24d408d847a04c40468144856707dc7c642ab800a10ec1a184ee855349742c64149829e052419a42118482077202fc311066900b6108805f0059037e1c7937916e62d0c05f813f16f62c3c16180de84ff050c022426b86120752134c2bb00a5098e5af833480f70d2c03d410f8b92043a00cc019034d06f601481bc832f1bf40cb401f803e38ba12cc80b03a9068e0d1865884ab0c2c3e0409183e60242101c53f244e080c8fe422b8c6608ac38040c3818601e2128c8ed0cbe240a030d11100c1079615f81e4849b4f348eb40d5861a0352125ce411e7a3c8479d82f91d9904ee09d839f07d23832124c92107c20f3c7c3413b87c60e7a039d1c5032204ec03988cb057205920b0c2cd047a0772039c219042e02a41e3833516be030c039413b815218241e383348187030c0b0841b0275005e0028016817700fc173400d801a02ea0ffc00d03fd02de00680b68137003404d4083801a020a05fc00d017d028e00680a284870034a14423f801a0eca025c63f009508de0068320805b18fc016422b801a4bd20bec00d02f9089e31f8c3a82cf18fc0b342238c7e13c20b0c00d02c1087e0068598842700344f240cd801a0332108c63f18b1083e0068a30840f00349c941f9801a30020f8c00d17f9078631f890a83b718fc33b41cd801a2f3a0e2c63f0d9506ee006914e837318fc45a41b18c7e187a0d5c63f0901069e006837483370034a054199801a4d820c8c00d193506360068c36830f003495d40578c7e015a0bfc00d138505ce00689cc82bb00344f0415b801a26e20a5c00d13b504fe00689d2827700344ea4137801a2762095c00d13c5048600689ae823701440fb8034821307cc5b34107a062177481940fb9b8e0f749eb84231bdd03ce2c083e91091039e07782628177271c20f8b06816f00ac4f5405180a202dc6f88dfd07c2039c6ef8029017637fa073c107016e49446f840b79bfa014405b83dd1bfe021c41080f30ef102de6fe804900a215241ee8dff225614fc1fc83f51bf237d435d812107710146028811b025501460958035016e01446fe85dd0482085c6c583e9026e04ec9dc81090a2237cc14a8df526160fcc16f80e71bf2515c29c92270ee21dd43b9879722ce447424a85751bfe194c07d413b9bfa362c1708034826f00d46fe813727720b8209bcdfd0a2220446f982a5052a29b46fa412b92ee00d405b8dfd042e0b846c5411b806a37f42ee807280a337f46f880b7042e01446c540b7806a373c05b8df1008637f42ee82e8816f37f46e780350bba046c05b80868243210c3bd8821010d046e1e483e924a6362a084c56f277215545fa8df2813708b4171824d059a0d6c11b8567013503ee004854b03364cd46ec81091bed03ce0438d8b07d207446fa80f306ca37e2079cd8b02f2048423583dd1bfd03c612086b6815303c412380a881e30f7407840a9843203c405484e9263247141248c9b18f6090438a81b103aa30dc0fc82cb018a09a463f8747047103c638a8241238a02a412484e909ca514c64d9253230631ec42581b115b20de42cc81f709162122054c315043202a2073c3250d421b62054c3dd125d020e04189e080371c5431f801b0152179c159920b15b2107456d40a9803606e41a5937901d60d5c3dd8857148615bc124920b0c5e02a43ee8b7b083a2e1a054c76f1701006e9bc87150b92459405486f90d3e039c07f80f1082e2a9c00d920b0ddd03c6a22920b162d039e9bc81b9069603ac1ab80a90d3e1a8437c871522ca0f743de87b501ce1b6c26480f101e62b84564866d085a12748e340f38e2a45941ee80a901ce0a12078c71522ca0f749bc80a901ce1a8437c863f0b9203c407982cf093a04dc14140f3a6f20d2c05486a105ba090409d40e78df21c542e486c909fd02a638a916507ba17241a580eb02b219648fa85490152193c24e80e705ba086489d920b030d039e38a916507ba2cb2054c71522ca0f7436a85c90cb205642a491f50cce511431f80f10ca203fc05480e709d210941b740e78e2a1402054c1310e2a45941248329014e075407d8331064a0e1a041d379010614ac5d08083250a28f405484cf172502a6041928503720d2c07583570f7a1ed43dd8801174e00ac1ec8491093a2e6c432842f08ee019a041c00516fa28f404184d91725020e5be8a3d01521e9459a8083063a2b9a041c08316fa28f405481b9069603ac1ab87b70f161ef43ab87bb10ae1e7c5d38a9505fe351c346824f157607f411580d1044e088c58880f30dd218340f894410cc9020e0dc8b7d0696)) (q (ReplayFast.packedGroup 6 0x205c3df80a280372d3c5a88a2716962d2438381388027004c5a5842f1691004e008813500262e7c5ca8a3701aa2e82009c067085e0b7c34c8b991736189c1fe401182e604840ae814b023e04da007cb1d001e015c00d8e8b00d6006c007807714ca00740a1804b0e422f2c2f386dd043e171c0089179002501f636e88cf06fd01ae007801b00ae065200dd379048e2d0c00d870f16f5006e03582471686006c09f406b80d600741238b430576057c05f404b80d617942f1801d0052003c02b83d9264e3a2c5b9804b06e6381447780ef027d012e0d4800f00ae4c9c74585e300d6057c07f801d0bca00a41208b73045612240d08a86803b0074035941523da03c200ec057001e01ac135891503aa0ed49938247071603aa007c06b003a012c0548bf50096029c007404ba8a6003a00ec00f28a6003c2e48057048e001400e810f038a0b644d2401d801e31fca22806b0b92015c39083d909fe050424e836f264e337c66d81b3077a12d448882a70095004e02b80f2801f004c00780570b6a086c13a82410662041416c872107b213fc0a084ef07e212bc0d9807d0132066411194451671004e390806b0026007403580a9a64e075200ec50b264e158c12c400f801e01ac0549327003a0752054c00f0e4201ac009c7f5167207bc00986dd03a900762da805707ba178c120821b048e1c8400289f9246e109400e833706a61aaa007c00526f2003c09880a9077e147428a8118815302a4272925c8153091c9bc800f0262015c2da821b066e1aac44e8267054e10443908b39013206ca040c2a30081015e02b806b84fe0f6202bc06b2866091c058808100d617942f1821900ae0f643419445005202a40599175000a063400b84ff0c660aac11c8627059e055456c40b3819602c410c805700d6178c2f2802901520904659852b00561b3c702805518de26641268f888163020410c806b00ae0f643418c7f005202a41548247000a057c05884e3005610fc02a89991346090412681a0816306b4066824103310206040806b0bca13fc0af83f70539020603585e30bca086402b83d90d0631fc01480a9048e00140c682170552005c27791df0d1a08e431382cf00aa2b72035c06b24a6020404a806b0e422ce2040c0b30192015c040806b279200140c880b1059e091c05485d901be10043b887752252459c05a848b03d6189c16f80f7068a08446df40f7842e21d206fc2111091032603580050162091c0548b25048e02c400280a90192091c03580b1000a4f24200877522ce037c85a83cb21b5037e05485d9016a122c064c1f7134502d65a18a2f061a1412059c0050162091c05489a28163015c035821901020b3c16c80a9000a064412081dd27720014123812d07b101ae02b8081059e0b6412380a90e4200145e59453249a179c28089590432085c06485c7092212741cc806b04ad020600282470152266410c811b14b9015e9bc814f0102012492980bd00ae0512040c2410432075405985e30bca0f7491b80b1010200742878289044902ce0ea8bf5043202a405a854d016502d610c80b503aa25ec12382410152248c31681df12fe02e60028626816b07545fa8241043202a41e483df00ca48dc8bc8513124602ce2ec81bf00062144040834d08da2fda058c8e50103076405885d924f6407c0409000816349ec80e406389760bb2026c513070501160bb80b3001602aa020c02f00720114607402f80720064022901b203a177403c401980720064026802f0082018c046c3f909f5018e97c8041011a02c45438063008e4be45e9854b024e03e2058c3e5079e40bc98b8bd2811b011c0584041808202b402392f909f60c7c1f98a9904a20fa42a8800509f6465406f84ee80834bfc97c825103a22f4a017c01900724be401780ad008202340839031204239b429f85550aea325c41b408d808a02d427d83f326f2084c04640b5815a4ae48ca83348083011c02080b1812a06e2020c0ad005e4be40839031204214fc2aa85751066459c0228a910082038c10b8fb722da4de4109402fa5f202b401781d11cea0e44735408d86122efc5d5812a805f00bc031c0ad00c60e440f5852f1edd018e10b80ad079e4be48128fbd123614bc7ba402f879e018c97c802f016239d404690510d1602d45b98465000502d61fc90490d7611749058be0811b4be401780b11cea14fc04683b9262e412435f82da816314fc1e6408d8a7e210c3bd911f000500be2ee802f074d013602680b5008e4be405886dd07920fd41f98e752092000c35d808c816b4bfc97c9051016317740228078809b4bfc001804d206a02c473c8a21209a04bc16d40b1a5f2414414a80ad2051013602683850a2e14b405884ff063e1bc426240b1870a145c19983d500b203f2026c003009a28848de902b03a239ba04ec28104ba13b2026d2ff009a00ac948404d91ba000a020cf7103d640c200cc039008240cc04e92ff003e4be402380ad0a5e0f54813837b009a0d8c001808502b622bc00c827f000a1dc473b80b7017227ea04ec03925f214bc1bd92ff0161010601c83a325f2011c19980ad0a5e0274813837b09f100e60208215007102362358202808301046c48219007101066f6853f1b9a03dc6f480410076000c0bc8507016a2ca42ee8def037a37aa01ccded0072378c07b8de900a204bc00140398006) (ReplayFast.packedGroup 6 0xf242a181c90ef21d440e78057019a3b7c35d81d3040503361f988a71db5015e2a181c90eea459c3bc87510ee244a417383bb260e4c349a98056809702d499383c9013e4be4035910301aa02a413680c3017e0c7433f854303921dc48968c0d019a38c47198e3f05ce165c2f586bb0b1e390c71d83f308fa012c71e40cd8a8607243bc91b900d631e472a8e6f1b22013c9ba40b5813e4be4035910301aa02a413680c3017e0c7433f854303921de48dc80b51c8e31e475640b581524be413680d527c64c9c1e4809f0a86303405a8db3098e3b8a05ac0a925f209b405f80d527c64c9c1e4809f00d6440c061831d0cfe150c0e487792372303463c8e1d098e3f3a04fc54907ce02a413680bf0186147c2ae809f05e216e404c409f8abe0c8c12d409d845a371a047c2d70041019e193802080b7036c5fb4017865e038a007d37900f2047c0b9808f168e015400e80790e12001451384db00b62d2c0108b4f0c1e005c077810d033a09543138067001e2d64114806080b7338c0864017a6f201e402d80170232325202dc0cd013236c402d809d06e212745a3809f08d2115c7128e1b281e12bc1bc8c9480b7033404c8e2125ba4dba00bc09d0246027404c80cd002e0f54056805900b60e1497f80dd0a2e4dbc373896a802f033404c8005013a015453e90a9216a4dbc05a8077043a005c7499199126a085410586270069005e00b84e1020d02d640191430041027603c8a7d016a050c250849d00820264066809d216a0bf46458e9300ee08b410e8127a3323f2204ec099000a0ccc0dd9291070a4bfc1ea852f0402145c02c805b06a209bc3738021013a05a422c846b09c6439205ac0b500aa00745a384db000a289a05ac0b50942033205ac12714fa04ac08680f91c160fcc05a412b9c12389405480d5170600e2093c079023f2d0c08cc42102e5045e13480be821f0fac0fb8394820f1274099848d1bae2ab432384e305e903d616c802081c71e1403b40a7a572029a070c27d0041030e140802081831c7c04c40bf850a0086010807880671a4c0a8833d00660a4c146818b267500ce349833d030a00cc3d8828b1b3d00ce0da8032804315040bf84210e1a194c02a80c3284e2b6400e8adf19c618e457080c115a24654a0b8491141a2b74a208e9b0042204c8ab8857017d030e329942708422b646718ae10182288c56840c180aa00741a580051332283426a9441034902fe2ee8662813f36c4705846d1c5901fe132807680ab482c02a80be80bf23bc1f183e9060d015690591c526f2017c51780550c0e0f1c2a88b43090a12445bd807f00f1015607083310e2e1b5c07a920b00be2dcc8e283c701820b2452c805480bf017c04f80c301c30cc490587170dae1a6c07a8285059e2d0436e409f86621c5c36b869d2416106404f91450435030e198871700be1b5c90591c51d1606341418285059e487202fc1652416017c06140839afa0c9c04140d9865a07d4129409595ee00d2049d08d0bba422c6148f8c80d708640249225012a494c1fa80b524a60fe41fa804924b6038490583c900d6041c002849d094200ac10b80d90886029c1ff860f01c6024a083c283020d038e26d80c881c3050c142810718ea0e5c39840b5a26e01da04ad25307f2469a049cfd521f6430c0ba90d880df083426b401da6f201bc5a8801d033e2e9a00ec09300de2d440028a3d02ba01e42e187bb100201ac05a937916fa2e9c0158ce31742133c3f68b9b092610bc31c847307120072049d379174e01bc5a8815d00f20aec2e187bd0f6a1eec42b8005147a025455d80e1083e2e2405a913716fa0e8c1db802b1742133c0a984ab094e1b94049844b0cd503869bc8ba70b8201e204ac06f0107087403b406f878e2b9a02fd3790d9a1b1c037805f09d20ed49e48083012a0de463780e304910256274805f0d8e1b349bc855115b218a431081672266068c0ed408389d20ed48e2805f11720e5c060941118d2059c07082070c2101be2a3815880bf017c087824509d2139404f91c50d9a4de48c1809503224514377851d251601bc041410f89d213949bc805f00e64a2c8a2405f89d213943698290801f003c02f410d801e07fa05bc00f016d026e007809a80f3003c03c4107801e090a02ec00f00b903fe007823e81fb003c5c740f9801e303a07bc00f081d03ce0078a9081e3003c11b40ed801e045a075c00f02f9030e00780c281bf003c30b40d5801e0822067c00f18a1033600784a48193003c10740bf801e043205ac00f03e102ce00781cc8163003c0cd40a9801e49a2053c00f030d0266007858c8107003c1314077801e0cd2037c2f703c501ae00781f880af03b494c401b8022006c4c2404b880a32a2018c0d1019e449200dcb1b03d62c7a009c84900221af408d401194122bba007d3790e42003c008916518fe0f7467184050792015c2ec802b07b2127427f827f01fe0a8421f83f31f123814477804f006203bc21487ef0e8a068403740118e42003c27f84c90a564de400d8c7f07b2127421f816f04fe482c260802b048e4a1402b814f00960044009806b0c1e2d3c00e8b9e80d7387c0778eae80972e9c5a8870f0105006e00787210bce16ec9269379163a4a149058247005614ac1ec849d09fe19c426480eb0022004c00d801d173e2e5444d8ba0803b019c16f866d0c4e))) (q (q (ReplayFast.packedGroup 6 0x4c7a017c00300124f2420087790f9607641528849234200b2012c491003e08f416782d9000a015436840098042000c0a6802f003e000c0188025013a371c119800710f6000c6e3800924f6325406c83c9043601940f186030066042c113403389de06343544025806200bc303801f047a001c00191ed004a12440078a69082a07942508a928063000c899402f800e0a12016c02d03d20aca016c0031845007e00f8020804f022c0fb8430803f007c011c2d700ed007e01083b100ed001e00382790041001e10c800704ea0082003c003000e053200bcd8d1c1a35f46e84007800e008400181d919662c043b8877922521f2c00b801f03e644ec1bb401f9966000c09d800303b20dda00bc01703e639a480e821501063ed200bc0031b1a383404182151ba10026001805a800f007c003800906262a1a004c403000f000c0048da51c72001c78e4009899232cc010800303b20c141278009042a0c74193832f0046005c17283a90275008e03c8055003a1c2409f802316562d0c1f68a2e8013002403c83c90006076465981c70ef21d0c0108305049e30340118027000e3a5c3fb8e89015e047447a40279d2a131c7e540239966071c3bb87a70ef21d443b89129000600e460c8d8d1c1a383c6e885df0bb60b9c1dd9307261a00c435881b51b3e06bc01987ab058e195c0c140098012007e928927b051e005e745880700bd002600181110ef21d0c1108009216e382c80d8f1b187a1fdc02791bd21163e3426590a0801301e400185dd203a3c7474a80e71c19000e010800905ae04f416780f9000a000c079815b083e2a2403b80e50baa0ccc00180f300c200b4188807f01be011c50b809512da4942004c00926f20ec4036814900310026004800301e1002600180f902521dc43e783b10792005c645937909c2000c03c92510012024c202810c802f005c00f800301f204a43b887cf079201549bc87ed1246086c5ab890d080a4ae403c92512476024a00fc017000603e409487770f4e0ec41e491bf09c64de43f680b7281e01e40048071058a0a1c5874017a6f20172004c00300da494403d802e800703e40118027000601b40208043001201642f887790f96020464c815726d9000e010806d0046009c02083330376007c03b800900b2000c1198785002e1b0c18e8169192a443425b8936800701b401180270082007c2f887790006010c03b821d00b21564360837b1aee46644a4821500ad009e02c80090046007c03b81f5004e0a5c64a4027843a012c17e40238576007c007800900b201b401082d90046086c082830504f601bc06b87bb0f02009c0e580cf03f5009e00f80210576002402c8023043609ec06b807716be02c2011c021003e01dc02c800914e2050c116821500460a0c1ee93c9014a2c049f5809f1ca6025c3bc83e91aed008e00f8077041608bc116802105b20b3c02c800914e2050c15d8277263e1d0465980d718fe2c0493d80cf0ef24fac5b288352141007e0108327003e008416b800900b201b4011804103ea009c97780c1043a012e116803ba16a049c7494027847a0b5c1ae86f30de20ad4098804a8047008416b871f003e361464a83c9004e47a42898850803f008416b800900b2019c06082fd04c23252004c00900ce0024056803706e20164036852f00ee085410e80850082050c9bc800f042a02141828021065e0cc413d827500de03b43db87a90046007c04780a91f523af47a290c51ff600ec9ef40a983d63b4c7b38fa1020211941d0408f9fae07ac7ad402380d2023c01180ab12620fa401d80a904963b0c60a8ee081573d2c0f58fae8153489c3bc91b90ee21e5c01d916101a60544175925f0b2647f2011c02327d239747258e5f007e3052047c00f0b2e466401193e9073a208408085ed0ee21ddc0559129105a081443787a4810b0aec3a987612332015a004c52f008e02a40428333037600dc004837100da001405a801d011e01041bd81f503ce496c35e8faa816b4bfc18d40a98012016403b821b0416015405c40a5992a49ec05281eb1826118c0c740a5992a49ec62a84632525027e0048f7a812f2c0c85a406f869e1cec07f405980b2023c10c91a900b331ec02c8c8b00de01b406f86f526f202642cd804105320dea037c2bb01f231ec64580590042025c03b80df00de174c0a481b10af9025e10c82bb23510246349888f0c0e4722045ced103d236c202bc59d03ea079c7ac404ba476147404b8c8b043500de04c803725f21f440104037815209b404f8c0d018601ac06a92f9017e440c18e867f009603ec01b8057014a398473c8e5b1b323abc29f8091009e0d9c0818ebb194a4c9c1f9808b1d4d029606a826d00d6027c0548c0d017e030c18e867f009600dc02b92f901f6440c2a481c10ef21d440528e1f233a3f42052c1c10ef21d443a18771070202948ce8f5c814b040c1b3804f0c623f0405281ec80af007c7608fdb21de075c7d6404b813e4be4035910301aa02a413680c3017e0c7433f854303921de43a191b9064e3034127854922364c9c1e480b50096015c63c80bb1f723d543158dd28177150c0e487790ea21dc489480bb13824664983930d05f61ac435a83410b7e06bc6cf816d02e203443d787ad0f56062c3c88183024a1dfc31a82b705362bf202bc3c900d6440c0018109019a36ac02b8edc819b) (ReplayFast.packedGroup 5 0x2a004c0030c2621246be8580800f0004003821901c2008416c800700420b5c1e48c950432085c0048099004a032c03b800f00f20264167800d005a444495c8055003a0c344f98120801b01ac0464009859e0b5c03b8a190165001e00380210012000413e40098042001c1828215065e0c9c18e833100124de4006400b80060e9400c800a801b01dc10e800301320524005c027007100269bc80f3001e0524051801d13f629cc3db87b90f52211404880b319c60282003c3c9000e086c010800b05b2325404d81fd013200b416b807704160022005c02105b200dc003821b0042026c0fe83c90006008c11e820b001200942c088490a7e489c3bc8751006e0f24022801e8013003c03c800311a22a4c0028a1714e627ec0288035053e1a5c34a83d70a7215c434989731f05001e01082d9042a001c0108215020a03dc95c80b325720cc400e807906b2003c05380c90ae606dc03c82bb059e00ac006860f04bd001e07b823b0006057a000c02100020b5c00a4001800e004c0358049001200dc0018077001e087410b801504ee470c00080250022002a000c013000e000c03591c300ee012400080118356045405e804c8003001c0098037002a09dc03481c30ef21d0c8dc806b000648fc8e1800908160b3c10b80df0df603149b9802f263e00fc000400b8006004400f8849130a184c232803f1042165c3b88779225246e48928205001632e200ac013000e01ac001814c8027004c16b80090026001c38f8d85194602fa009c009000e00dc0018077001e005413b80e3043601a4881822f0462082c0e487790eee46e43a1882d059e001498f8055005e1d0439685e900620004008801300361862000c77d00a200f40008074806301540038037049e000c27b80e915da0072017c087003e1df200ac00700120a142a585fb00ee086c3c280eb04160784139801524b5006600181f503e637548cc8e2a8013001c01b8275043208541938077043a002400c8027001e0cbc198831d049e03a2013c003074a07dc82791991f79002618e800704ea09e410a832706620cbc03b8009032e052401b871d0d0d00260078007006e093c0018dc7180a1bf42be8a05057a26840d78912800f0084004809905b2001c00483dd050900260048020804b000c08d401f8006009a00bc003002e07dc01d4009800600249e484010eee20b413b801f000e093c0128033022e00bc16c927b006203f4016848717162e4458480cf0c8600d48509163216900ce012801f001209dc00382cf006227d2012c01f047a003c001800904ee001c2488025005e0b640188ad317222c2430d80cf0b6500c608985f91a8e)) (q (ReplayFast.packedGroup 3 0x6440b08017059e50f200bc0210012004c0068025002a001c03982170002000c8e18c46802b008400082828027003c0048021001a0b64010821b01360264008c003109216043af802c801f0024006800f0042001c0008ccb0505003e003821b000600dc010809b109216040108037004a000c06382d700ee082c1f482c88013008416c809906b201dc10c800d043a08540108003220609ec03481c90ee244a40048233065e0cc415d80070022005c64a927b0112003c0298ad300c613ba008c021043200341ac8077043a0854001910304f601a40e4877122520024167800700f9003e001810e801b001c078400b842a) (q (ReplayFast.packedGroup 2 0x2c0064005864e01da001c0f5001e0024010800d00020014003806b0032000c42482990059001e01080010032001c00883b50029001600280090042026c10d80070322005403982cf028d003e0078009004200340008013002e00660148282802f000c016898524f6118c00f401380060cac0098021000e) (ReplayFast.packedGroup 0 0x6000400283dd01850016001800101c20084002821d0432)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30348 : (runProg 6 (evenMask 217) (s30348,get4 s30348 0) p30348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,Z7633,(R u1 Z3 1)⟩,⟨Z1038,(R Z5071 u84 84),Z1038,Z1038⟩,⟨(R (R Z1974 u104 104) u118 118),Z5943,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2955 113),Z6839,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,(R Z3982 u84 84),Z7729,Z194⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5261 u84 84) u106 106),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2224,(R Z6151 u74 74),Z2224,Z2224⟩,⟨Z3115,Z6987,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4396 u26 26) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1497,(R Z5601 u106 106),Z1497,Z1497⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),Z6495,(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨(R u127 Z3261 127),(R Z7118 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,Z4632,Z695,Z695⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5762 u36 36) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2678,(R Z6710 u118 118),Z2678,Z2678⟩,⟨Z3510,Z7350,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7652,(R u65 Z27 65)⟩,⟨Z1142,Z5133,Z1142,Z1142⟩,⟨(R u40 Z2046 40),Z5998,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2998,Z6875,Z2998,Z2998⟩⟩,⟨⟨Z244,Z4140,Z7756,Z244⟩,⟨Z1364,(R (R Z5297 u84 84) u106 106),Z1364,Z1364⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6258,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨(R u127 Z3154 127),Z7012,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4462,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1533,Z5640,Z1533,Z1533⟩,⟨(R u113 Z2532 113),Z6554,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7140 u74 74),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4702,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,(R (R Z5782 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z6736 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3577,(R Z7390 u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,Z7678,(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5165 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2131 u106 106),Z6050,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6896 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4188,Z7786,(R u86 Z285 86)⟩,⟨Z1403,(R Z5510 u26 26),Z1403,Z1403⟩,⟨(R Z2343 u111 111),Z6326,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3198,(R Z7036 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z601 76),Z4518,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5707,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6610,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,(R Z7167 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R Z4783 u84 84),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z1919,Z5815,Z1919,Z1919⟩,⟨(R u63 Z2824 63),Z6773,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3620,Z7433,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,Z7696,(R u65 Z126 65)⟩,⟨Z1265,(R (R (R Z5228 u26 26) u84 84) u106 106),Z1265,Z1265⟩,⟨Z2150,Z6091,Z2150,Z2150⟩,⟨Z3091,Z6945,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z341 79),(R Z4250 u84 84),(R Z7835 u118 118),(R u79 Z341 79)⟩,⟨Z1452,(R (R (R Z5546 u26 26) u36 36) u100 100),Z1452,Z1452⟩,⟨(R Z2372 u48 48),Z6430,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3233 63),(R Z7079 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4578 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5731,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6670,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,Z7322,Z3451,Z3451⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4867 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1936 40),(R Z5852 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2881 u24 24),Z6819,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3668,Z7577,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3727,Z7638,(R u1 Z9 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5103 u26 26),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u40 Z1980 40),Z5955,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2966,Z6844,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z211 1),Z4006,Z7736,(R u1 Z211 1)⟩,⟨Z1343,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1343,Z1343⟩,⟨(R Z2237 u111 111),(R Z6159 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3120,Z6992,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z426 1),(R Z4410 u26 26),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6522,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z7123 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z717,(R Z4652 u106 106),Z717,Z717⟩,⟨Z1765,(R (R Z5767 u36 36) u100 100),Z1765,Z1765⟩,⟨(R (R Z2696 u84 84) u100 100),Z6719,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3524,Z7356,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,Z7659,(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R Z5141 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u40 Z2054 40) u48 48),Z6014,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3009,Z6880,Z3009,Z3009⟩⟩,⟨⟨Z262,(R (R Z4150 u36 36) u100 100),Z7760,Z262⟩,⟨Z1375,(R Z5419 u26 26),Z1375,Z1375⟩,⟨Z2318,Z6278,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z7023,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4476 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1538,Z5661,Z1538,Z1538⟩,⟨(R u113 Z2536 113),(R Z6562 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z7146 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),Z4726,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1880,(R Z5789 u106 106),Z1880,Z1880⟩,⟨(R u113 Z2745 113),(R Z6740 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,(R Z7395 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,Z7682,(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5177 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2138,Z6063,Z2138,Z2138⟩,⟨(R u127 Z3057 127),(R Z6900 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4206 u84 84),(R Z7796 u118 118),(R u86 Z292 86)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R (R Z5522 u26 26) u36 36) u100 100),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2348,Z6339,Z2348,Z2348⟩,⟨Z3210,(R Z7058 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),Z4534,(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5711 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z6619,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R (R Z7172 u74 74) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z4839 u36 36) u100 100),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z1924,(R Z5822 u106 106),Z1924,Z1924⟩,⟨(R u127 Z2840 127),(R Z6777 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,Z7450,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,Z7708,(R u65 Z130 65)⟩,⟨Z1274,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1274,Z1274⟩,⟨Z2154,Z6099,Z2154,Z2154⟩,⟨Z3095,Z6972,Z3095,Z3095⟩⟩,⟨⟨Z353,Z4336,Z7839,Z353⟩,⟨Z1470,(R (R Z5552 u26 26) u106 106),Z1470,Z1470⟩,⟨(R u112 Z2388 112),Z6446,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u63 Z3241 63),(R (R Z7105 u74 74) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R (R Z4588 u36 36) u100 100),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5738,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6682 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,Z7331,Z3458,Z3458⟩⟩,⟨⟨(R u18 Z973 18),(R Z4887 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u40 Z1940 40),Z5860,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2912,Z6825,Z2912,Z2912⟩,⟨Z3691,Z7591,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7642,(R u65 Z19 65)⟩,⟨(R u86 Z1058 86),(R Z5114 u26 26),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5970,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2986,Z6855,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z225 65),(R Z4024 u106 106),Z7742,(R u65 Z225 65)⟩,⟨Z1350,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1350,Z1350⟩,⟨Z2242,(R Z6166 u74 74),Z2242,Z2242⟩,⟨(R u63 Z3127 63),Z6997,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4430 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5616 u36 36) u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6534,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3273 63),(R Z7127 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4666 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1788 u36 36),(R (R (R Z5772 u36 36) u100 100) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6725,Z2700,Z2700⟩,⟨Z3540,Z7361,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,Z7664,(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),(R (R Z5149 u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2102,(R Z6022 u118 118),Z2102,Z2102⟩,⟨(R Z3016 u106 106),(R Z6885 u74 74),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z271 u22 22),Z4160,(R Z7764 u118 118),(R Z271 u22 22)⟩,⟨Z1388,(R Z5447 u106 106),Z1388,Z1388⟩,⟨Z2327,Z6290,Z2327,Z2327⟩,⟨Z3182,Z7028,Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4492,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1544 86),(R (R Z5669 u36 36) u100 100),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2541,Z6571,Z2541,Z2541⟩,⟨Z3324,(R Z7158 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R Z4761 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,(R Z5797 u106 106),Z1894,Z1894⟩,⟨(R Z2775 u22 22),(R Z6745 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3596,Z7422,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,Z7686,(R u1 Z92 1)⟩,⟨Z1248,Z5192,Z1248,Z1248⟩,⟨Z2142,Z6071,Z2142,Z2142⟩,⟨Z3068,Z6921,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4215 u36 36) u84 84) u100 100),(R Z7806 u118 118),(R u15 Z308 15)⟩,⟨Z1424,(R (R (R Z5532 u26 26) u36 36) u100 100),Z1424,Z1424⟩,⟨Z2356,Z6347,Z2356,Z2356⟩,⟨Z3219,(R Z7065 u74 74),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4554 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),(R (R Z5716 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2595 49),Z6627,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3378,Z7297,Z3378,Z3378⟩⟩,⟨⟨Z934,(R Z4852 u106 106),Z934,Z934⟩,⟨(R u40 Z1928 40),Z5835,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2849 127),Z6783,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,Z7478,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3882,Z7718,(R (R Z163 u12 12) u36 36)⟩,⟨Z1286,(R Z5247 u84 84),Z1286,Z1286⟩,⟨Z2191,(R Z6122 u74 74),Z2191,Z2191⟩,⟨Z3101,Z6977,Z3101,Z3101⟩⟩,⟨⟨(R u40 Z368 40),(R Z4370 u26 26),Z7845,(R u40 Z368 40)⟩,⟨Z1480,(R (R Z5569 u26 26) u106 106),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6462,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7109 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z682,Z4604,Z682,Z682⟩,⟨Z1712,(R (R Z5753 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2652,Z6691,Z2652,Z2652⟩,⟨Z3488,Z7335,Z3488,Z3488⟩⟩,⟨⟨Z980,Z4893,Z980,Z980⟩,⟨Z1944,Z5872,Z1944,Z1944⟩,⟨(R u49 Z2930 49),Z6829,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3697,Z7604,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,Z7648,(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5125,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2029 u111 111),Z5989,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2990 u26 26),Z6870,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4123 u84 84),(R Z7746 u118 118),(R u65 Z233 65)⟩,⟨Z1357,(R Z5291 u84 84),Z1357,Z1357⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6246,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3140 63),Z7006,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4448,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u86 Z1528 86),Z5631,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2528 113),Z6546,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R Z7133 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4684,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),(R (R Z5777 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2712 49),Z6730,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3557,Z7383,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,Z7674,(R u1 Z40 1)⟩,⟨Z1174,(R (R Z5154 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2108,Z6027,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R Z6891 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4170,(R Z7768 u118 118),(R u86 Z276 86)⟩,⟨Z1393,(R (R Z5471 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2338,Z6306,Z2338,Z2338⟩,⟨Z3192,(R Z7032 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z555 79),Z4510,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,Z5686,Z1553,Z1553⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6594 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3342,(R Z7163 u74 74),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1901,Z5805,Z1901,Z1901⟩,⟨(R Z2779 u22 22),Z6767,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3615,Z7428,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,Z7692,(R u65 Z115 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5223 u26 26) u84 84),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2146,Z6083,Z2146,Z2146⟩,⟨Z3082,Z6929,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z328 79),(R Z4230 u84 84),Z7814,(R u79 Z328 79)⟩,⟨(R u76 Z1436 76),(R (R (R Z5542 u26 26) u36 36) u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2366,Z6411,Z2366,Z2366⟩,⟨(R Z3227 u118 118),(R Z7071 u74 74),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1643 88),Z5723,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2609 49),Z6663,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,Z7304,Z3412,Z3412⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z4862 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1932,(R Z5840 u106 106),Z1932,Z1932⟩,⟨Z2859,Z6807,Z2859,Z2859⟩,⟨Z3651,Z7487,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3931,Z7723,(R (R Z167 u12 12) u36 36)⟩,⟨Z1321,(R Z5256 u84 84),Z1321,Z1321⟩,⟨Z2217,(R Z6138 u74 74),Z2217,Z2217⟩,⟨Z3111,Z6981,Z3111,Z3111⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4382 u26 26) u36 36) u100 100),(R Z7849 u118 118),(R u88 Z391 88)⟩,⟨Z1493,Z5589,Z1493,Z1493⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6486 u118 118),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 Z3253 127),(R Z7114 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,Z4619,Z689,Z689⟩,⟨(R Z1736 u36 36),(R (R Z5758 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6702 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3495,Z7342,Z3495,Z3495⟩⟩,⟨⟨Z990,(R Z5062 u84 84),Z990,Z990⟩,⟨Z1968,Z5891,Z1968,Z1968⟩,⟨(R u113 Z2946 113),Z6835,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3704,Z7629,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7634,(R u1 Z4 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5072 u84 84),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5947 u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),Z6840,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z3994 u26 26),(R Z7730 u118 118),(R u1 Z199 1)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5265 u84 84),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2229,(R Z6154 u74 74),Z2229,Z2229⟩,⟨Z3117,Z6989,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z415 1),(R Z4398 u26 26),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,Z5607,Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6510,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7119 u74 74),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z705,Z4640,Z705,Z705⟩,⟨(R Z1761 u100 100),(R (R Z5763 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2684,(R Z6711 u118 118),Z2684,Z2684⟩,⟨Z3517,(R Z7351 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,Z7655,(R u65 Z28 65)⟩,⟨(R Z1150 u24 24),Z5135,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z5999,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨Z3002,Z6877,Z3002,Z3002⟩⟩,⟨⟨Z247,Z4142,(R Z7757 u118 118),Z247⟩,⟨Z1366,(R Z5298 u84 84),Z1366,Z1366⟩,⟨Z2295,Z6262,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7013,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4466,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u86 Z1534 86),(R (R Z5653 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2533 113),Z6555,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R Z7142 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4706,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,(R (R Z5786 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z6737 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,Z7391,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3817,Z7679,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1217 88),Z5166,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2133 u106 106),Z6054,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6897 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4199 u26 26) u84 84),Z7793,(R u86 Z287 86)⟩,⟨Z1412,(R (R (R Z5511 u26 26) u36 36) u100 100),Z1412,Z1412⟩,⟨(R Z2344 u111 111),Z6330,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3200,(R Z7053 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z611 76),Z4522,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5708 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6611,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3357,(R Z7169 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R Z4816 u26 26) u36 36) u100 100),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z1920,(R Z5817 u106 106),Z1920,Z1920⟩,⟨(R u63 Z2826 63),Z6774,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,Z7441,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,Z7699,(R u65 Z127 65)⟩,⟨Z1267,(R (R Z5229 u26 26) u84 84),Z1267,Z1267⟩,⟨Z2151,(R Z6094 u118 118),Z2151,Z2151⟩,⟨Z3092,Z6968,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z344 79),(R Z4251 u84 84),Z7836,(R u79 Z344 79)⟩,⟨Z1454,(R (R (R Z5548 u26 26) u36 36) u100 100),Z1454,Z1454⟩,⟨(R u112 Z2376 112),Z6434,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u63 Z3235 63),(R (R Z7080 u74 74) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4580 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6671,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,Z7324,Z3452,Z3452⟩⟩,⟨⟨(R Z967 u84 84),Z4874,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1937 40),Z5854,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u88 Z2892 88),Z6821,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3670,Z7584,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7639,(R u1 Z12 1)⟩,⟨(R u86 Z1051 86),(R Z5104 u26 26),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z1983 40),(R Z5958 u74 74),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2968,Z6845,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z213 1),Z4008,Z7738,(R u1 Z213 1)⟩,⟨Z1344,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1344,Z1344⟩,⟨(R Z2238 u111 111),(R (R Z6161 u74 74) u118 118),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3121,Z6993,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z446 65),(R Z4418 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R (R Z5611 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6523,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R Z7124 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4654 u106 106),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1785,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1785,Z1785⟩,⟨(R (R Z2697 u84 84) u100 100),Z6720,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3536,Z7357,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,Z7661,(R u65 Z32 65)⟩,⟨Z1155,Z5145,Z1155,Z1155⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6015,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R Z3012 u106 106),(R Z6881 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4152 u36 36) u100 100),(R Z7761 u118 118),(R Z268 u22 22)⟩,⟨Z1376,(R (R Z5424 u26 26) u106 106),Z1376,Z1376⟩,⟨Z2319,Z6282,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z7024,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4478,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1539,(R (R Z5663 u36 36) u100 100),Z1539,Z1539⟩,⟨(R u113 Z2537 113),(R Z6563 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z7147 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),Z4730,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1881,Z5794,Z1881,Z1881⟩,⟨(R Z2750 u118 118),(R Z6742 u74 74),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3591,Z7396,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3842,(R Z7683 u118 118),(R (R Z87 u74 74) u82 82)⟩,⟨(R u88 Z1228 88),Z5178,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2139,Z6066,Z2139,Z2139⟩,⟨(R u127 Z3061 127),Z6917,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4210 u84 84),Z7803,(R u86 Z293 86)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5523 u26 26),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2353,(R Z6342 u118 118),Z2353,Z2353⟩,⟨Z3213,(R Z7062 u74 74),Z3213,Z3213⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4544,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1606,(R (R Z5712 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R Z6622 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3373,Z7294,Z3373,Z3373⟩⟩,⟨⟨Z917,Z4844,Z917,Z917⟩,⟨(R u40 Z1925 40),Z5823,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2841 127),Z6778,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,(R Z7451 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z7709,Z139⟩,⟨Z1282,(R Z5238 u84 84),Z1282,Z1282⟩,⟨Z2155,(R Z6106 u74 74),Z2155,Z2155⟩,⟨Z3096,Z6973,Z3096,Z3096⟩⟩,⟨⟨(R u40 Z357 40),Z4340,(R Z7840 u118 118),(R u40 Z357 40)⟩,⟨Z1471,(R Z5558 u26 26),Z1471,Z1471⟩,⟨(R u112 Z2389 112),Z6450,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u63 Z3242 63),(R Z7106 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5740,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6683 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z7332,Z3460,Z3460⟩⟩,⟨⟨(R u18 Z974 18),(R Z4888 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1941,Z5861,Z1941,Z1941⟩,⟨(R u49 Z2920 49),Z6826,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3692,Z7592,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z7644,(R u65 Z20 65)⟩,⟨Z1075,Z5116,Z1075,Z1075⟩,⟨(R (R Z2025 u104 104) u111 111),Z5978,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2987 u26 26),Z6857,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),Z4032,Z7743,(R u65 Z226 65)⟩,⟨Z1351,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1351,Z1351⟩,⟨Z2245,(R Z6167 u74 74),Z2245,Z2245⟩,⟨(R u63 Z3128 63),Z6998,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4436,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5619,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),Z6535,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z7129 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4670 u106 106),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1789 u36 36),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),Z6727,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3542,Z7371,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R Z7665 u118 118),(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2104,(R Z6023 u118 118),Z2104,Z2104⟩,⟨(R Z3017 u106 106),(R Z6886 u74 74),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4162 u106 106),Z7765,(R Z272 u22 22)⟩,⟨Z1389,(R Z5457 u106 106),Z1389,Z1389⟩,⟨Z2328,Z6291,Z2328,Z2328⟩,⟨Z3186,(R Z7029 u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4494,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1545,(R (R Z5670 u36 36) u100 100),Z1545,Z1545⟩,⟨(R u49 Z2542 49),Z6587,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z7159 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4765,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1896,(R Z5801 u106 106),Z1896,Z1896⟩,⟨(R Z2776 u22 22),(R (R Z6746 u74 74) u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3602,Z7423,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R Z7687 u118 118),(R u1 Z102 1)⟩,⟨Z1251,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1251,Z1251⟩,⟨Z2143,Z6078,Z2143,Z2143⟩,⟨Z3071,Z6922,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7807,(R u15 Z314 15)⟩,⟨(R u76 Z1426 76),(R Z5533 u26 26),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2357,Z6402,Z2357,Z2357⟩,⟨Z3222,(R (R Z7066 u74 74) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4556 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,(R Z5718 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2596 49),Z6654,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3380,Z7299,Z3380,Z3380⟩⟩,⟨⟨Z935,(R (R Z4859 u36 36) u100 100),Z935,Z935⟩,⟨Z1929,Z5836,Z1929,Z1929⟩,⟨(R u127 Z2850 127),Z6787,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3645,Z7480,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3884,Z7719,(R Z164 u36 36)⟩,⟨Z1287,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1287,Z1287⟩,⟨Z2210,(R Z6126 u74 74),Z2210,Z2210⟩,⟨Z3105,Z6978,Z3105,Z3105⟩⟩,⟨⟨(R Z374 u24 24),(R Z4372 u26 26),(R Z7846 u118 118),(R Z374 u24 24)⟩,⟨Z1490,(R (R Z5571 u26 26) u106 106),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6470,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7110 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z683,Z4611,Z683,Z683⟩,⟨(R Z1733 u36 36),(R (R (R Z5754 u36 36) u100 100) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2665,(R Z6694 u118 118),Z2665,Z2665⟩,⟨Z3489,Z7338,Z3489,Z3489⟩⟩,⟨⟨(R u18 Z984 18),Z4901,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1955,Z5875,Z1955,Z1955⟩,⟨(R u49 Z2932 49),Z6830,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3699,Z7611,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3745,Z7649,(R u65 Z24 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5127,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u40 Z2033 40),Z5990,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2991 u26 26),Z6871,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4132,Z7747,(R u65 Z237 65)⟩,⟨Z1361,(R (R Z5292 u84 84) u106 106),Z1361,Z1361⟩,⟨(R u112 Z2274 112),Z6250,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3151 127),Z7008,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4450,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1530,(R Z5636 u106 106),Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),(R Z7134 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4686,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1813 u100 100),(R (R Z5778 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2717 49),(R Z6732 u74 74),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3559,Z7385,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3811,Z7675,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1181,(R (R Z5155 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2109,(R Z6030 u74 74),Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6892 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4180,Z7770,(R u86 Z281 86)⟩,⟨Z1394,(R (R Z5472 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2339,Z6310,Z2339,Z2339⟩,⟨Z3194,Z7033,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6595 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3345,(R Z7164 u74 74),Z3345,Z3345⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4775 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5806,Z1911,Z1911⟩,⟨Z2806,Z6768,Z2806,Z2806⟩,⟨Z3616,Z7429,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,Z7693,(R u65 Z116 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5224 u26 26) u84 84),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2147,Z6086,Z2147,Z2147⟩,⟨Z3085,Z6931,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z331 79),(R Z4232 u84 84),(R Z7815 u118 118),(R u79 Z331 79)⟩,⟨(R u76 Z1439 76),(R (R (R Z5543 u26 26) u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2367,Z6414,Z2367,Z2367⟩,⟨(R Z3228 u118 118),(R Z7074 u74 74),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1650 88),(R Z5725 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2610 49),(R Z6666 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7305 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z4863 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1933,(R Z5841 u106 106),Z1933,Z1933⟩,⟨(R u40 Z2862 40),Z6808,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3661,(R Z7488 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3947 u106 106),Z7724,(R u76 Z172 76)⟩,⟨Z1327,(R Z5257 u84 84),Z1327,Z1327⟩,⟨Z2218,(R Z6146 u74 74),Z2218,Z2218⟩,⟨Z3112,Z6982,Z3112,Z3112⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z4384 u26 26) u36 36) u100 100),Z7850,(R (R Z401 u80 80) u104 104)⟩,⟨Z1494,(R Z5591 u106 106),Z1494,Z1494⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z6490,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨(R u127 Z3254 127),(R Z7115 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,Z4620,Z690,Z690⟩,⟨Z1737,(R (R Z5759 u36 36) u100 100),Z1737,Z1737⟩,⟨(R Z2671 u36 36),(R Z6703 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3496,Z7343,Z3496,Z3496⟩⟩,⟨⟨(R Z995 u24 24),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5895,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2947 113),Z6836,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3706,(R Z7630 u118 118),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7635,(R u1 Z5 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5091,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1977,Z5951,Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z6842,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3998,Z7731,(R u1 Z200 1)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5267 u84 84),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2230,(R Z6155 u74 74),Z2230,Z2230⟩,⟨Z3118,(R Z6990 u118 118),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z420 1),(R Z4400 u26 26),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1500,(R (R Z5608 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6514,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R Z7120 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z706,Z4642,Z706,Z706⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5765 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2694 u100 100),(R Z6713 u74 74),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3521,Z7352,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,Z7657,(R u65 Z29 65)⟩,⟨(R Z1151 u24 24),Z5136,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z6006,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨Z3004,Z6878,Z3004,Z3004⟩⟩,⟨⟨Z249,Z4146,Z7758,Z249⟩,⟨Z1369,(R Z5312 u84 84),Z1369,Z1369⟩,⟨Z2300,Z6270,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z7014 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨(R u86 Z1535 86),(R Z5656 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2534 113),Z6558,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7143 u74 74) u118 118),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4708,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R (R Z5787 u36 36) u100 100),Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R Z6738 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,Z7392,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7680 u118 118),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5170,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2134 u106 106),Z6058,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6898 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4200 u26 26) u84 84),(R Z7794 u118 118),(R u86 Z289 86)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5514 u26 26) u106 106),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R Z2345 u111 111),Z6334,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3201,(R Z7056 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z4524,(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5709 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6615,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3359,(R (R Z7170 u74 74) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z4819 u26 26) u106 106),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1922,(R Z5820 u106 106),Z1922,Z1922⟩,⟨(R u127 Z2834 127),Z6775,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3633,Z7445,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,Z7702,(R u65 Z128 65)⟩,⟨Z1268,(R (R Z5234 u26 26) u84 84),Z1268,Z1268⟩,⟨Z2152,(R Z6095 u118 118),Z2152,Z2152⟩,⟨Z3093,Z6970,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z346 79),(R Z4316 u26 26),Z7837,(R u79 Z346 79)⟩,⟨Z1464,(R (R (R Z5549 u26 26) u36 36) u100 100),Z1464,Z1464⟩,⟨(R u112 Z2377 112),Z6438,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3237 63),(R Z7081 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4584 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6675,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,Z7328,Z3455,Z3455⟩⟩,⟨⟨Z969,Z4881,Z969,Z969⟩,⟨(R u40 Z1938 40),Z5855,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u88 Z2903 88),Z6823,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3689,Z7585,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,Z7640,(R u1 Z16 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5105 u26 26) u36 36) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2015,(R Z5959 u74 74),Z2015,Z2015⟩,⟨Z2976,(R Z6846 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z218,(R (R Z4010 u36 36) u100 100),(R Z7739 u118 118),Z218⟩,⟨Z1345,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1345,Z1345⟩,⟨(R Z2240 u111 111),(R (R Z6162 u74 74) u118 118),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3123,Z6995,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,(R (R Z5614 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R Z6526 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R Z7125 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4656 u106 106),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1786 u36 36),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6721,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3538,Z7359,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,Z7662,(R u65 Z34 65)⟩,⟨(R u88 Z1156 88),Z5146,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨(R Z3014 u106 106),Z6882,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z269,Z4156,Z7762,Z269⟩,⟨Z1381,(R Z5436 u106 106),Z1381,Z1381⟩,⟨Z2321,Z6283,Z2321,Z2321⟩,⟨Z3175,(R Z7025 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4484,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u86 Z1540 86),(R (R Z5664 u36 36) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2538 113),Z6566,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,(R (R Z7150 u74 74) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z751 79),(R Z4751 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,Z5795,Z1892,Z1892⟩,⟨Z2767,(R Z6743 u74 74),Z2767,Z2767⟩,⟨Z3594,(R Z7397 u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3843,Z7684,Z88⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5180,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2140,Z6067,Z2140,Z2140⟩,⟨(R u127 Z3062 127),Z6919,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z295,(R Z4211 u84 84),Z7804,Z295⟩,⟨Z1421,(R (R Z5525 u26 26) u106 106),Z1421,Z1421⟩,⟨Z2354,(R Z6343 u118 118),Z2354,Z2354⟩,⟨Z3215,(R Z7063 u74 74),Z3215,Z3215⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),Z4546,(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z1619,(R (R Z5714 u36 36) u100 100),Z1619,Z1619⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6623 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3375,Z7295,Z3375,Z3375⟩⟩,⟨⟨Z922,(R (R Z4849 u36 36) u100 100),Z922,Z922⟩,⟨(R u40 Z1926 40),Z5826,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2846 127),Z6781,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,Z7476,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R Z7710 u118 118),Z141⟩,⟨Z1283,(R (R Z5240 u84 84) u106 106),Z1283,Z1283⟩,⟨Z2156,(R Z6110 u74 74),Z2156,Z2156⟩,⟨Z3097,Z6974,Z3097,Z3097⟩⟩,⟨⟨Z364,(R Z4344 u106 106),Z7841,Z364⟩,⟨Z1478,(R Z5565 u26 26),Z1478,Z1478⟩,⟨(R u112 Z2390 112),Z6454,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3244 63),(R Z7107 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z676,(R Z4596 u106 106),Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5751,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6686,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,Z7333,Z3464,Z3464⟩⟩,⟨⟨Z978,Z4891,Z978,Z978⟩,⟨Z1942,Z5862,Z1942,Z1942⟩,⟨(R u49 Z2921 49),(R Z6827 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3694,Z7594,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7646,(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5117 u36 36) u100 100),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5982,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2988 u26 26),(R Z6861 u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4042,Z7744,(R u65 Z227 65)⟩,⟨Z1355,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1355,Z1355⟩,⟨(R (R Z2263 u36 36) u48 48),Z6234,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3137 63),(R Z6999 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4440,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5623,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2526 113),Z6538,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7131 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4672 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,(R (R Z5774 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6728,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,Z7374,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3799,Z7666,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1162 88),(R (R Z5151 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2105,Z6025,Z2105,Z2105⟩,⟨Z3018,(R Z6889 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R Z273 u22 22),(R Z4164 u106 106),(R Z7766 u118 118),(R Z273 u22 22)⟩,⟨Z1390,(R (R Z5464 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2329,Z6298,Z2329,Z2329⟩,⟨Z3188,Z7030,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),Z4496,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1546 86),(R (R Z5671 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2543 49),Z6590,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7160 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4770 u26 26) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,Z5802,Z1897,Z1897⟩,⟨(R Z2777 u22 22),(R Z6747 u74 74),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3613,Z7424,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,Z7689,(R u1 Z104 1)⟩,⟨Z1254,(R (R Z5215 u84 84) u106 106),Z1254,Z1254⟩,⟨Z2144,Z6079,Z2144,Z2144⟩,⟨Z3073,Z6926,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z317 15),(R Z4218 u84 84),Z7809,(R u15 Z317 15)⟩,⟨(R u76 Z1430 76),(R (R Z5535 u26 26) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2358,Z6406,Z2358,Z2358⟩,⟨(R Z3224 u118 118),(R Z7067 u74 74),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4558 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),Z5719,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),Z6655,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z7301,Z3395,Z3395⟩⟩,⟨⟨Z936,(R (R Z4860 u36 36) u100 100),Z936,Z936⟩,⟨Z1930,Z5837,Z1930,Z1930⟩,⟨(R u127 Z2852 127),Z6790,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3647,Z7485,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3885,Z7720,(R (R Z165 u12 12) u36 36)⟩,⟨Z1315,(R Z5249 u84 84),Z1315,Z1315⟩,⟨Z2212,(R Z6130 u74 74),Z2212,Z2212⟩,⟨Z3106,Z6979,Z3106,Z3106⟩⟩,⟨⟨(R u88 Z382 88),(R Z4376 u26 26),Z7847,(R u88 Z382 88)⟩,⟨Z1491,(R Z5580 u26 26),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6474,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7112 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z685,Z4612,Z685,Z685⟩,⟨(R Z1734 u36 36),(R (R Z5755 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6695 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3491,Z7340,Z3491,Z3491⟩⟩,⟨⟨(R u18 Z985 18),(R Z5060 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1957,Z5879,Z1957,Z1957⟩,⟨(R u113 Z2940 113),Z6831,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3701,Z7622,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R Z7650 u118 118),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z5128 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u40 Z2034 40),Z5991,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2992,(R Z6872 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),(R Z4134 u26 26),Z7754,(R u65 Z238 65)⟩,⟨Z1362,(R (R Z5295 u84 84) u106 106),Z1362,Z1362⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6254,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨(R u127 Z3152 127),Z7010,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4452,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u86 Z1531 86),(R Z5637 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2530 113),Z6550,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7135 u74 74) u118 118),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4690,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1814 u100 100),(R (R Z5780 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2718 49),(R Z6733 u74 74),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3572,Z7387,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7676 u118 118),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5156 u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2121,Z6038,Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z6893 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4182,Z7784,(R u86 Z283 86)⟩,⟨Z1399,Z5487,Z1399,Z1399⟩,⟨Z2340,Z6311,Z2340,Z2340⟩,⟨Z3195,(R Z7034 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4514 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5693,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6599,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R (R Z7165 u74 74) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4777 u84 84) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z5810,Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z6769,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3618,Z7431,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,Z7694,(R u65 Z117 65)⟩,⟨Z1262,(R (R (R (R Z5225 u26 26) u36 36) u84 84) u100 100),Z1262,Z1262⟩,⟨Z2148,Z6087,Z2148,Z2148⟩,⟨Z3086,Z6941,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z334 79),(R Z4234 u84 84),(R Z7817 u118 118),(R u79 Z334 79)⟩,⟨(R Z1442 u84 84),(R (R (R (R Z5544 u26 26) u36 36) u100 100) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2368,Z6418,Z2368,Z2368⟩,⟨(R Z3229 u118 118),(R Z7076 u74 74),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4568 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1655 u80 80),Z5726,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2621 113),(R Z6667 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z7306,Z3418,Z3418⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4865 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,(R Z5842 u106 106),Z1934,Z1934⟩,⟨(R u40 Z2871 40),Z6817,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3663,Z7573,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3967,Z7726,(R u76 Z178 76)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R (R Z5258 u36 36) u84 84) u100 100),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2219,(R Z6147 u74 74),Z2219,Z2219⟩,⟨Z3113,Z6983,Z3113,Z3113⟩⟩,⟨⟨Z406,(R Z4390 u26 26),(R Z7851 u118 118),Z406⟩,⟨Z1495,(R (R Z5598 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),Z6491,(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨(R u127 Z3257 127),(R (R Z7116 u74 74) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,(R Z4624 u106 106),Z691,Z691⟩,⟨Z1757,(R (R Z5760 u36 36) u100 100),Z1757,Z1757⟩,⟨(R Z2672 u36 36),Z6706,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3498,Z7345,Z3498,Z3498⟩⟩,⟨⟨Z1023,(R Z5064 u84 84),Z1023,Z1023⟩,⟨(R Z1972 u104 104),Z5915,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6837 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3716,Z7631,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,Z7637,(R u1 Z8 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5102 u26 26),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u40 Z1978 40),Z5954,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2965,Z6843,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),Z4002,(R Z7732 u118 118),(R u1 Z201 1)⟩,⟨Z1341,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1341,Z1341⟩,⟨(R Z2236 u111 111),(R Z6158 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3119,Z6991,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z424 1),(R Z4404 u26 26),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1503,(R (R Z5609 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6515,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R Z7122 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z707,Z4648,Z707,Z707⟩,⟨(R Z1763 u106 106),(R (R Z5766 u36 36) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2695 u84 84),Z6715,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3522,Z7354,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R Z7658 u118 118),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),(R (R Z5138 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6011,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3006,(R Z6879 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z258,Z4147,Z7759,Z258⟩,⟨Z1371,(R Z5418 u26 26),Z1371,Z1371⟩,⟨Z2317,Z6274,Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z7015,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4474 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1537 86),Z5660,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u113 Z2535 113),Z6559,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z7144 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),Z4722,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1874,(R (R Z5788 u36 36) u100 100),Z1874,Z1874⟩,⟨(R u113 Z2744 113),(R Z6739 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3585,(R Z7393 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7681,(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5171,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2135,Z6062,Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R Z6899 u74 74) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4204 u84 84),Z7795,(R u86 Z290 86)⟩,⟨(R Z1416 u26 26),(R Z5521 u26 26),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2347 u111 111),Z6338,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3209,(R Z7057 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),(R Z4526 u106 106),(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),Z6618,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3366,(R Z7171 u74 74),Z3366,Z3366⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R Z4828 u36 36) u100 100),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z1923,(R Z5821 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6776,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3635,Z7448,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R Z7703 u118 118),(R u65 Z129 65)⟩,⟨Z1273,(R Z5235 u84 84),Z1273,Z1273⟩,⟨Z2153,Z6098,Z2153,Z2153⟩,⟨Z3094,Z6971,Z3094,Z3094⟩⟩,⟨⟨Z349,(R (R Z4330 u36 36) u100 100),(R Z7838 u118 118),Z349⟩,⟨Z1465,(R (R (R Z5550 u26 26) u36 36) u100 100),Z1465,Z1465⟩,⟨(R u112 Z2378 112),(R Z6442 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3239 63),(R Z7101 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4586 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6679,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R Z7330 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u18 Z972 18),(R Z4883 u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u40 Z1939 40),Z5856,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6824,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3690,Z7587,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3733,(R Z7641 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u86 Z1057 86),(R (R Z5108 u26 26) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2016,Z5966,Z2016,Z2016⟩,⟨Z2977,Z6847,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z221 65),Z4016,Z7740,(R u65 Z221 65)⟩,⟨Z1349,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1349,Z1349⟩,⟨(R Z2241 u111 111),(R (R Z6163 u74 74) u118 118),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3124,Z6996,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),Z4426,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5615 u36 36) u100 100),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2521 49),Z6530,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3271 63),(R (R Z7126 u74 74) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4664 u106 106),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1787 u36 36),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6723,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3539,(R Z7360 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z7663,Z35⟩,⟨(R u88 Z1158 88),(R (R Z5148 u36 36) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z6019,Z2084,Z2084⟩,⟨(R Z3015 u106 106),(R Z6883 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z270 u22 22),Z4158,Z7763,(R Z270 u22 22)⟩,⟨Z1382,(R (R Z5444 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2326,(R Z6286 u118 118),Z2326,Z2326⟩,⟨Z3177,Z7026,Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4486 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1543 86),(R (R Z5666 u36 36) u100 100),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2540 113),Z6567,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3322,(R Z7151 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4758 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,(R Z5796 u106 106),Z1893,Z1893⟩,⟨Z2774,(R Z6744 u74 74),Z2774,Z2774⟩,⟨Z3595,Z7420,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R Z7685 u118 118),(R u1 Z91 1)⟩,⟨Z1235,Z5191,Z1235,Z1235⟩,⟨Z2141,Z6070,Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z6920,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4214 u36 36) u84 84) u100 100),Z7805,(R u15 Z302 15)⟩,⟨(R u76 Z1423 76),(R Z5531 u26 26),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2355,Z6346,Z2355,Z2355⟩,⟨Z3216,(R Z7064 u74 74),Z3216,Z3216⟩⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨(R Z1627 u24 24),(R (R Z5715 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,Z6626,Z2594,Z2594⟩,⟨Z3376,Z7296,Z3376,Z3376⟩⟩,⟨⟨Z924,Z4850,Z924,Z924⟩,⟨(R u40 Z1927 40),Z5827,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2847 127),Z6782,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,(R Z7477 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3881,Z7711,(R Z162 u12 12)⟩,⟨Z1285,(R Z5246 u84 84),Z1285,Z1285⟩,⟨Z2189,(R Z6118 u74 74),Z2189,Z2189⟩,⟨Z3099,Z6976,Z3099,Z3099⟩⟩,⟨⟨(R u40 Z366 40),Z4360,(R Z7842 u118 118),(R u40 Z366 40)⟩,⟨Z1479,(R (R Z5566 u26 26) u106 106),Z1479,Z1479⟩,⟨(R Z2399 u106 106),Z6455,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7108 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z677,Z4600,Z677,Z677⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5752,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6687,Z2647,Z2647⟩,⟨Z3465,Z7334,Z3465,Z3465⟩⟩,⟨⟨Z979,Z4892,Z979,Z979⟩,⟨Z1943,Z5866,Z1943,Z1943⟩,⟨(R u49 Z2927 49),Z6828,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3696,Z7596,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7647,(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5120 u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5986,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2989 u26 26),Z6862,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4122 u84 84),Z7745,(R u65 Z232 65)⟩,⟨Z1356,(R Z5283 u84 84),Z1356,Z1356⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6242,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3139 63),Z7000,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z466,(R Z4444 u106 106),Z466,Z466⟩,⟨Z1527,Z5626,Z1527,Z1527⟩,⟨(R u113 Z2527 113),Z6539,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7132 u74 74),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4676,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1810,(R (R Z5776 u36 36) u100 100),Z1810,Z1810⟩,⟨(R u49 Z2707 49),(R Z6729 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z7375 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,Z7673,(R u1 Z39 1)⟩,⟨Z1167,(R (R Z5152 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2107,Z6026,Z2107,Z2107⟩,⟨(R u63 Z3023 63),(R Z6890 u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z275,Z4168,Z7767,Z275⟩,⟨Z1392,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1392,Z1392⟩,⟨Z2330,Z6302,Z2330,Z2330⟩,⟨Z3190,Z7031,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z551 79),Z4506,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1549,(R Z5673 u106 106),Z1549,Z1549⟩,⟨(R u49 Z2544 49),Z6591,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,(R Z7162 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),(R Z4773 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1899,Z5804,Z1899,Z1899⟩,⟨(R Z2778 u22 22),Z6764,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3614,Z7426,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z113,Z3860,Z7691,Z113⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z5222 u26 26) u84 84),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨Z3075,Z6927,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4226 u84 84) u106 106),(R Z7810 u118 118),(R u15 Z320 15)⟩,⟨(R u76 Z1432 76),(R Z5541 u26 26),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2365,Z6410,Z2365,Z2365⟩,⟨(R Z3225 u118 118),(R Z7070 u74 74),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4560 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),Z5722,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z6662,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z7303,Z3397,Z3397⟩⟩,⟨⟨(R Z939 u17 17),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1931,(R Z5838 u106 106),Z1931,Z1931⟩,⟨Z2855,Z6792,Z2855,Z2855⟩,⟨Z3649,(R Z7486 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3886,Z7722,(R (R Z166 u12 12) u36 36)⟩,⟨Z1318,(R (R Z5251 u84 84) u106 106),Z1318,Z1318⟩,⟨Z2214,(R Z6131 u74 74),Z2214,Z2214⟩,⟨Z3110,(R Z6980 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u88 Z385 88),(R Z4378 u26 26),(R Z7848 u118 118),(R u88 Z385 88)⟩,⟨Z1492,(R (R Z5588 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u112 Z2492 112),Z6482,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 Z3252 127),(R Z7113 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,Z4618,Z688,Z688⟩,⟨(R Z1735 u36 36),(R (R Z5756 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2669,Z6699,Z2669,Z2669⟩,⟨Z3493,(R Z7341 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u18 Z986 18),(R Z5061 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1959,(R Z5883 u74 74),Z1959,Z1959⟩,⟨(R u113 Z2943 113),Z6833,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3703,Z7626,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,Z7651,(R u65 Z26 65)⟩,⟨Z1141,(R Z5131 u106 106),Z1141,Z1141⟩,⟨(R u40 Z2040 40),Z5994,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2995,Z6873,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z239 65),Z4138,Z7755,(R u65 Z239 65)⟩,⟨Z1363,(R (R Z5296 u84 84) u106 106),Z1363,Z1363⟩,⟨(R u76 Z2278 76),Z6255,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3153 127),Z7011,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4458,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1532,Z5638,Z1532,Z1532⟩,⟨(R u113 Z2531 113),Z6551,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),(R Z7136 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4700,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),(R (R Z5781 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6735 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,Z7389,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3814,Z7677,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5159,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2130 u106 106),Z6042,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6895 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z284,Z4186,(R Z7785 u118 118),Z284⟩,⟨Z1401,(R Z5509 u26 26),Z1401,Z1401⟩,⟨(R Z2342 u111 111),Z6318,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3197,Z7035,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4516 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5706,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6607,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3352,(R Z7166 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4781 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1918,Z5814,Z1918,Z1918⟩,⟨(R u63 Z2815 63),Z6771,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3619,(R Z7432 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R Z7695 u118 118),(R u65 Z118 65)⟩,⟨Z1264,(R (R Z5226 u26 26) u84 84),Z1264,Z1264⟩,⟨Z2149,Z6090,Z2149,Z2149⟩,⟨Z3087,Z6943,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z335 79),(R Z4242 u84 84),Z7834,(R u79 Z335 79)⟩,⟨Z1447,(R (R (R Z5545 u26 26) u36 36) u100 100),Z1447,Z1447⟩,⟨(R Z2369 u48 48),Z6426,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3232 63),(R Z7078 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4572 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,Z5730,Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z6669,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z7320,Z3420,Z3420⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4866 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1935 40),(R Z5850 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u40 Z2873 40),Z6818,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3665,Z7575,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3978,Z7727,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1336 u82 82),(R Z5259 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2223,(R Z6150 u74 74),Z2223,Z2223⟩,⟨Z3114,Z6986,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4394 u26 26) u106 106),(R Z7852 u118 118),(R u1 Z408 1)⟩,⟨Z1496,Z5599,Z1496,Z1496⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),Z6494,(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨(R u127 Z3259 127),(R Z7117 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z4628,Z694,Z694⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5761 u36 36) u100 100) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2673 u36 36),Z6707,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3506,Z7349,Z3506,Z3506⟩⟩,⟨⟨Z1037,(R (R Z5066 u84 84) u106 106),Z1037,Z1037⟩,⟨(R (R Z1973 u104 104) u118 118),Z5931,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),Z6838,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3718,(R Z7632 u118 118),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30348 ok30348)
