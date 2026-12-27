import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s32944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981874338628845584) (lf 57349) (lf 57349)) (node (lf 1433745) (lf 112162400288808) (lf 1433745) (lf 1433745)) (node (lf 1549304248956297300) (lf 122609640030220) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 8389615707) (lf 1044932977064558604) (lf 8389615707) (lf 8389615707))) (node (node (lf 2885902347) (lf 963875884313002048) (lf 2885902347) (lf 2885902347)) (node (lf 16711688377) (lf 1116988373153251374) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095008) (lf 107764957872170) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657969249) (lf 891794095985967124) (lf 8657969249) (lf 8657969249))) (node (node (lf 1761431) (lf 819734300642836496) (lf 1761431) (lf 1761431)) (node (lf 14430101703) (lf 8265123235300205346880) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860028456) (lf 1044957722384859206) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359031) (lf 9003056034351061729318) (lf 3359031) (lf 3359031))) (node (node (lf 1269903) (lf 783712100156768284) (lf 1269903) (lf 1269903)) (node (lf 184724396556304) (lf 1117012562409111636) (lf 184724396556304) (lf 184724396556304)) (node (lf 68727597867123) (lf 7231871349203642138632) (lf 68727597867123) (lf 68727597867123)) (node (lf 3293533) (lf 101162318233656) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1335435) (lf 100066497314856) (lf 1335435) (lf 1335435)) (node (lf 1089971177395601554) (lf 1008911876090232872) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 122605478952980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 1044943972181000204) (lf 2072701) (lf 2072701))) (node (node (lf 9731956875) (lf 981897979403911246) (lf 9731956875) (lf 9731956875)) (node (lf 2072763) (lf 981884780365381686) (lf 2072763) (lf 2072763)) (node (lf 1990887) (lf 1004411580500721714) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 9003001981259928535060) (lf 3227907) (lf 3227907))) (node (node (lf 101165137297544) (lf 819734302656217104) (lf 101165137297544) (lf 101165137297544)) (node (lf 15570862216) (lf 1135020369486250062) (lf 15570862216) (lf 15570862216)) (node (lf 16846250187) (lf 122609640079442) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 134148204101674) (lf 3506497) (lf 3506497))) (node (node (lf 1319069) (lf 918839887569354780) (lf 1319069) (lf 1319069)) (node (lf 1089988771729391762) (lf 9150593986731289870426) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136355885498596) (lf 9002812823478508863496) (lf 136355885498596) (lf 136355885498596)) (node (lf 3228009) (lf 1098986069003272260) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221568645) (lf 864786796906020910) (lf 13221568645) (lf 13221568645)) (node (lf 65424767508503) (lf 117653516222504) (lf 65424767508503) (lf 65424767508503)) (node (lf 12839366271999406669852) (lf 122605479329812) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975708) (lf 8117315071340380995604) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1543675923) (lf 136352529055828) (lf 1543675923) (lf 1543675923)) (node (lf 1441222253865320504) (lf 981886979388637242) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 958565) (lf 122607895248952) (lf 958565) (lf 958565)) (node (lf 3490067) (lf 9002812839971183280166) (lf 3490067) (lf 3490067))) (node (node (lf 14698111115) (lf 9150449830861283524624) (lf 14698111115) (lf 14698111115)) (node (lf 129206509461643) (lf 1117015866581385312) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 1044956066809110620) (lf 16175194343) (lf 16175194343)) (node (lf 3195211) (lf 9002920932959310135346) (lf 3195211) (lf 3195211))) (node (node (lf 10847144912193109426215) (lf 1135019266753396764) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 64327403610181) (lf 1004400582565707784) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 945830694444744712) (lf 16577781943) (lf 16577781943)) (node (lf 3449251) (lf 1098989367538155594) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 981884785264377910) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651826838) (lf 1135030259721961512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763637916) (lf 1004413778718703654) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056415) (lf 7231952420594004721684) (lf 2056415) (lf 2056415))) (node (node (lf 1220629) (lf 1117015865977405536) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 927847081992372288) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1044942872669577284) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 891803992932794406) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 981863889644453904) (lf 270363) (lf 270363)) (node (lf 7449731147) (lf 8265123242996786741326) (lf 7449731147) (lf 7449731147)) (node (lf 140753663541480) (lf 882780298318807048) (lf 140753663541480) (lf 140753663541480)) (node (lf 3490133) (lf 7453376419664914595896) (lf 3490133) (lf 3490133))) (node (node (lf 7046897705) (lf 8265123215508996046876) (lf 7046897705) (lf 7046897705)) (node (lf 103366625961301253300994070) (lf 105012488142856) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554793) (lf 909808493555515404) (lf 136905775554793) (lf 136905775554793)) (node (lf 3539327) (lf 1099005860212736104) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 1134996725959720976) (lf 155659) (lf 155659)) (node (lf 1974417) (lf 1008906378532012072) (lf 1974417) (lf 1974417)) (node (lf 104575551798932480008470554) (lf 122610311200780) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255266907) (lf 891813885987192844) (lf 8255266907) (lf 8255266907))) (node (node (lf 13624369291) (lf 1116998271643877440) (lf 13624369291) (lf 13624369291)) (node (lf 11585104751532957909034) (lf 7600923349557583544374) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843877) (lf 122609103093802) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 909808494495481876) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642887) (lf 927820693310341136) (lf 14429642887) (lf 14429642887)) (node (lf 14430036103) (lf 8855446067257749012544) (lf 14430036103) (lf 14430036103)) (node (lf 136905372803301) (lf 1099000917913403462) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 1098976173398310954) (lf 3522871) (lf 3522871))) (node (node (lf 1564823) (lf 85767544438812) (lf 1564823) (lf 1564823)) (node (lf 50033618231379) (lf 1135030259721961556) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 747672312182259720) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408225) (lf 9003002001051137835064) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 113260637044776) (lf 1089541) (lf 1089541)) (node (lf 3825623061) (lf 113263388508200) (lf 3825623061) (lf 3825623061)) (node (lf 1810525) (lf 860288693830090772) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 134148203937804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892706443) (lf 1080977173353726030) (lf 13892706443) (lf 13892706443)) (node (lf 2072733) (lf 8043744286519220420662) (lf 2072733) (lf 2072733)) (node (lf 1990851) (lf 1004423675128807474) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 801731996492840998) (lf 3326211) (lf 3326211))) (node (node (lf 1946378259) (lf 9297978747454954586128) (lf 1946378259) (lf 1946378259)) (node (lf 12175328519692063694914) (lf 131955086458964) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 115455969452114) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 828760193877082162) (lf 3195205) (lf 3195205))) (node (node (lf 1843361) (lf 8043645193033766928412) (lf 1843361) (lf 1843361)) (node (lf 48933972369477) (lf 9150666047623862812768) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147507) (lf 7748461248061741924360) (lf 8121147507) (lf 8121147507)) (node (lf 3195245) (lf 9003056050843736145988) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1543577607) (lf 981880387217866798) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407855638) (lf 136347495596072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 1044957719029415956) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 801722100888190996) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 1008923975214694486) (lf 5570453523) (lf 5570453523)) (node (lf 17248559289) (lf 8043744288718243676218) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 122607895412792) (lf 16443547845) (lf 16443547845)) (node (lf 3227927) (lf 7748461264554416341030) (lf 3227927) (lf 3227927))) (node (node (lf 10477894764999764770828) (lf 963882480107700240) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8634004080183119200394) (lf 1135043459230433400) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 1098999263142862940) (lf 16040943791) (lf 16040943791)) (node (lf 3490127) (lf 1098976173398622258) (lf 3490127) (lf 3490127))) (node (node (lf 100617059360903) (lf 8265069172313467502620) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995510293) (lf 1004411577682149384) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295513) (lf 74774039166984) (lf 66528440295513) (lf 66528440295513)) (node (lf 3219847) (lf 115455969394770) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541129293831) (lf 1116992774085738550) (lf 22541129293831) (lf 22541129293831)) (node (lf 3825655849) (lf 9150404811357684154414) (lf 3825655849) (lf 3825655849)) (node (lf 778331) (lf 1044940128051331110) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 828743701202665492) (lf 2023615) (lf 2023615))) (node (node (lf 10182981046450943836164) (lf 1135043456478969976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11953940565910645915652) (lf 8855365002464456196160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 122608700719172) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 9002920926362240368678) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 1134986279256752144) (lf 221199) (lf 221199)) (node (lf 113813078204559) (lf 8855446074954330406990) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 666607514460258312) (lf 7718199347) (lf 7718199347)) (node (lf 3490135) (lf 9002902921859335503928) (lf 3490135) (lf 3490135))) (node (node (lf 1342130966965370923) (lf 8855446047466539712540) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 999917328870719638) (lf 1099000913752653832) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283577) (lf 1044916484389896204) (lf 141303956283577) (lf 141303956283577)) (lf 783715955024183312)))) (node (node (node (node (lf 1204357) (lf 837759151358033948) (lf 1204357) (lf 1204357)) (node (lf 3959840787) (lf 1008908577555300392) (lf 3959840787) (lf 3959840787)) (node (lf 121510733439179) (lf 7248535564) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 990893079265738764) (lf 16980599003) (lf 16980599003))) (node (node (lf 9887580933094851559428) (lf 13691805780) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16845856947) (lf 9150449851752004452406) (lf 16845856947) (lf 16845856947)) (node (lf 942187) (lf 127558314950698) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 8560235087493820203028) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416376969) (lf 1080943082922639376) (lf 12416376969) (lf 12416376969)) (node (lf 13356277897) (lf 9298239982621621616704) (lf 13356277897) (lf 13356277897)) (node (lf 1117024664621465828) (lf 990902975072010314) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473723) (lf 1044936275599491114) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140627507527822) (lf 1080949679992406044) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020456222141603906) (lf 8265123247394833252438) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389566565) (lf 1044909887320309768) (lf 8389566565) (lf 8389566565)) (node (lf 3162467) (lf 9002902928456405270596) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630585349) (lf 119857706909736) (lf 4630585349) (lf 4630585349)) (node (lf 7852154901) (lf 131955086458920) (lf 7852154901) (lf 7852154901)) (node (lf 68725718605909) (lf 1004410478975811604) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824900700) (lf 134148204101644) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 7600842263877932630150) (lf 117660831105108) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516151) (lf 918839889582620730) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 122607492759602) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 1098969576328478758) (lf 3293449) (lf 3293449))) (node (node (lf 6107389979) (lf 8043618164838932889616) (lf 6107389979) (lf 6107389979)) (node (lf 120410416455883) (lf 1080981572004216918) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868452) (lf 120952655151192) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342661) (lf 9002839868166017318962) (lf 3342661) (lf 3342661))) (node (node (lf 1466531) (lf 9298023790048298139676) (lf 1466531) (lf 1466531)) (node (lf 64327672045651) (lf 122610311200831) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 828737105475076104) (lf 7986667575) (lf 7986667575)) (node (lf 3285391) (lf 945864779305205830) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 1135002774548742190) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669491) (lf 1080981565829988392) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218701) (lf 1098959680724262932) (lf 139103322218701) (lf 139103322218701)) (node (lf 115457138689183988937637950) (lf 1098959680723828756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013707411) (lf 1117010368419266646) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 9298167921729048674362) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1004411581708681284) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 828753598149492774) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875768844) (lf 1117004867438575632) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 120960038027460) (lf 1080977167783460942) (lf 120960038027460) (lf 120960038027460)) (node (lf 8855513644349823500462) (lf 1099005860212703327) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260753) (lf 9003056040948131495986) (lf 3260753) (lf 3260753))) (node (node (lf 1035923583015338118) (lf 981870486714220572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726248130400518164) (lf 1004418174752014344) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926621024345) (lf 1044909887589253128) (lf 70926621024345) (lf 70926621024345)) (node (lf 3441021) (lf 1098993765584830546) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1188972292932182020) (lf 107214866645050) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 66524279136297) (lf 112161863663662) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 91266713640998) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 9002839851673342902292) (lf 2105473) (lf 2105473))) (node (node (lf 1237015) (lf 918820095554453520) (lf 1237015) (lf 1237015)) (node (lf 15369543813) (lf 1008911876090396736) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642343) (lf 909835982755938374) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326251) (lf 9002956955159259398182) (lf 3326251) (lf 3326251))) (node (node (lf 778255) (lf 8265123208911926280208) (lf 778255) (lf 778255)) (node (lf 1071978770998050958) (lf 9298239990318203011150) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 7453151213295266594824) (lf 16443662515) (lf 16443662515)) (node (lf 3277145) (lf 9002920936257845018680) (lf 3277145) (lf 3277145))) (node (node (lf 11142328850567594852366) (lf 112161863352360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348821) (lf 122606686879756) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 828753594659684364) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 878307490117713936)))) (node (node (node (node (lf 1204359) (lf 89620667334684) (lf 1204359) (lf 1204359)) (node (lf 133602945163411) (lf 927847081589604392) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 860278798225293332) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 945863679390810124) (lf 16846250203) (lf 16846250203))) (node (node (lf 1206980094371930116) (lf 123158994116704) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1581243) (lf 1080976072969682998) (lf 1581243) (lf 1581243)) (node (lf 1990885) (lf 134155384815658) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 81371108933652) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12416458889) (lf 783705505637187600) (lf 12416458889) (lf 12416458889)) (node (lf 13289160840) (lf 981897982155374670) (lf 13289160840) (lf 13289160840)) (node (lf 7315742763) (lf 111057922941002) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 1098989367538040874) (lf 3375425) (lf 3375425))) (node (node (lf 6509830173) (lf 819740899725983772) (lf 6509830173) (lf 6509830173)) (node (lf 133605092909203) (lf 8855446079352376918102) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 7305712368694143107080) (lf 139104933028069) (lf 139104933028069)) (node (lf 3424615) (lf 9002956971651933814852) (lf 3424615) (lf 3424615)))) (node (node (node (lf 172037) (lf 136350381572136) (lf 172037) (lf 172037)) (node (lf 1387172460663029780) (lf 963883575726948392) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 53332555767837) (lf 1004413777510744084) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 7231871355800711905300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1140957193) (lf 123158389325908) (lf 1140957193) (lf 1140957193)) (node (lf 1564855) (lf 112162668970042) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1004411580903374904) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 801731999043043366) (lf 3244301) (lf 3244301))) (node (node (lf 14698127515) (lf 7896071233846752313360) (lf 14698127515) (lf 14698127515)) (node (lf 120410282221707) (lf 1080983771027472474) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 7248535640) (lf 7584210991) (lf 7584210991)) (node (lf 3260743) (lf 8560181060790966075442) (lf 3260743) (lf 3260743))) (node (node (lf 1368103) (lf 981896879422521372) (lf 1368103) (lf 1368103)) (node (lf 64327135158293) (lf 1004384089891045384) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 8560172030501967134728) (lf 16712130743) (lf 16712130743)) (node (lf 3252619) (lf 1044943972449714246) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 927841589735833654) (lf 13355786375) (lf 13355786375)) (node (lf 135801968418983) (lf 1080983764853276712) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520908) (lf 860288695038050342) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105567) (lf 801722103438393364) (lf 2105567) (lf 2105567))) (node (node (lf 12013756563) (lf 1080983768276009050) (lf 12013756563) (lf 12013756563)) (node (lf 1614019) (lf 1008918479602712640) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118569510) (lf 107758515585092) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195173) (lf 8117450189224807006246) (lf 3195173) (lf 3195173))) (node (node (lf 10805813397) (lf 8265069165716397735952) (lf 10805813397) (lf 10805813397)) (node (lf 120960038027460) (lf 8265105228598277226574) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584194665) (lf 134155384815724) (lf 7584194665) (lf 7584194665)) (node (lf 3195219) (lf 8117450199120411656248) (lf 3195219) (lf 3195219))) (node (node (lf 2751782921) (lf 1134992876326518812) (lf 2751782921) (lf 2751782921)) (node (lf 65426915254343) (lf 1004423672310235144) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 801722100888010764) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3383707) (lf 1099005860212703320) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 112163273834560) (lf 1138699) (lf 1138699)) (node (lf 66524816023593) (lf 963865983540953134) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321753) (lf 1099000915765919782) (lf 6510321753) (lf 6510321753)) (node (lf 8658067521) (lf 8560172037099036901396) (lf 8658067521) (lf 8658067521))) (node (node (lf 10256777044238822162438) (lf 8264843985735028801552) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027736550504854511682) (lf 8043744292016778559552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108807751488355205487820840) (lf 122608834773062) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522863) (lf 1098969576328855590) (lf 3522863) (lf 3522863))) (node (node (lf 1319055) (lf 9150593946049359642640) (lf 1319055) (lf 1319055)) (node (lf 6510206993) (lf 1117010363385823316) (lf 6510206993) (lf 6510206993)) (node (lf 16846315699) (lf 666607518889443336) (lf 16846315699) (lf 16846315699)) (node (lf 3440987) (lf 945857084065988664) (lf 3440987) (lf 3440987))) (node (node (lf 16040452239) (lf 981880382318559272) (lf 16040452239) (lf 16040452239)) (node (lf 12691900407449987498068) (lf 107758515421196) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1153058410180968632) (lf 828760191729549324) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 79170474893328))))) (node (node (node (node (node (lf 90117) (lf 1008895936393117712) (lf 90117) (lf 90117)) (node (lf 1974447) (lf 927841584031383592) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 6376062988) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 97863783038988) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033517067) (lf 1008911880586788928) (lf 5033517067) (lf 5033517067)) (node (lf 136352328261814) (lf 1135002771931168814) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564941984) (lf 107758515421226) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 8117459186528457113620) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 837748699420753936) (lf 12282159251) (lf 12282159251)) (node (lf 15503843527) (lf 8855419045659984740416) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 108858899685446) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 1098969576329019430) (lf 3408183) (lf 3408183))) (node (node (lf 1564827) (lf 837755296490520604) (lf 1564827) (lf 1564827)) (node (lf 184725470298128) (lf 1135026961187029076) (lf 184725470298128) (lf 184725470298128)) (node (lf 66528306159701) (lf 747672310840082440) (lf 66528306159701) (lf 66528306159701)) (node (lf 3342685) (lf 1098979471933505592) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1335443) (lf 102265520603176) (lf 1335443) (lf 1335443)) (node (lf 1089973376418857106) (lf 1080969471201902632) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 801722103908155412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 115454627168268) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731956871) (lf 1008919577168183374) (lf 9731956871) (lf 9731956871)) (node (lf 16980074653) (lf 1008906378532257846) (lf 16980074653) (lf 16980074653)) (node (lf 1892547) (lf 1004413779524010034) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 1044916484659019796) (lf 3252619) (lf 3252619))) (node (node (lf 101165808402568) (lf 8264961079325340647440) (lf 101165808402568) (lf 101165808402568)) (node (lf 1663051) (lf 117661435084884) (lf 1663051) (lf 1663051)) (node (lf 137454927306954) (lf 1004423677276291154) (lf 137454927306954) (lf 137454927306954)) (node (lf 3522881) (lf 7231952437086679138354) (lf 3522881) (lf 3522881))) (node (node (lf 15100813469) (lf 7600923335263932383260) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970752647314) (lf 9298167939321234718810) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754148) (lf 7231952413996934955016) (lf 138554908754148) (lf 138554908754148)) (node (lf 3309929) (lf 8560280149878373056580) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221666949) (lf 112161864310830) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 119852807913512) (lf 65424633159703) (lf 65424633159703)) (node (lf 12839492374438441861148) (lf 990873288258060308) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056887) (lf 8560036929110215540756) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 138546787287107) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705568800) (lf 1008908577555513402) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 827461) (lf 1004423675531460664) (lf 827461) (lf 827461)) (node (lf 3227925) (lf 7231952430489609371686) (lf 3227925) (lf 3227925))) (node (node (lf 14698373275) (lf 9298023783451228373008) (lf 14698373275) (lf 14698373275)) (node (lf 129207314768011) (lf 1135030265090900064) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194319) (lf 1044957723861254236) (lf 16175194319) (lf 16175194319)) (node (lf 3244363) (lf 9002956961756329164850) (lf 3244363) (lf 3244363))) (node (node (lf 10847144907794660253702) (lf 927827290783072284) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933972254741) (lf 860288693024784392) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 8117513223126915891208) (lf 16577650871) (lf 16577650871)) (node (lf 3506553) (lf 9003056054142271029322) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13356032135) (lf 1008906383028650038) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 1117024657037197352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232406172) (lf 1004418176765280294) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056383) (lf 7305739396888977145876) (lf 2056383) (lf 2056383))) (node (node (lf 1946329107) (lf 1135030262339436640) (lf 1946329107) (lf 1946329107)) (node (lf 1459221260487139394) (lf 7896134310629814681664) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911047) (lf 1044957722250641476) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 9002902911963730853926) (lf 3211559) (lf 3211559))) (node (node (lf 270359) (lf 1008885487811330064) (lf 270359) (lf 270359)) (node (lf 7449731143) (lf 8855419053356566134862) (lf 7449731143) (lf 7449731143)) (node (lf 1990771) (lf 1044909887320064008) (lf 1990771) (lf 1990771)) (node (lf 3359063) (lf 891813887195267128) (lf 3359063) (lf 3359063))) (node (node (lf 7046766601) (lf 8855419025868775440412) (lf 7046766601) (lf 7046766601)) (node (lf 103367511432038939215151126) (lf 74774039224328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 945837291111350284) (lf 136905775554745) (lf 136905775554745)) (lf 100066497421366)))) (node (node (node (node (lf 9518817189505810874372) (lf 89620666974236) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 131954281660560) (lf 1080963973643681832) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961242) (lf 127550328922124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 909828284765110284) (lf 8255135803) (lf 8255135803))) (node (node (lf 111061010333835) (lf 1135012670153392192) (lf 111061010333835) (lf 111061010333835)) (node (lf 11585104751532957909018) (lf 864791189650931766) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876645) (lf 122609640030250) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 8560199058696801173524) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429905047) (lf 79170474672144) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 9150593972437638709312) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145189) (lf 1004418179181199434) (lf 16175145189) (lf 16175145189)) (node (lf 3359035) (lf 882806686598234154) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 963856087935942684) (lf 1826967) (lf 1826967)) (node (lf 63228026200147) (lf 1117024657037197396) (lf 63228026200147) (lf 63228026200147)) (node (lf 8389599349) (lf 9002758780282980319240) (lf 8389599349) (lf 8389599349)) (node (lf 3440993) (lf 1044936275868319800) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 10939433000) (lf 872488965) (lf 872488965)) (node (lf 7852204083) (lf 13690896424) (lf 7852204083) (lf 7852204083)) (node (lf 53332555817045) (lf 1004403881905946644) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227619436) (lf 1098999263142838284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11745222791) (lf 1117005968225271886) (lf 11745222791) (lf 11745222791)) (node (lf 138551351525532) (lf 8265123229802647207990) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990819) (lf 1044932977064927282) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 828753594659717158) (lf 3178761) (lf 3178761))) (node (node (lf 3959660571) (lf 7084387473004291375120) (lf 3959660571) (lf 3959660571)) (node (lf 12175256455500754599946) (lf 136353133035604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639371844329750628) (lf 122609640243282) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227973) (lf 8117396152626348228658) (lf 3227973) (lf 3227973))) (node (node (lf 15100813457) (lf 8265006121918684200988) (lf 15100813457) (lf 15100813457)) (node (lf 64327403610195) (lf 9298240000213807661152) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147495) (lf 828737104132898824) (lf 8121147495) (lf 8121147495)) (node (lf 3244397) (lf 1098986069003436100) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617319431) (lf 1008901984982138926) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407757334) (lf 138546787287080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766861) (lf 105013293449236) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007711) (lf 828743699055067156) (lf 1007711) (lf 1007711))) (node (node (lf 82814444134824463330082835) (lf 1008923977362178134) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1581217) (lf 8265105217603160948794) (lf 1581217) (lf 1581217)) (node (lf 134155989721284) (lf 1098979471933562936) (lf 134155989721284) (lf 134155989721284)) (node (lf 3375389) (lf 828753596807315494) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875818004) (lf 981896878617214992) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8634058123378647646346) (lf 963883575726997582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 1099000919389798492) (lf 16040911055) (lf 16040911055)) (node (lf 3178833) (lf 8560280139982768406578) (lf 3178833) (lf 3178833))) (node (node (lf 127005875364007) (lf 8855364982673246896156) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327672045589) (lf 909801897895477256) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 1098953083654438920) (lf 66528306077785) (lf 66528306077785)) (node (lf 3375485) (lf 1098993765584666706) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1188959098322862084) (lf 1135007172595253302) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8120639543) (lf 864786791604420654) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 1044926379995160614) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 8117396136133673811988) (lf 1958111) (lf 1958111))) (node (node (lf 10537312403) (lf 1135043458626453624) (lf 10537312403) (lf 10537312403)) (node (lf 11953940565910645915652) (lf 9150512907644345892928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 1098986074036666436) (lf 15503777959) (lf 15503777959)) (node (lf 3195179) (lf 8117513239619590307878) (lf 3195179) (lf 3195179))) (node (node (lf 778267) (lf 8265105194513416765456) (lf 778267) (lf 778267)) (node (lf 131405532684431) (lf 9150593980134220103758) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 6567707497755597504520) (lf 16577896691) (lf 16577896691)) (node (lf 3178841) (lf 909828285704781880) (lf 3178841) (lf 3178841))) (node (node (lf 1342130966160039946) (lf 9150593952646429409308) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1108007568553951382) (lf 105013292728332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 81371108376588) (lf 136905641238713) (lf 136905641238713)) (lf 819744752043212816)))) (node (node (node (node (lf 1335429) (lf 864780749122306076) (lf 1335429) (lf 1335429)) (node (lf 7718002739) (lf 1080966172666970152) (lf 7718002739) (lf 7718002739)) (node (lf 138003542139091) (lf 134153237331980) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 1044936275599491084) (lf 16980598971) (lf 16980598971))) (node (node (lf 1206973497100812292) (lf 117661435977814) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16845856923) (lf 927853685638807606) (lf 16845856923) (lf 16845856923)) (node (lf 13060808272824844976194) (lf 14966161450) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17248952545) (lf 9002956945263654748180) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805747849) (lf 1116971880478474256) (lf 10805747849) (lf 10805747849)) (node (lf 15637995657) (lf 9298276011418640646208) (lf 15637995657) (lf 15637995657)) (node (lf 1925227) (lf 1004423676739420234) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 101162317971498) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 1116978477548240924) (lf 1318945) (lf 1318945)) (node (lf 102158438002440724053245970) (lf 8855419057754612645974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566549) (lf 1098953083654062088) (lf 8389566549) (lf 8389566549)) (node (lf 3228003) (lf 945863679793578052) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1409392645) (lf 123156241842216) (lf 1409392645) (lf 1409392645)) (node (lf 466965) (lf 136353133035560) (lf 466965) (lf 466965)) (node (lf 51133398294557) (lf 891794096455729172) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 747678904822841364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1187857) (lf 119857706909780) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 8043645209526441345082) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1099000916571226162) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 6789203551122010554406) (lf 3326217) (lf 3326217))) (node (node (lf 10537361555) (lf 918839886764048400) (lf 10537361555) (lf 10537361555)) (node (lf 129206509478091) (lf 1117010369023246422) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 122610311200856) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 8560172053591711318066) (lf 3162439) (lf 3162439))) (node (node (lf 335877) (lf 927853683893977116) (lf 335877) (lf 335877)) (node (lf 51132995624981) (lf 12818677855) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 9002839845076273135624) (lf 16712130803) (lf 16712130803)) (node (lf 3457393) (lf 9002956972751445442630) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9597689991) (lf 837769597188259894) (lf 9597689991) (lf 9597689991)) (node (lf 101717107859607) (lf 1117010363385823272) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890863261) (lf 1099000914557960212) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105595) (lf 6789203541226405904404) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 1135024764781297750) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 927853686309896256) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1004413780731969604) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 9002839861568947552294) (lf 3359007) (lf 3359007))) (node (node (lf 10537361557) (lf 1135019265948090384) (lf 10537361557) (lf 10537361557)) (node (lf 120960038027460) (lf 1117005965339295822) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974385) (lf 1099005867393450088) (lf 1974385) (lf 1974385)) (node (lf 3293521) (lf 1098976173398786098) (lf 3293521) (lf 3293521))) (node (node (lf 1035927981061849222) (lf 1008892084881096732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1761367) (lf 74773166751752) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 9003056017858387312648) (lf 66527500640313) (lf 66527500640313)) (node (lf 3506557) (lf 1044956066809086040) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122439) (lf 981886984287633466) (lf 1122439) (lf 1122439)) (node (lf 4362543145) (lf 1008918478394753070) (lf 4362543145) (lf 4362543145)) (node (lf 1827031) (lf 122606687453222) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 7748515297854340235284) (lf 8658067577) (lf 8658067577))) (node (node (lf 3691175955) (lf 7600761199080276983824) (lf 3691175955) (lf 3691175955)) (node (lf 1026932878448541828) (lf 1080969471202066496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243881) (lf 1004413780866187334) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359023) (lf 990883183661350950) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614215221262) (lf 8855419019271705673744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998018190) (lf 981902372551442516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 666607517547266056) (lf 16577880275) (lf 16577880275)) (node (lf 3293529) (lf 945857082723811384) (lf 3293529) (lf 3293529))) (node (node (lf 11142328850567594819598) (lf 927837185984806952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426882133) (lf 105015306240012) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284664) (lf 909818389160312844) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 112161125957648)))) (node (node (node (node (lf 1335431) (lf 107212853379100) (lf 1335431) (lf 1335431)) (node (lf 133603213598867) (lf 105558753935400) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855819) (lf 1004393986301149204) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 107758045659148) (lf 16846250171) (lf 16846250171))) (node (node (lf 1171471) (lf 131955086876784) (lf 1171471) (lf 1171471)) (node (lf 12953542813) (lf 1117004869988712502) (lf 12953542813) (lf 12953542813)) (node (lf 1876163) (lf 1004403883919212594) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1098959680724205588) (lf 3162371) (lf 3162371))) (node (node (lf 828750302433935496) (lf 6863008529720864587792) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 127556637982856) (lf 1008919579919646798) (lf 127556637982856) (lf 127556637982856)) (node (lf 8255266859) (lf 1098989367538212938) (lf 8255266859) (lf 8255266859)) (node (lf 3408193) (lf 134148203937834) (lf 3408193) (lf 3408193))) (node (node (lf 4362346513) (lf 8264961085922410414108) (lf 4362346513) (lf 4362346513)) (node (lf 133605361344659) (lf 9150593984532266614870) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 801715506368626696) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3506535) (lf 990899676335767620) (lf 3506535) (lf 3506535)))) (node (node (node (lf 4630683653) (lf 138549404860456) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 1008919572671741992) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 945837291984273428) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050869) (lf 7453232284685629177876) (lf 17249050869) (lf 17249050869))) (node (node (lf 10035172900632860393480) (lf 131952334995540) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1564847) (lf 1008918479200059450) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1004413779926663224) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 8117369124431514189862) (lf 3293453) (lf 3293453))) (node (node (lf 12550627475) (lf 8043645186436697161744) (lf 12550627475) (lf 12550627475)) (node (lf 129206375243915) (lf 1117012568046501978) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449927727) (lf 14966161496) (lf 7449927727) (lf 7449927727)) (node (lf 3293511) (lf 9002902918560800620594) (lf 3293511) (lf 3293511))) (node (node (lf 30239724216359) (lf 1008918477186793500) (lf 30239724216359) (lf 30239724216359)) (node (lf 51133264076869) (lf 860278797419986952) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 882780301003620360) (lf 16577880279) (lf 16577880279)) (node (lf 3375481) (lf 9003056051943247773766) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208351879) (lf 100066497560630) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 1117012562409111592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197264028) (lf 1004403883113906214) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105535) (lf 8560090972305744085012) (lf 2105535) (lf 2105535))) (node (node (lf 14161240211) (lf 1117012567442522202) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 1080976073640771648) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 122608700555332) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 8560172046994641551398) (lf 3227941) (lf 3227941))) (node (node (lf 14832378013) (lf 9150512881256066826256) (lf 14832378013) (lf 14832378013)) (node (lf 14765629636) (lf 8855401038958056620110) (lf 14765629636) (lf 14765629636)) (node (lf 13577380161132323242088) (lf 666607512983797768) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277139) (lf 8560172056890246201400) (lf 3277139) (lf 3277139))) (node (node (lf 7046766631) (lf 8265105201110486532124) (lf 7046766631) (lf 7046766631)) (node (lf 65426781003847) (lf 1044940126038065160) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643491687329514818043960) (lf 828743699054886924) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 3408255) (lf 134148204101720) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2885787659) (lf 927847087293972544) (lf 2885787659) (lf 2885787659)) (node (lf 12953526455) (lf 981880382318870574) (lf 12953526455) (lf 12953526455)) (node (lf 8657838169) (lf 105015306240042) (lf 8657838169) (lf 8657838169)) (node (lf 8658034801) (lf 882786898073387028) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237139) (lf 8855139796094808195088) (lf 1237139) (lf 1237139)) (node (lf 12027664488512300269574) (lf 8265105220901695832128) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 990900776048754758) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375413) (lf 8560280133385698639910) (lf 3375413) (lf 3375413))) (node (node (lf 1564833) (lf 9298167898639304491024) (lf 1564833) (lf 1564833)) (node (lf 7583948817) (lf 1135024762163740756) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 9002677715489687502856) (lf 16309182643) (lf 16309182643)) (node (lf 3490139) (lf 9002956965054864048184) (lf 3490139) (lf 3490139))) (node (node (lf 131403384938639) (lf 1008901980485435432) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549291054346977364) (lf 122608700391436) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056315) (lf 882803388063301644) (lf 2056315) (lf 2056315)) (lf 107212048072720))))) (node (node (node (node (node (lf 548869) (lf 1080953530431176720) (lf 548869) (lf 548869)) (node (lf 1581201) (lf 100061195714600) (lf 1581201) (lf 1581201)) (node (lf 51133398278219) (lf 14965997580) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 1098976173398310924) (lf 8255332443) (lf 8255332443))) (node (node (lf 80396297311661228071944203) (lf 1080969474624847936) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1531963) (lf 8265123225404600696878) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 122608700391466) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 8560181044298291658772) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642899) (lf 864770297587630096) (lf 14429642899) (lf 14429642899)) (node (lf 13893165191) (lf 9150566950839874437184) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 122608834936902) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 828760191729549354) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 864776894657396764) (lf 1826971) (lf 1826971)) (node (lf 184725470445584) (lf 1080987063388209236) (lf 184725470445584) (lf 184725470445584)) (node (lf 8121131123) (lf 8117315064743311228936) (lf 8121131123) (lf 8121131123)) (node (lf 3318163) (lf 8560280143281303289912) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 105564055535656) (lf 1597587) (lf 1597587)) (node (lf 8929061901273685835922) (lf 1116998268757737512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 1004400583371014164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 1098993765584617484) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892722831) (lf 1008919579315667022) (lf 13892722831) (lf 13892722831)) (node (lf 1581213) (lf 1080963973643927606) (lf 1581213) (lf 1581213)) (node (lf 1892515) (lf 1004418177570586674) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 9003056024455457079316) (lf 3285391) (lf 3285391))) (node (node (lf 101165808386184) (lf 8855256889685120040976) (lf 101165808386184) (lf 101165808386184)) (node (lf 58829979639883) (lf 119860458373204) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930667) (lf 1044950569250971730) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 7305739413381651562546) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 864776895999770652) (lf 1319057) (lf 1319057)) (node (lf 8929206034056095482002) (lf 9298239996915272777818) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138555110105316) (lf 7305739390291907379208) (lf 138555110105316) (lf 138555110105316)) (node (lf 3342697) (lf 9003002007648207601732) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1105927) (lf 95668451049518) (lf 1105927) (lf 1105927)) (node (lf 93694038668630720082395158) (lf 123151745450024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890977997) (lf 1004423673115541524) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056863) (lf 747678909252026388) (lf 1056863) (lf 1056863))) (node (node (lf 5570207763) (lf 138551552344148) (lf 5570207763) (lf 5570207763)) (node (lf 1441222253865320480) (lf 1080966172667183162) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443580645) (lf 1044957721445335096) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 7305739406784581795878) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 927853683088670736) (lf 1286173) (lf 1286173)) (node (lf 8634058124478226456770) (lf 1117024662674407536) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 120953527591004) (lf 16175194287) (lf 16175194287)) (node (lf 3293515) (lf 990889780731117618) (lf 3293515) (lf 3293515))) (node (node (lf 10847144912192706764806) (lf 7896134290838605381660) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 64327403610133) (lf 882780300131205128) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 9002956938666584981512) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3539321) (lf 1098989367538319434) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7305658333200028598407) (lf 1008913531129298998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515577) (lf 1135039055815114792) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 122606687289382) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 7453313349478921994260) (lf 2023663) (lf 2023663))) (node (node (lf 5704491029) (lf 1135030264486920288) (lf 5704491029) (lf 5704491029)) (node (lf 1459212463387459588) (lf 8043708263219759530048) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911015) (lf 107764958199876) (lf 16040911015) (lf 16040911015)) (node (lf 3375401) (lf 8560199068592405823526) (lf 3375401) (lf 3375401))) (node (node (lf 778273) (lf 1080943082922999824) (lf 778273) (lf 778273)) (node (lf 100949364644899552838074382) (lf 9150566958536455831630) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679251) (lf 1098953083653816328) (lf 7852679251) (lf 7852679251)) (node (lf 3408215) (lf 8560181064089500958776) (lf 3408215) (lf 3408215))) (node (node (lf 10920940896786378440712) (lf 9150566931048665137180) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804116164807) (lf 122604674187272) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 81369766199308) (lf 136905775456441) (lf 136905775456441)) (lf 734172510832263184)))) (node (node (node (node (lf 1106053) (lf 783715955829489692) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 1116992771199516712) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 127558314950668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 945857082320945164) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944059559947) (lf 113263389204558) (lf 15944059559947) (lf 15944059559947)) (node (lf 11585104751532957843482) (lf 8265006136212335362102) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 122610311200810) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 945837291514511380) (lf 17249018097) (lf 17249018097))) (node (node (lf 10134659209) (lf 963849490866176016) (lf 10134659209) (lf 10134659209)) (node (lf 8486466157489704943750) (lf 9298167925027583557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 111057050468426) (lf 16712016101) (lf 16712016101)) (node (lf 3391803) (lf 909828284765110314) (lf 3391803) (lf 3391803))) (node (node (lf 1564815) (lf 981870486713860124) (lf 1564815) (lf 1564815)) (node (lf 63228026216531) (lf 1135039055815114836) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121131109) (lf 828737101985300488) (lf 8121131109) (lf 8121131109)) (node (lf 3490145) (lf 9003056044246666379320) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 117658683621416) (lf 1409359877) (lf 1409359877)) (node (lf 417813) (lf 117661435084840) (lf 417813) (lf 417813)) (node (lf 68725987057755) (lf 882810540257738772) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 127550597431308) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892706439) (lf 1135020366734786638) (lf 13892706439) (lf 13892706439)) (node (lf 532543) (lf 9150593966940080570422) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 1044957721042681906) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 909818389160345638) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 918836588229115920) (lf 6107144219) (lf 6107144219)) (node (lf 12175328513094792527882) (lf 138552156323924) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441600868458) (lf 1098993765584724050) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3260741) (lf 8560118010396182773810) (lf 3260741) (lf 3260741))) (node (node (lf 15101075617) (lf 8855301932278463594524) (lf 15101075617) (lf 15101075617)) (node (lf 48933972369429) (lf 9298276029010826690656) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 8117396129536604045320) (lf 8121147479) (lf 8121147479)) (node (lf 3309933) (lf 8560199086184591867974) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764803079) (lf 1080959579020197934) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957927) (lf 981902372551442472) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733389981) (lf 81371108990996) (lf 121510733389981) (lf 121510733389981)) (node (lf 974943) (lf 81369766379540) (lf 974943) (lf 974943))) (node (node (lf 10134659219) (lf 1080981571400237142) (lf 10134659219) (lf 10134659219)) (node (lf 2105537) (lf 8265123232001670463546) (lf 2105537) (lf 2105537)) (node (lf 1892455) (lf 1099000916973879352) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 8117396146029278461990) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875817996) (lf 1008918476381487120) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 981897974504915022) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 127550597431391) (lf 16040911023) (lf 16040911023)) (node (lf 3211601) (lf 9003001997752602951730) (lf 3211601) (lf 3211601))) (node (node (lf 819750800901554310) (lf 9150512887853136592924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135043605) (lf 1004413776705437704) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 8560280116893024223240) (lf 66528306077753) (lf 66528306077753)) (node (lf 3391869) (lf 9003002015344788996178) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740061023700435124228) (lf 864793393975787578) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953558569) (lf 8265006131814288850990) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 1044957720237375526) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 8560117993903508357140) (lf 1958079) (lf 1958079))) (node (node (lf 10537312389) (lf 702640709391581200) (lf 10537312389) (lf 10537312389)) (node (lf 15369609413) (lf 9298086860234290741312) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266164902) (lf 1098986069003329604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244331) (lf 8560235097389424853030) (lf 3244331) (lf 3244331))) (node (node (lf 188431) (lf 8855401004873196158992) (lf 188431) (lf 188431)) (node (lf 1071978770998051014) (lf 9298167932724164952142) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 6789068426640514777096) (lf 16846332147) (lf 16846332147)) (node (lf 3211609) (lf 8560199078488010473528) (lf 3211609) (lf 3211609))) (node (node (lf 1342130966965346314) (lf 9298167905236374257692) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1108007568553853078) (lf 81370235961356) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 1098959680723648524) (lf 141303956185273) (lf 141303956185273)) (lf 837759150552727568)))) (node (node (node (node (lf 1597573) (lf 112163273539612) (lf 1597573) (lf 1597573)) (node (lf 102816619585683) (lf 1116994970222805032) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439131) (lf 134148203995148) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 101162317971468) (lf 16846315739) (lf 16846315739))) (node (node (lf 1206980094371930122) (lf 123158993854560) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 138001260109979) (lf 112162400534582) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 134153237332010) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 990873288056700948) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416458901) (lf 1134986279256391696) (lf 12416458901) (lf 12416458901)) (node (lf 15637979273) (lf 113263388557390) (lf 15637979273) (lf 15637979273)) (node (lf 7449976939) (lf 1044946171204460618) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 1098979471933243434) (lf 3522875) (lf 3522875))) (node (node (lf 2214830097) (lf 1134992876326158364) (lf 2214830097) (lf 2214830097)) (node (lf 133605361377491) (lf 9150566962934502342742) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 6789203534629336137736) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3309923) (lf 8117513256112264724548) (lf 3309923) (lf 3309923)))) (node (node (node (lf 106501) (lf 123158389325864) (lf 106501) (lf 106501)) (node (lf 958521) (lf 138552156323880) (lf 958521) (lf 958521)) (node (lf 68725718605853) (lf 1004411578487455764) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 6567788569145960087572) (lf 16980599029) (lf 16980599029))) (node (node (lf 1140973581) (lf 119859854393428) (lf 1140973581) (lf 1140973581)) (node (lf 1581247) (lf 8265006138411358617658) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 882810542673657912) (lf 7047258181) (lf 7047258181)) (node (lf 3440907) (lf 7231925408891845099558) (lf 3440907) (lf 3440907))) (node (node (lf 10537361547) (lf 7600923328666862616592) (lf 10537361547) (lf 10537361547)) (node (lf 113813212455051) (lf 1135024767532761174) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211047) (lf 127550328922200) (lf 7584211047) (lf 7584211047)) (node (lf 3211591) (lf 882803390747803698) (lf 3211591) (lf 3211591))) (node (node (lf 827433) (lf 112160655704092) (lf 827433) (lf 827433)) (node (lf 64327135158341) (lf 134153237332063) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 7748515291257270468616) (lf 16712130791) (lf 16712130791)) (node (lf 3482023) (lf 1098987168514900038) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 864791194952532022) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669479) (lf 1135024762163740712) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 860285396503117862) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 7231925398996240449556) (lf 2105591) (lf 2105591))) (node (node (lf 12013723795) (lf 1008926174237950042) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 112163071623232) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 945863680263340100) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 7748515307749944885286) (lf 3490079) (lf 3490079))) (node (node (lf 121506572230805) (lf 927820693713305616) (lf 121506572230805) (lf 121506572230805)) (node (lf 13758972100) (lf 1135020364117213262) (lf 13758972100) (lf 13758972100)) (node (lf 62129856946281) (lf 134153237332076) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342673) (lf 7748515317645549535288) (lf 3342673) (lf 3342673))) (node (node (lf 8486322024707295297670) (lf 1080949679992766492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106587207) (lf 122604674023432) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 1098953083654602760) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3539325) (lf 1098999263142838360) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122437) (lf 1008908582051905594) (lf 1122437) (lf 1122437)) (node (lf 8120705081) (lf 1080976072432812078) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 1098983323579875366) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 882786896731209748) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838659591) (lf 702640712344371216) (lf 5838659591) (lf 5838659591)) (node (lf 1630279) (lf 1116998268757901376) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1004418178912763974) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440943) (lf 1044926379995103270) (lf 3440943) (lf 3440943))) (node (node (lf 1319067) (lf 9150566924451595370512) (lf 1319067) (lf 1319067)) (node (lf 8781650092016033906830) (lf 1008923970718318676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 8117233999950018412552) (lf 16577880243) (lf 16577880243)) (node (lf 3359067) (lf 8117513249515194957880) (lf 3359067) (lf 3359067))) (node (node (lf 11745419407) (lf 95663149137960) (lf 11745419407) (lf 11745419407)) (node (lf 66526963769431) (lf 122607492284428) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 1044926379994693644) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 927831143100301328)))) (node (node (node (node (lf 1597575) (lf 1008913529384468508) (lf 1597575) (lf 1597575)) (node (lf 837769598262853778) (lf 963875879145439272) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 105013292908564) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 990899676335603724) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154255887) (lf 113260637093966) (lf 3154255887) (lf 3154255887)) (node (lf 16980123835) (lf 1135019268498227254) (lf 16980123835) (lf 16980123835)) (node (lf 1876131) (lf 882810542271004722) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 8560280123490093989908) (lf 3187075) (lf 3187075))) (node (node (lf 87970997764232) (lf 7084369458605781860368) (lf 87970997764232) (lf 87970997764232)) (node (lf 127556637982856) (lf 1080977173957705806) (lf 127556637982856) (lf 127556637982856)) (node (lf 7181262891) (lf 1099000918181838922) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 1098999263142838314) (lf 3440961) (lf 3440961))) (node (node (lf 6509830161) (lf 837755298235498524) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 9298167937122211463254) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 8117369107938839773192) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3178857) (lf 1044942872669519940) (lf 3178857) (lf 3178857)))) (node (node (node (lf 565253) (lf 819750800632234030) (lf 565253) (lf 565253)) (node (lf 31339772796951) (lf 1080977167783411752) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718556701) (lf 1004418175557320724) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050845) (lf 7748380189865518874644) (lf 17249050845) (lf 17249050845))) (node (node (lf 87970662170760) (lf 131954482479188) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581121) (lf 8043708259921224646714) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 1004418177973239864) (lf 893029) (lf 893029)) (node (lf 3326221) (lf 8560090982201348735014) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 8265006115321614434320) (lf 14698111123) (lf 14698111123)) (node (lf 129207314800843) (lf 1135026966556016730) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 134148203995224) (lf 7449731119) (lf 7449731119)) (node (lf 3342663) (lf 8560199075189475590194) (lf 3342663) (lf 3342663))) (node (node (lf 25841275035655) (lf 1080976071224852508) (lf 25841275035655) (lf 25841275035655)) (node (lf 64327672078421) (lf 1004393985495842824) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 9002893888271801679880) (lf 16577880247) (lf 16577880247)) (node (lf 3408249) (lf 1098987168515063878) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13355835527) (lf 107214598209590) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 1080987063388209192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 1004410480183771174) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 801722104780570644) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 1080987066810892384) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 1117004870659801152) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 990899676537126980) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 9002893904764476096550) (lf 3309861) (lf 3309861))) (node (node (lf 14832345237) (lf 9298086833846011674640) (lf 14832345237) (lf 14832345237)) (node (lf 1695823) (lf 9150548944137946316878) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 747672307484426248) (lf 16175194345) (lf 16175194345)) (node (lf 3391829) (lf 882806689282687032) (lf 3391829) (lf 3391829))) (node (node (lf 57727112241161) (lf 8855401011470265925660) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003799) (lf 1044909887320743944) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 882786895388639244) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3441023) (lf 9003056064037875679324) (lf 3441023) (lf 3441023)))) (node (node (node (lf 5033271307) (lf 927848738507571264) (lf 5033271307) (lf 5033271307)) (node (lf 136902151184567) (lf 1008901980485746734) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095537184) (lf 105015708942378) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 9002893894868871446548) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237127) (lf 9150287701274697891856) (lf 1237127) (lf 1237127)) (node (lf 12027736546106338197510) (lf 8855401031261475225664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 1004423676470984774) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391797) (lf 9003001991155533185062) (lf 3391797) (lf 3391797))) (node (node (lf 1826977) (lf 9150666003643397701648) (lf 1826977) (lf 1826977)) (node (lf 7584096273) (lf 1008926169741606996) (lf 7584096273) (lf 7584096273)) (node (lf 9224480056519836713138) (lf 747672307753074696) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539291) (lf 990893079266000952) (lf 3539291) (lf 3539291))) (node (node (lf 1071961176664227982) (lf 1135002771930857512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248486510676) (lf 122608834625548) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8389615731) (lf 97862440861708) (lf 8389615731) (lf 8389615731)) (lf 963859940119330832))))) (node (node (node (node (node (lf 90119) (lf 1116982327450206224) (lf 90119) (lf 90119)) (node (lf 1974465) (lf 963870381587218472) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357961290) (lf 120952655151116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255332411) (lf 882806686598234124) (lf 8255332411) (lf 8255332411))) (node (node (lf 13624270987) (lf 1080971125838446656) (lf 13624270987) (lf 13624270987)) (node (lf 11584834533905444192282) (lf 918839889314185270) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140752589668512) (lf 122608834625578) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050873) (lf 9002902902068126203924) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159239) (lf 112159850037264) (lf 12282159239) (lf 12282159239)) (node (lf 15503909063) (lf 9298140903429819285568) (lf 15503909063) (lf 15503909063)) (node (lf 16712016103) (lf 1098987168514957382) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 1044932977064558634) (lf 3506487) (lf 3506487))) (node (node (lf 1237135) (lf 112160655343644) (lf 1237135) (lf 1237135)) (node (lf 1728595) (lf 1117015860944044116) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 8560036922513145774088) (lf 8389566579) (lf 8389566579)) (node (lf 3375457) (lf 990893080339775544) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 13691543592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 466995) (lf 1135012667535654952) (lf 466995) (lf 466995)) (node (lf 9224371956382669815962) (lf 828743699524943892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 127550328864780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 1080977171206242382) (lf 11745222795) (lf 11745222795)) (node (lf 2072769) (lf 1135007169977679926) (lf 2072769) (lf 2072769)) (node (lf 1990891) (lf 122607492595762) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 1098959680724369428) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 9150404794865009737744) (lf 1269787) (lf 1269787)) (node (lf 50033081278475) (lf 123158993305684) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 1044957723190165586) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 7748461271151486107698) (lf 3178821) (lf 3178821))) (node (node (lf 1581217) (lf 7896071240443822080028) (lf 1581217) (lf 1581217)) (node (lf 51133264076883) (lf 9298276025712291807322) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 7453313342881852227592) (lf 2023543) (lf 2023543)) (node (lf 3178861) (lf 1044942872938086468) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1006706695) (lf 963865988708352046) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855654) (lf 131948912214056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218715) (lf 1044916484390510612) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 9002758786880050085908) (lf 1007735) (lf 1007735))) (node (node (lf 5570224147) (lf 981902379597906006) (lf 5570224147) (lf 5570224147)) (node (lf 1581241) (lf 1135009369000935482) (lf 1581241) (lf 1581241)) (node (lf 15638241477) (lf 105015709368376) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 7453313359374526644262) (lf 3326229) (lf 3326229))) (node (node (lf 51129237020685) (lf 112159850397712) (lf 51129237020685) (lf 51129237020685)) (node (lf 8043708269824413548682) (lf 1135039061183922288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 122610311331932) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 1044932977064869938) (lf 3342667) (lf 3342667))) (node (node (lf 10847144912193109417990) (lf 8043708243428550230044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 64327672045637) (lf 1004410478170505224) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 1044909887320686600) (lf 2039929) (lf 2039929)) (node (lf 3187075) (lf 990907372917162066) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 1080963977066709046) (lf 1122313) (lf 1122313)) (node (lf 4362543159) (lf 1135043453861691432) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 1004423674323501094) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 7748461254658811691028) (lf 2023647) (lf 2023647))) (node (node (lf 5704425477) (lf 1135039058432458864) (lf 5704425477) (lf 5704425477)) (node (lf 1459221259480481796) (lf 8265069192104676802624) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 107759388057668) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 909818391442309158) (lf 3424553) (lf 3424553))) (node (node (lf 221207) (lf 1116971880478834704) (lf 221207) (lf 221207)) (node (lf 131405532717255) (lf 9298140911126400680014) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 6124985639985762959368) (lf 7852679219) (lf 7852679219)) (node (lf 3424599) (lf 891813888537444408) (lf 3424599) (lf 3424599))) (node (node (lf 1342104577880973322) (lf 9298140883638609985564) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1108007568553951430) (lf 1098953083654496264) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 990873288056143884) (lf 141303956283625) (lf 141303956283625)) (lf 89619861667856)))) (node (node (node (node (lf 1138821) (lf 819744752848519196) (lf 1138821) (lf 1138821)) (node (lf 3959873587) (lf 963872580610506792) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825607806998102042) (lf 12818677772) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 101160975794188) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944059559941) (lf 13691543636) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550824091) (lf 8855301946572114755638) (lf 12550824091) (lf 12550824091)) (node (lf 942183) (lf 127550328922154) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 8117513229723985657876) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416376981) (lf 1008885487810969616) (lf 12416376981) (lf 12416376981)) (node (lf 15637995717) (lf 9150666030031676768320) (lf 15637995717) (lf 15637995717)) (node (lf 16712081641) (lf 122609103208522) (lf 16712081641) (lf 16712081641)) (node (lf 3440955) (lf 101160975794218) (lf 3440955) (lf 3440955))) (node (node (lf 1826959) (lf 1008892084880736284) (lf 1826959) (lf 1826959)) (node (lf 50033618214931) (lf 1135043453861691476) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131093) (lf 882780298319052808) (lf 8121131093) (lf 8121131093)) (node (lf 3514795) (lf 1098979471933669432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73733) (lf 117660831105064) (lf 73733) (lf 73733)) (node (lf 958515) (lf 123158993305640) (lf 958515) (lf 958515)) (node (lf 53332555816989) (lf 882786897200971796) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 1099005860212703244) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13892968591) (lf 117658683621460) (lf 13892968591) (lf 13892968591)) (node (lf 516155) (lf 9150666024534118629430) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 97863783407666) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 1044926379994726438) (lf 3227913) (lf 3227913))) (node (node (lf 3959644179) (lf 837748701165731856) (lf 3959644179) (lf 3959644179)) (node (lf 12175328519691862294538) (lf 1008923977966157910) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441399517284) (lf 1099000918718709842) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293509) (lf 828760195219259442) (lf 3293509) (lf 3293509))) (node (node (lf 1368227) (lf 9150449837458353291292) (lf 1368227) (lf 1368227)) (node (lf 51132995625029) (lf 105013293342740) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 8560117987306438590472) (lf 8121147447) (lf 8121147447)) (node (lf 3342701) (lf 9002920943954426413126) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2617434119) (lf 1116988376039227438) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957911) (lf 1008923970718318632) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 122605479493652) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 1044916484390076436) (lf 909407) (lf 909407))) (node (node (lf 10403094675) (lf 1117010366271782998) (lf 10403094675) (lf 10403094675)) (node (lf 17248559289) (lf 8855419042361449857082) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 891820484734795844) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 8560118003799113007142) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 1080976070419546128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 121509793849541) (lf 1008919572671791182) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040714415) (lf 127558314983528) (lf 16040714415) (lf 16040714415)) (node (lf 3244369) (lf 1044932977333436466) (lf 3244369) (lf 3244369))) (node (node (lf 1035927981531652258) (lf 963856087936303132) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102762974726248130400632852) (lf 945830694914506760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305946681) (lf 9003001974662858768392) (lf 66528305946681) (lf 66528305946681)) (node (lf 3416479) (lf 9003056058540317540434) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188972292462395396) (lf 102265520816186) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 66524816023607) (lf 927853685101936686) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 105014501408806) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 828743702544842772) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85771907383428) (lf 7084252365015470014480) (lf 85771907383428) (lf 85771907383428)) (node (lf 13758931077) (lf 981890277923520576) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 1099000917779185732) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 945847188461338662) (lf 3309867) (lf 3309867))) (node (node (lf 778263) (lf 9150548910053085855760) (lf 778263) (lf 778263)) (node (lf 999912930287337614) (lf 9150666037728258162766) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 7231790284410349322248) (lf 16443662547) (lf 16443662547)) (node (lf 3227993) (lf 909828287046959160) (lf 3227993) (lf 3227993))) (node (node (lf 1433647) (lf 9298275991627431346204) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 122605478772748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 801731996492808204) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 864780748316999696)))) (node (node (node (node (lf 1138823) (lf 927831143905607708) (lf 1138823) (lf 1138823)) (node (lf 133603213631667) (lf 112163071459368) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 134155384815628) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 1098979471933243404) (lf 16846315707) (lf 16846315707))) (node (node (lf 1206980094170578948) (lf 123158993305667) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1126004372998078618) (lf 1008918478931623990) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925349) (lf 134148203995178) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 1044916484390453268) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416360585) (lf 918829991159250960) (lf 12416360585) (lf 12416360585)) (node (lf 15570878660) (lf 963883583645859918) (lf 15570878660) (lf 15570878660)) (node (lf 7315742795) (lf 1044957722653294666) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 1098986069003108394) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 783712102706954268) (lf 4362346525) (lf 4362346525)) (node (lf 120410953375891) (lf 9298140915524447191126) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 7231925392399170682888) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342691) (lf 945863681135755332) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630618117) (lf 131952334995496) (lf 4630618117) (lf 4630618117)) (node (lf 958485) (lf 113255335444520) (lf 958485) (lf 958485)) (node (lf 68725987057749) (lf 909808494965243924) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 6789149498030877360148) (lf 16980599005) (lf 16980599005))) (node (node (lf 18143082815497) (lf 123156241842260) (lf 18143082815497) (lf 18143082815497)) (node (lf 1564859) (lf 8855301948771138011194) (lf 1564859) (lf 1564859)) (node (lf 860261) (lf 882806688410271800) (lf 860261) (lf 860261)) (node (lf 3178765) (lf 7748434242956652068902) (lf 3178765) (lf 3178765))) (node (node (lf 12550643867) (lf 864770298930003984) (lf 12550643867) (lf 12550643867)) (node (lf 129207314784459) (lf 1008926176989413466) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 127558314950744) (lf 7584211023) (lf 7584211023)) (node (lf 3227975) (lf 9002893911361545863218) (lf 3227975) (lf 3227975))) (node (node (lf 160535408869380) (lf 963882480913006620) (lf 160535408869380) (lf 160535408869380)) (node (lf 46734814781461) (lf 666607518017028104) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 882780299661443080) (lf 16712130775) (lf 16712130775)) (node (lf 3277173) (lf 9003002008747719229510) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208302727) (lf 112162401181750) (lf 11208302727) (lf 11208302727)) (node (lf 100617327796375) (lf 1008926169741606952) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053652125) (lf 1004400584578973734) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105583) (lf 7305712375291212873748) (lf 2105583) (lf 2105583))) (node (node (lf 14161207443) (lf 1008926176385433690) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 963882483328925760) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1004418178778546244) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 882796792335859750) (lf 3178789) (lf 3178789))) (node (node (lf 14832345243) (lf 7896134284241535614992) (lf 14832345243) (lf 14832345243)) (node (lf 14765629642) (lf 8043744299713359953998) (lf 14765629642) (lf 14765629642)) (node (lf 7584211053) (lf 134148204101727) (lf 7584211053) (lf 7584211053)) (node (lf 3162451) (lf 882806687940509752) (lf 3162451) (lf 3162451))) (node (node (lf 3825541159) (lf 1116978477548601372) (lf 3825541159) (lf 3825541159)) (node (lf 48934106587159) (lf 990866691188293640) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943288) (lf 747678904554258444) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3359103) (lf 127550597431384) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1187977) (lf 1080966176089964602) (lf 1187977) (lf 1187977)) (node (lf 8120639529) (lf 927837186387722286) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 1098969576328912934) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 8117450179329202356244) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838921751) (lf 8043483056850111528976) (lf 5838921751) (lf 5838921751)) (node (lf 47834057990151) (lf 1135012667535818816) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 108858027212870) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 91266713583654) (lf 3457327) (lf 3457327))) (node (node (lf 1319063) (lf 9298140877041540218896) (lf 1319063) (lf 1319063)) (node (lf 7584096335) (lf 1080981565829988436) (lf 7584096335) (lf 7584096335)) (node (lf 16846315731) (lf 8559955857719852957704) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 8560235107285029503032) (lf 3391835) (lf 3391835))) (node (node (lf 16040452263) (lf 963865983540641832) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 107764957872140) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186360) (lf 1098969576328445964) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 89619862028304)))) (node (node (node (node (lf 1204363) (lf 1080953531236483100) (lf 1204363) (lf 1204363)) (node (lf 1089973376620322978) (lf 981890277923356712) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 81370236141588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 1098986069003108364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301985295) (lf 963883583041880142) (lf 5301985295) (lf 5301985295)) (node (lf 1532061) (lf 9150512902146787754038) (lf 1532061) (lf 1532061)) (node (lf 1925351) (lf 1004410480989077554) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 990873289130475540) (lf 3219847) (lf 3219847))) (node (node (lf 101165808402580) (lf 918834389205827600) (lf 101165808402580) (lf 101165808402580)) (node (lf 15570878600) (lf 1117005970976735310) (lf 15570878600) (lf 15570878600)) (node (lf 16040943819) (lf 115455096979538) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 1099005860212703274) (lf 3473729) (lf 3473729))) (node (node (lf 6510092321) (lf 8264979100320919928860) (lf 6510092321) (lf 6510092321)) (node (lf 981902380672499858) (lf 8855446081551400173658) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138555110105330) (lf 801715507710803976) (lf 138555110105330) (lf 138555110105330)) (node (lf 3211625) (lf 107759388000324) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10000343173) (lf 837765199141748782) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508531) (lf 1117005965339246632) (lf 65424767508531) (lf 65424767508531)) (node (lf 12839492374438441861204) (lf 81370236518420) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549853) (lf 747678907909849108) (lf 16980549853) (lf 16980549853))) (node (node (lf 1204243) (lf 136350381572180) (lf 1204243) (lf 1204243)) (node (lf 1441187619047669792) (lf 8265069188806141919290) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564549) (lf 105015709204536) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 801732000385220646) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 8855301925681393827856) (lf 12550627467) (lf 12550627467)) (node (lf 120410416439435) (lf 1080987069562355808) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 134155384815704) (lf 16175194347) (lf 16175194347)) (node (lf 3162443) (lf 909824988512075826) (lf 3162443) (lf 3162443))) (node (node (lf 56628003282983) (lf 1117004868243882012) (lf 56628003282983) (lf 56628003282983)) (node (lf 51133264076821) (lf 122604673646600) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 9002902895471056437256) (lf 16577781975) (lf 16577781975)) (node (lf 3424633) (lf 9002956974950468698186) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208417415) (lf 963877534855512118) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 1117015860944044072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9298167940976811278492) (lf 1004411579695415334) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056431) (lf 9002812830075578630164) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 1117015863829921888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 1135019269169315904) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1004423676336767044) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 8560181054193896308774) (lf 3326245) (lf 3326245))) (node (node (lf 990879889489084564) (lf 963849490866536464) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5302214727) (lf 9298122896727891165262) (lf 5302214727) (lf 5302214727)) (node (lf 17248952553) (lf 828737101985054728) (lf 17248952553) (lf 17248952553)) (node (lf 3424597) (lf 9002893914660080746552) (lf 3424597) (lf 3424597))) (node (node (lf 3825541129) (lf 9150548916650155622428) (lf 3825541129) (lf 3825541129)) (node (lf 103367511432038939215151174) (lf 1044957718224109576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955257345633878072) (lf 891794094777597964) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3506559) (lf 1098999263142969436) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2885804043) (lf 105564055699520) (lf 2885804043) (lf 2885804043)) (node (lf 16711622839) (lf 1080959575597416494) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668572) (lf 122607894986794) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034753) (lf 7748524305053594992660) (lf 8658034753) (lf 8658034753))) (node (node (lf 1499287) (lf 783705503087001616) (lf 1499287) (lf 1499287)) (node (lf 12027736550504384708614) (lf 9298122889031309770816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 1044943972181205062) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424565) (lf 1044926380263669798) (lf 3424565) (lf 3424565))) (node (node (lf 1269911) (lf 9298239956233342550032) (lf 1269911) (lf 1269911)) (node (lf 184725470445646) (lf 1080983764853276756) (lf 184725470445646) (lf 184725470445646)) (node (lf 2007157) (lf 6789149491433807593480) (lf 2007157) (lf 2007157)) (node (lf 3277149) (lf 1044936275599753272) (lf 3277149) (lf 3277149))) (node (node (lf 1581231) (lf 864791188308672552) (lf 1581231) (lf 1581231)) (node (lf 1549304248956297302) (lf 115455096930316) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615723) (lf 990889780730806284) (lf 8389615723) (lf 8389615723)) (lf 963877532305375248))))))
set_option maxRecDepth 524288 in
private def p32944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a43458482a1df05d40bf811aa1db0e8c1ce810507d91bc638b86f085e70d3c17950eb81a60e8a874d0e321cf015c0e950e588e211cc1ce50e389d2139433750e18342046a86fc2df01a60e8282cc68920b1437616f83a0a1b71e8c358c7850d6143660d28122a1af03fc13050d5835e13840e750d3813a07ca868c6730b1618b2867d0c5219143362a685490959432e1ea83fc85cb0b4417250c980f607b2243c693090d431e28c807b214207b4862d0190d6d430e32e86530bed430633a862ca17f04041f550bd856e15b42b88296a0170b5428e900b216d42ee01b82eaa17305d40bf811ca16f020c0f642eb89760baa85ac4bb0a320b4403d803703da40dc175472f8f0a1cba859c17502fe048a858c55f0aba19ba857c63f0b3d1b1e38b86c6952313ac54850ad81ca052a855c3f708f942a634b8484a14f14e4159809d03e1429633c82c2a1470b4425d82e6a14301ec34e509fa0321b5a84ec60d0d0e19ba84dc2db08ea11cc18650938d2e424a84cc5e50bda19ba84bc1fd010e02bc1a45095810607aa849c46f035a121a848c1a5211f029405e508d83be07647614125898212f47d54121824205dc092508b81ba0e92124c2b10491422601882e700d6421e34f87289fc70ab47f1508580620b9a841c2db00ba02bc18641d1835e018c0fb81d0a1030934548507f827204d41a3507d86fa0ddc4a2507b8e321bce3ec86f2a0f305ec0c680bca0ef1e24366c7cf0d9941d608081228c1b183c30684aca0e7147c2a85071835e0742548c1af152100862908349068a008430a84aca0df13142f5851086e311d40578370a0db1c843c6c78f0f1941ae158826d1fc541a607f81a704f6048a830c60b02620a2a82dc2b70c36416629f866ea0af11c415b861d0cdd41462bd80dd044141162b584ad0b6a168281ec49320b614ba3d5c4d700a20bfa3cfc1b700da1ab636c869f8f921ab20e2c1c51efe131c7ab84c51f0240f470745f9809a01ba0e2c1c51b5600bc34f45298ab214a22fac5f90caa17d2351c6890c811a7e0e28dab095e3e040f181b70ab212bc36c86db0d3e1a8c3cf87ab09f640fe246852a8dd3412436d46e183c606da353c6270a5d1a76015848f8172024a0e2c6a71f06127424c9045003e01e4828848f0922159c79490611eae3e047878e0f006a40fc36b869d0dc21ba40f69057050a3b2c11281db047641640e2506185c24182833c72b20cb1564831c6a30f5614aa830c6a720bf13bc2655051a0a23e0282ec49320b71e9c3e38790a0a313bc35384cb1f06383c01a90511d96415c374869d0dae40fc1178f28a0af4114787851900f2005c24e849503d607bc0e850519c1e00d4787851909de1a9c26584af09a2076c0db86d70d3a1e4424982d320ad41163538f83208a414282cc05120af0c447b150558ab2414e28b852aa0a3127424d8237045e39a4794803f01a2009a827c5190a55411e0d0811ea08b411401a8e0ea08b4114823504d85ce14bc825c72b20931ee43d5504780ae3b2c25781db036d41167c080571d96076c25786d90d3e1e7c02c8f632087133c820c55909f51a9e82086a709923d5c01e82d11f0212bc24e849b092a32fc66081b703b6078c7658dab00ae074478781ef03ea14648218e69045a3ca4822802701ba3dcc1db82e90e4e1a7470786e900f607aa822c51905a212bc24e84990022088c707828500f607b41739037a06e1ba2821c49d093600fc013811301991a9e2648f57007a0b4425782e71f0201e400b84c91eae00f4257849d092a1c9c397869d0d4e1ba436e81b703b63b2c0e881ef20223c3a820c6dd0d4e1cbc2648f57007a0b4425782e6a07f131c7bf84af093a126c24c8495197e330411b81b71cd2078c0ed804301a236ac76582230442015c12b81d1051e009c0538113032140f601a8f83095e127424c82d105c2132c81e82371e5239a40688223050a3c3c03d851903da1ba434e87270f4e0bac2c9852ea07b131481dc22f1f0540e62e1810b04bd40de3e38726a06b00dc26181b6a067044c0868190a06315e430e8222a05f170c08583ea8d8b1ec4362473f8e7e1f1c35b502d8bc2179c337502b828e0262814c611084514c623784868a5b1384129805f03a5122e298848b0a59409e08a9025821e0642811c5170a5d408624684fa819b033c066819086e3153c1b84fef83623fba80fc47506e11cee3c2873aa03b1f1c39f501b85b20bca399c69d0e65400e16c9002a0331f1c3745017803e03ba80ac7350e81403628c900ca027000c808c51903d51d6e08081908d4b1a943ad4005800a000426782fca01f1a7c3cf47358d3e1cd2806c7a70a5d402e19690098dd61bba803c52f200b1cfc3e387a6a0071324179474581a203ba375c6a70e891b8e37187c90dd540063e386e08ddb1ee43764fff81a603ba7fec59507f617727fdc1050212009a7fcc1070206009a7fbc0fd01f6009a7fac6110272108a548c06303a52836238833106e10b1615682c48b4b0344110459f8b4a12642cf49ff93fe09d41338273141927fe4ff8a9104d228924ffc26b04ee27fa7f9c96712c60fd44af4ff19fe20e9c1dd8f549fe33d5c1d78f729fdf03442b882209fdb068407f81229fd73fac1fb83f317213fae5d083f117293fa61d483bb1d1d3f9e16883c305c93f960178039006a356a7f1c19f0585) (ReplayFast.packedGroup 6 0x4a40a5518588c610928c1c0ff04bd086e30b813b04360a5a368c6d10fa94606098840ca2ff03ac013517d82f2061c08e517b89c245e602b9070a2ef1b3c38351758a8a15828b9c4e120e145c633c82c4a2df1a4c86b516d827210928b5c45322d3068c2405167830202f28b2c1a90901458e096843522c31804206515f86621092848c07721214576228847ea2b71ba42975159866a022a8abc33106e14556198915382861874212515186020dcc8a7c66507d945360d58530a297065c8a4c6830589451e2b585a0a28b1afc390445588aa445289dc685058944c609080ff050544560d18484a22704b430083890815444629e81f2a203138487350fb8d4a1cb2878c601081543b60c38122a1d31e643c450d7835214c2869c1a30a6142ae39786b4a1530d6c1aa833108b90156029805503211e4e0b98792a14b150c1b950978a86158284ac30107d9422633b843b08f9421606e857b044541ae006801901dd416631684b90c5d07ee15d81faa09b10cc88a502b85be43b2805c2d120993f9e0d7913a8fc316b488947df8572435a3eec1af21d11f6e16890888fb30b7484b47d7835e44c23e7c1af21f51f3688f91008f9311a487847c78cfa42aa3e0c03320551a9e25c86a68f7311a4888460f8c1e41623dbc08320150bce16e82f28f6b0acc86947b388de42a23d8c2ad21490bae16882ea8f1f0b4484247858a3a42523bdc68520d5008616e802083e30acc0f842f985a60be217fc2d305fd092e158824a83e70acc0f9432d85aa0cb2123c2b1048d0916158824485130abc14442c3855a0b0a160c2ad05810afe15682be85cf0b44173472580763f9a171c2d105c50e4e16b839285f70b4c17d42fd85a60bf21c8c2d7072110262348408881b11a4206440788d2101a391c7250e451c5639287148e131c9438446f98e4a1be20b9c78f02e5032e3c780ca8ec31e3c3b046cf8f1e1b3a3a4c78f0e911c5e3c7877a8d7f1e3c35f400b8e2e002a36fc7170dbd1af638b86bc8d671c5c35947818f0a1e023b9c7850ee51d4e3c287528d771e1435d479b8f6a1eca37bc7b50ded13663e084d88ebf1f043af46ff8f821bfa3b3c7c10ecd1e663e787cc8eef1f3c3bb475d8f9e1d72386c7cf0e191bf63e786fc8dab1f6436a46a98fb21aa23bac7d90ee91d8e3ec87628e171f6438547018fb21c023cbc7b10f6d1dfe3d8877e8ee31ec43b8474f8f721d3a3a1c7b90e851ae63dc86b88edb1f243b6474d8f921d32364c7c70d911a6e3e3869a8eaf1f1c3ab46518fc219423cac7db0ca11e4e3ef86508f231f7432846d58fae194226cc79909b11b4e3cd84d889271e4c24946c98f22124a360c79709251ad63ca849282e71b540b946a98da605ca07cc6c901f1032e36080ca810b1ad4042400b8d52002a350c6a100151a6e34d800aa2870d6c1a551418086406a143c2af050d0a2e157828a851b0abc146440f88d2103a205c46908150f7e23583de87c711ac1f143e188d60f821b2c46d06c90cae16a832a865f0b54197432985aa0ca223ec46708f93fa61e18fe8a247067c891502988e240a2243c46f090d439e0d790e6a17f11cc85f50eb85be43aa840c4eb210144fe3428fe2a16f147485b507f85ba41fa845c57b211540c60d89030a0c30abc83047ab85a61eaa7fac44f1fe907f615d81fc86eb11d41ba441f88e2107a1a6c2dd06990d1e16e8346868b0b741a245a5836216921b7c47506dd0db623a836c86e711d41b9425d85720972130c2b904c1098e15c8262873b0b7c1ce4297856e0a5a0e9c1af03a5073e0d781ce83ab06bc0ea421d83620872110c1b104410e9616f83a4873f0b7c1cf41cd835e07321f7c47307dd0fb623983ec87d711cc1f5425b8572096a12fc2b904bd08960d88224843f06c410f42238362088a186c2db06190d2616e834886970b741a543a385be0e8a1f3c47307cd0fa623983e8941b150c506442788e2109a211c471084510862388420884b11c4212448188de120223fc46f08fd12162378484a2570b6c895512584fe4492872c2df21c940be239902ea0a306c48285039857240e2296c1af0a5944f60219002a2772a440e984e10639074627581d0a27344747238ef907863b7289bc4c50a2244d6250859c8dcf1f0437347698f1e1da2382c7c10e0944ce08b8320a263016c8949070a25f06a4091512d80ae018c18e41fb8cde07ec0c8512b80c613ac18651298156029c01342e985a20ba2893c4a3003a41c2892c2b90b7203fc12f512388ce1a1423e5121a216158288fd11f07560f141e08e72a23f447c1dc83b51ce9447e74683cd1f250e8616f83a0a23b447476b83cd1c7d44761e283c11c71446e21c90f2a233040487e5117832e04ac0a551138cfa11ac88883890eea1ddc3ec87cf0f0e1d9488990aaa22b04ac235911107121dd43bb87d90f9e1b2c3b2814b2227058c1f146d18e4a1b42879c19f21e54446098860b0712102a887c3f707e62bea886c3f707e6293a885c5410a7e12b2884c2b901fe096a883c78b0f7f1f043df510588ce066421c847ca207138428851019cfa3e841d68f98a1ff195432e8640874315ec1d050fd88e616fc18383eca1f711cc54890e70b7e0fb287ccc531a5e0edc67750f78352047a1d0c0dd074143d62198439174143ce233868508fa41b416250f1825a0e24204448388de)) (q (ReplayFast.packedGroup 6 0x11d45a5837912bd4bde68081d9225631b297ac379162d4bce1d48d26a5e30f341db8d5325df4b7469352ed8d721aba975d2eb08e611d45ad846f17324bb41bc896ca5db063c0be92e8a5d74bac0c7847302fa11d41bb837d25d2255a975c18f08de11cc0be847516b22e641bd896b25d301dc05e52e78d060b02972c19f0d0a180421687b125c7463431640718d5a01c2970c0d307494b7e239847125b54b762b790e4a5b7034c1cf52d985be422a5fecbfd22562fc296bc6770c614b564ec92d3885a27428c7c6790c02463a944c4bb25114b461189060a59f119c21b85890f8e441c2ec52cd8d1a17da8c9d19309f5459e0ba9166a59701440e152c989c24a8a940c07d25014b1e3ca92c58e1a0a2a6b5c22f046e35aa920c07d0a2e4902961c68d0bde4b063328560a57f417491852b9870e10a495c52bd8b960fe295dc611083d4ae620f92b7880a2c9295ac4a103a54ace1ea929f16454ac62589043232f465c0db52af81720262956c07d01254aae22c8463255304e421352a7800e1a72952c07d0a2e0cb2931c4cf24c54a8e12681d2a5430934110529f82020fa294ec01706914a6e18680590641401e03e8517200e0cb294cc035005e35825edcbbb05720ad40ed81d90506045c2f58bdaa52f130c01e81b6a5230adc15a815d25214a5620890ea982700f41724bf38cfe0b0c94685d897d72fac609822d17e54a4e8b886a90e3146b60cb91aca52318fc155528f8a3214ba946c7230f894a2e33f82c2a4c3125c930528985d2412c2954c13a50e2fac944823718254a2615b82b918e94a1e15b82b923d949768f6925d046e30b2942c2bb056a082a941c5190d4d4a06202832e8dd31ba42955263809a498a93fc097086a408a93ec06d21b613ea93dc6bb0d3949e626784faa4ef1eb435d9258a49b40541964bbb97764934914866d0cb649d615d82b520f2158410552738dde1aec634527185760ad483c820aa4df15bc86e526d80620ba4843806ca4d700c4173873124d31acc0375267a06e0b9a932d01903d9498e1af82fca4c3129c2ce525f843e0874250801903a9497615b82b919d631d464e525b81de0aa42d1525980f6024a92bc72705cd46268c482e6a4ab1b7c0db5253805e06dc02686dd0d6201ba928d19709f5493e28c86c8a49b49145dd524b8a3a0cb2924c0112035491e006901a8d4b1a9439c46ad8d5a06da922c2b905764352921c50f0bdd490636b86dd0db6407435d9049065a024c1bd852aa47f46a40a5523d898e450291dc4cf05f148e605c806ca46f020c28e832ea46b051c4e9523388221162918c5590a5548ae2b7859aa34f03742bd82248df31be43284c758ae2087a637d19d012d31a603d809698b314648644c558d721b6a60cc56901920e4a5ddc2b7057231545dd822f18e92eee63782b9056a08b41138c1918b20a0c08b85c70bd62eec634802f245606dc15d82b5234d48be0a282aa98df12f463751a78dba1b64358900f00e2140405991a6a45b15bc875522b83c608bc63485eb18e9315662a821f23da15c460c823718e948a615c82bb244f015c0e65225855e180c36a522381ee16c4107826704921ec43808718a44300f41719189a31206da90fc39907dd15d62bc8574a43b040408e521b810e0d5290cc04b006201bc84382e4a42f050c30e8422a1d319dc87452158d1e17ca909c0a10146009a88ac68f222946ce34591b2a28b451416152118256180c14547b3835a1eca907c5c104c5092e2d880f704954836382870ea4171c343ca52098876292a903c43508662e22902d2051f16173c7f052058b96174c7c752038b5a1762900c0db01ae06428dcc601086243027f1c0ad0a8646e25d4c139066e1092115c6010d0a04c4206877d0eea1c8c38a87cb1fc64184115862c96df2d4c1bc896692fb0de4575495b92b62ea44be837916dd256e4ad837d06f62daa4adc97906ee256a8ffc54f015e0dca8acc0a922b1478607b91e0a3fb41ec0f8513b833e44ea8c0c60b230147ee4a88b4106fa2d128fcc5710b4147de096843321591c1e07b85b102e61c1c12451f3a3e604f410e51f3a0a247cc10f462f8c0218ba8fad1d5029540c611190310af6108a8f9c5790845040e081825aa3e3096c2de8222a3df083c83051e781ee479a8f6c0d1043947ae08583eca3d304041f650e988fa43a431651e788d60abc2d8820f049247963848650a3c70b7c16e8420a3c316c412451df8672050421251d9866247628eec59301ca3a828edc0f70b621e4a8ecc6530cae10948ebc181203d47563678712a3a7040484a51d1830210928e7c6e703c9473604991cb8d7a1cc2094c0e30251464e80787288347068c8c951c9807e015401351c786020db28e2d0e908f9457e308915ea3871c5c096860102e60f5c20551c1a1aa2a4418f51bf81fe047a8dec68b21ad46ee24b84a70b4146e61828372a36f0c0418b51b5898a16828d9c451090946c63bb8788a35f068c2299192a35b0b148d5c14d23531b3c390515d8d1645728d3c553041511563458454a34b04cc09a8026a34715bc86f51a1899216828cfc52f233b1af43d7519b8b7619ba2bac5750cdd466629e81f0a32f403c36c51958cca07f28c9c69309091d6e239875aa32319e48c7c2c50c5e46363cc871aa2ff03b48bf518b8272457a8c4c6df0e61461e30e84268253) (ReplayFast.packedGroup 6 0x11d426884cf183644ac61a440598a60c9c32c846f0cce31042f785cb077a1bc45c3842f13ad0e3e28b8c4e86a70bdc1a9838f1a4e340496f86590cce11c42f78b391aa610141d38b809aa711bc6978d4f877a11e45c34b3988e234fc69083b1167134061a982f7071e349c96f846f08e611c46a78d3f1a5e0e9c6804d4f864e172c69083b11aa5349e96f8d4e99e711cc23a84d1099e31848958cf299a705141bc8090989311cc23a84d1099e31748958cd0871f0d4c17b83270cb2199c2f7838f19a633bc66d85cb077a1bc420292df19ad1bc62388b80871f199c17b86590bde0d4c19384b5006e312417487270e661bc41c785cd0b963304693811717aa077402580b924d9349e1938d131a1e045c9318bd49a2711cc23a8c65225633e2378c3271a7e00dc25a8c4905d2347439886b30cce19642f7838f0ba6333468986f10942349c08b8be903c617e2693c47308ea4a6c6844d139a7e11bc23984711a5e34062028b7d07ea2dca624c3c7077634fa5efc47308ea31e48958d08871f0e3c68e8d3f07764b7c2388d2f167310145c046f188e611c4970438f806e12d42378471078e0ba43968797071e2e045c3842d085e16545c789d70ac6159c2b282a31a2e32921c7c3c7096a11cc23882df2116034c1d285630b2a189c1178cb086a70bdc1a992df1a460c9c335865908e611c46a385610ab22ce4598838916510d4e6a5832725be348c689835319be34cc1d58bde86a70b841a9432598ce44ac67e42f7864e1bc462492691a02337c1a98037064e12d496e8d2300fa0b54239847108ea495c5918b25162a0ba41c6838f064a1c9c34d86c9008a0bdc6935257806e0c9c96e8d2300fa19ac32c84731a8e495c1c485590ac22cc292bc517096a0cbc80e92569a0349a403e866106a649fc25a80372502340417387310d7a025c957c46f08e210cc21c8b369a034b746808d2aa5030ebc95c527fa5ba1984237847119ae101495c8b37086e10e459e82a9137149a696e8d0b1a26334c1d7846f08e20d645928b27085a10bc59682a9136931261ab913c97bf01f416a847308ea31249348bdf19f949a60c7847302fa11c423a912b0622319c05e8bd90096077497c802b017201b44b086ab071e1a6a624c18f08de11cc0be8b7507aa33f418880bd18922f626a9c405031e11bc0be847108ea2d345be847906be0de467c926912c1353e0c7846f08e605f46858d0f1a260e9c23c8b7507aa33cc18880bd18922f32378d2dd02fa06146228c3902be30f462784b10a2e4a043a3901d0de21b7c3d390230c42308462c8035036e0a140f082ab1a6f0b1c6154d01806e0ba439387310e56407435e90491a01349e266909b19f9345e06882229a0301f428b832f00fa49fa671cc6923960baa3c8c7bf0f2132b6976806c989302e44b14c0d88f22dd25efc3d506be2d2a17ec05109ae0bf2362c6a10d831d0c95246af80b2426a193c66b0cb211cc23885610d82303419386af1a4e0b7c84592dd25be32b46a9823118911abe6a786af19c612ec975838f071a34dc5ef86c50e4e0b8a362cd4f0d5e338c25d86c51a2e145c16a901d065a0d7c6808059213613343644d379a9e1abc67184bb0d8a345c28b82d508e611d4018878f0e4e4074196835f1a0244ac636804b0d350c9e3608d4f0d5e338c25d86c51a2e11bc23a8007064e2d3c5a8837d12aa1f6c03b8bde8d831abc9788ce28d5f19ac32c85610d82349c97586af07121b1468b818f08de05f423a8d37169e2e141af837b1a0249a44b14d378cd619642b086c11a4e4bac35783890d8a345c0c7817d1a6e0d7c1bb83791a022594934c311017934de0c7817d08ea2d441be92e912a91abe3608d270d5e354c60683ab1a6d303623a8471169a11bc5be866b0cb2158497b46c188e211cc3578d5325be312416c908b046232b2357d2ef1a6e1324975818b08e605f423a83d51a0244ac636831117be0474091804b00861b0484d801901de0764357802b18191abe03786af0d7205149578c0c8d83012c3628d171a9e145c16a84a1099a168413f8fef195a12f401781d90ad249a436052f786ee2dfa6a1c4a707491b1623984710d8a349c23a8d43069a007c1cf4d438d8a349c25390e48d8b1b146064cc588de11c44ec8b83085e2e22648c28505551b1601a86c51892353c25e8c9100f61464975847308ea33140a2815d012e350c35e86bb0f5e1b7429786a7036e18846a9859f261e045c69b8bdf07aa4bda987c6590cce17da662c6c51892353c25e8c910a324c3c35b86bd20321ebc62c852f050a3312987c0350d8a31246a79259261e338c98a80b917bd4c569758d3707aa0c44680530f85ae11bc2389315075e0ed49878d42a62b146425e90bb216a1cac14290490a5e331631082ab058e331411a82271aa632b4989c0d1262315c411146c58d8a353a984c34f26111b169888033018a038416b92eb031605f469b811d07aa0eb468080e90d8a0c4439690bb19c54c462378471028a051c6a18237261f354c986c63f08b94c2e310845ca61311c423a8347068a003c24b901aa60f11cc23892d8a433076490c53058ae2168a8ccc09f23314bce130821ea5e34bcc9788c48a5e74b7c9798d36a60711cc238842d086e2dca980c47308e22dec2158b96a5d74bac97fc66b0cb2158297ec3fb25f71db439452f988e6))) (q (q (ReplayFast.packedGroup 6 0x31841c2847319e64b7463192ff07aa15645bb4cf3870a1964333847509de17bc679835f16a534161c282f509de341498483169a0b13bc5f882f7179a0384633846f02fa06145f8815f028e340623c89d299e731e42e58c6499a70b1c1414cc98b8e42ba5e6ccc925ba2f341e183b71a412f3666492dd179a335c1d68cda99932f34664823719dd33265e680e108e611c41e690f905be422c64cc22d196530e600c92b4979b0e1464c9309179a0f141d68cc925ba30e25e6c4b71a1e30145e68d3a999312dc6008d0b179a34aa61ccd1d182e30e46ac4cbb8e761b7264ccc9925ba32ec6a583c51a6532ee1e583bf1a7d326664c8cb9877e0ecc6904c999a460eb46994385870a32e22c1c02f0b0532261268282870b0e140708c8782fa062c08e438597fa0e1462f84b700ae13bc17b8d05190e01ec28c92310f4e40640f581ef045a08cc0e68c57049a316a1c2cc9925ba11d4239912b19160c4462e8d1309de32245f783c3096a00ec1748729201e1cac824874d0e4e1d5c64980c5197602cc6398559246213dc1c2849107ea0e4a65dc4ef19122fbc23a847322560c4462e8d13078612d401d82e90e621b7c5fe866b031e13bc0fe903503c2316c16392ff0415322627780e1191132662778c89046e2f7a645c4cd09a2133c6648c8b0d5e32ec26884cf1992322c2668c5f045a08cc62b8c9918b53326033818b02fa32ec070811c98af11cc23a8c569977133c2688cb989de322264cc0572545315e650912b18ad324e239847518c644ac67a4c8b88e611d45e4912b1779322617b8bfc98b711cc23a8cb92256316a5fec47308ea2ff2642c02f00961ab6356806e8d5740043554c7f83b6078c5de4c4f8d661cf2624cb4d086e2d9a610c3af256d2fbe17b8bee977f1e7427b4b5b8962493a378c4350d4f10ec5be440585a20f1c941904b21750e3e2c78b8c85ef0c9c35382f7189e0e3c20292df1a550e3e239847509a2133c1c74405806a1bc45f2840503c6160c358c6dd0d6248e2378c47108ea12dc5ad8733006a11bc37881b70dba1b6435d872f201e496417384fb19d20c44682837b06fa0be45b08389169d1bc60f086f096b700d425b86d7036e160c0f08be50de3045c66442f785ee1a9c28c807b006a0c9c25b866b0cb248c42b087a70f5a1ebc80c86bb0dbe07ac92c81b703de02cc0f08d3704150bde35382f70de22d6a5b1c7310d7a49625adc47108ea0d1424f8347002e0c9c28c84b716b6419436d4b5b8a3200d425b81b70b0607840ed923100f61e9c80c81eb03de41c45de811718b51bc63538519006a0c9c25b86f118d21af43d792308de30bdc35383270de2146403d8035064e12dc335865908de11c42b0855924621e9c3d687af20321aec36f81eb24b206dc0f780b303c2082c15382c719862d6c5d2842f17552ce6163820a8de3146401a84b725be0e341a786f112e7419c17346f199ae33bc62482d70aca4afa353c2f7184200d464983270d4e2ce46468973096e19ac32c85610ab22d6c24587af0dbe06dc2c181e10de12d6e2378471086a10ec5cf4b39864e12dc96f838d1916326459c834f190a0ed491081e103c61bc63788c7e967311bc238845a92e700d425b847108ea2ce401a84b7036e07844b98c7e8d4f00d425b847108ea05143538c7f03c206dc59cc6dd0db61aec824809700f20d3428992308d4f051401a84b708e211d40ae8c8d12e61b7436d86bb2092025c03c834d0a26125c253852f0d4e18842d18c9892e700d42c186f1822e2efa294d251036d13ce1af82fc86a7472c04b42f796720bdc1a9852912e6145c03e82d5006a0c9c25892df0de206dc0f081db16b613cc61c8b63022e32f261cc4b117be2f3682a8bb986be1e9c80e92a496c715945b144f38a2e12c426784f30a561eb439782e718920c4408b8cb896c712c495f4b5b8b0612c496f846f08e611c423a8bd117d22ef42b2912b17920574267845d0c4240f259cc2f7071a0d4a378c46f08e21b7436d86bb0de125ce01a8529071a0c9c67984b112e62f340f185830db2403c8204973a5be342c68e856505ae0c9c67984b1022e32ec0f081b71912493c36b46f1a092025c29781452615070e268804b03ba070a370d19d0d391ad62e9895a8a5300d42944583896e1b82294c52917ca0c9c0f184b7036e1b74358840500dd14a619381171992196433385f71a76174c335865908de11d42b0807712b510162398475009a012c1c7cd05225631ca1c6c15d08de11c4986438b833e1a14161906d22450d4e1938c3906a60e2c61884b5006e0b9c393901d06be4a94627438b85aa0c9c378866b0cb211cc238847506be0e2c62785610962145c2ac92a516c62d6c3a0901d0dd60bb480787a70d6a2d4427b85270ac60e342c185c70c4243942cd8e92871711bc2398475162e2c6c62083f116290d4e0c5817d186a0d4c618831102390d4e61c835305aa0c9c37884b5006e0b9c3978c4f0a2e101435a86210ac6439461e838b071d10163959049096a145c294438f85ee30e41938037096a0ba4393901d00fa0cb439886bd05c219ac32c846f08e215841aa855908be334c59f4353986a0d4c618831117720c9c335818f0cb205f423880bd189e158405c855912e50d4e193807d096a00dc1738727203a0e3c19742f782fa061417b8353188a057c20246f188e6) (ReplayFast.packedGroup 6 0x46b29ebc00d274d4eee33f93bb05854f56900839e98c304b42178c60a7a71a0c16153d189864622467c3f107ee233a9e7c76707c14f360bb818701790f7e2d683dea7970b6c16c8318a7931804096843508154f1e24c8222a65b138c99653c5832a10a49b78af0a3ab41848ea91f6a78705fc0c3808b1fed1c0e38192568e130abc2d7826b041e194438487152783495c9dfc167051543a62c483f7086e43a29dec3f527394eee94685daa58b4a349804703a58a1c0a9dcd0fd09591e9636387a4a75319fc9d453b78b1619cc0cd82750f624ed69469202a7674d3c9804ab38c022aca9d8c42d13514cae9958026a75f03741d153ad86fa2b6a9a4c65f0cca4d229d5c0351bc94ea63398b0ca65719b433580d526553d2e74e822d1e954e9e271830ca68711ac9a153a58ae208829d1c0a506dd4e8633e867f16114e7e1178e5ca73b19fc985479f805e1e7a9cdc9b1085e2c1a9ccc67917594dfe21a8b368293065c9bf91a9029146ae0cb91ab26fd0756336865f0cd6195c0ea5397852e0aaa9cac51f06914ad695a8906a727003400780b0a7230034077538f81b20a3c10e538d841e47820ead0e303a94e2e085936104c54e262e68fd4a70f180456646d18c0210d409686d0a70b13bc2ee5383a5360c5a9c0c1bb04954dfe0cb82c2a6fb10dc1c5537b84ea0e2a9bcc1970f624a349b253778942129c2a846d182961b44868537582ee0faa083c25f04ba041c83853738e260a2a9a2c43d26894dc69248354a6a319cc0cc9350a6df04ac856536d835e06c412e536ba20e176a9a8c43b0b164d4423e5369a44a180c3e5862ca6cf1ddc3ca44db89b614428fad211025647d26a9c54b1aa54d9633985890bb14d8e22e8358a6c306c416f857b095902561378094a1b303fc13f90d8a6bf182c098840a8c8708342be45df8ade16822edc5df0c86176a9aec60326b716243165359833223ba9abc44b08494d562c980e5079d4d4e2c7858b14954d463c587890f7e1e642ec934f8c8e4342998c3ed26620f9a9a6d0dd084d4d2e2c78b48a693109c0bf83eea68f180409693458c5a1b440a553378f7e1e642c59336a687180c8f25341889e45b2537ca7306f229ba99fc01f003202c299ec10b04c506b60d691b2a56b11dc95a52d7a2f24c3c18d51c5a38a4b5a99dc0f707c54ce632b86650bdd4cde31586470bb1479615885b123ca092a99ac677086e11f2999c43b07154cc608283a2a65f109420f813d21b949e687590bea1b7013486d927880e300bc038532d86021542995c0d903214ca60a1813b07454c9e0858260a64b4064808452f8a324c942975189807a4622992c7a70f5e406436f9013036d4b2e26b92caa64738d41178e46a60703649815321832e1ec26b5c7770e35315601a8c5524b1000e01a800318ab31540db41519ad635ec1168da0829f053c0b08150a63f00e40db4e03845e380a505ca2304de282a484c91112124c761bb890ea637017c0e95319a10a098a98bc44b0c814c560a18296a61f018c83852ef80be4bba843c04b210d2ba6574837916114c2e161928d0bb90e3e2c5838ea6070a3c11153018ce6162c2ec52f98b16401a978d04b05d54bbe12981d2a5db1c9c975c73305fd436e86d806ca5d317347ed4099a4020e9204ac5af0bb9000e04c80030129421e018806d210e1e3a96ac7910bb94b3e06a8220a327464c17352bf8f761762872c13301bd1c1e2358706a0574394815500b8976402a940c5bb2501472e0cd91caa56300d49585263806e0b9a918c67324c548a62589230a3bb10f48ee47e187ea1f823eed2290fb91f6615d87d8897f0f0425f52b9806a06da821c4b120854ade9819300a04712ec811505589624152903c42f240d444e21991128f9310cc3e447c788ce1f1a94cc4c3256d487e01e9298a31716ec90f4ba9889a2ea28b8c19722e1457e225915ea17711348c54ff585a242ea636c4711fe92fc65f88c6ca56f00f417352b594520de4517501180f6404225fc4bf05d14a8e208834aa50312ac2548ffb004e0c241f6527f819a03ba936c33501520dba8f5c5c323d549a626d84dd0cdd498e1fb92cea4af16bc12452518272108a927c17f02ee057a924c51f069948e602e819086cb027c29e8364a3970afc83d87b49caf395c117822d1d0d395e72b82371e7543e687c8f51046e396a87cc22f045a3a92845c575044530361fa8c0ca0db119c2358b9aa0cf083c11c4d538a8e12b269dc44506624764242817502f2109432f901e9a03195c32f864093bb1a1c2f749c5875a0f141e18d5319dd25b64e2837713b9255e4ab837712d931860cc814a981b19f49014bcd893249221c2c38502fa06142778c61181a301417b80e1179a34040af84ef05ee34cc0a3866b0cb211bc23a89d3138615841bb89d49a0319ac32c847509de4c2468790671a75303663092dd070a19ac32c847509de30346808c011a460bdc9848bcd1a1634ac833c56106be15645a84d01870a13bc1ea92ea981b0e1468083a707aa11bc2398c0c9a0310a496e846f02fa06142778c0105ee051c0708bcd02be3402832c3d51831410613d811ea06b29041fa8a449aa74b7466b4d378ae21672693ca37148a0ddc5234d13a5aa274a682c2c7191133ce5a88b8506f225925f8cbf118c931861c282f509de0c5a5f8cbf118e613bc17b8bcd1a0a)) (q (ReplayFast.packedGroup 6 0x12bc01e87c125321c9c80e87331a5201641958bb3846e3132195cbb3093a126c236846908ca00fc069802700f20cac5f38d1880b311b4235804500b20bec6814be78112021c81947c1876a0ba487d839188d211ac2b283908bf311b4233838128c60b8a20ac117196d0bae234846b076a159420a82ea887f189c21f4415a1f60e421ffcd2d19da1054628846d08d2355c5f383ff1aa217e43a587550e66407435e923b1a0e305405c8ccb0f82325c68d47c1869e1f046a44ccb83c611b42358a29060228b263bc46d08d2145c19445f987fe52046a843ff9a5a33b4263841518a2355c5f3802d08da119c665873d0e721cdc35987710e9e0ffc1bf855322060c3c63b8d0703b217e2665cd5717ce34b4676846d08d6332a1ffc46b08ce171c1ff8d3c9aaf34b46768d5725fa1d2c3998d2d19da48ec1888d06a47711b4235923aa5fb34b467694811aaf0c546a84d2d882a314423584671a7a0f0c97e8724992f01f419544159aae10546768d2d1aa2325c68d846d08d211ac28b83290e821cd4a3f4ccb861e332a696cc971a3634b43a5948188da119c6ab855906fd34b62368469203a0ca428b8d56992f105467680431a5a0d3c6ab82f3247a12bca408d510f5215648278c969a5b1054676804305b211a46a48d572906406c24c849d098e35442ac8d3d290e2c9487583a71a59521e6a4846d08ce34f48b28b2716362cfc1d38fe3067e34b4a42c0d3004d520e6a4841519da010c16c846d08d6119ca418339066e0cc48b288a3169e2d647fd8d3d074e34b41ca93b985b20bb49dc5483a2ca352420a8ced08da11a4235846717222d845be8335008634f41d38d2d01a64a048755481882a33b4236846b08ce1cd43a6837f0ab23544a3fc315061e2f9c665cd07009a0bea5dac46d08ce51fa20ac41517ce11b423392990e521d341c080b91829105601f8bb508da1194235846725321c9c39687330ee2045c0868113199634f41ff83fb0ba60ea41dd8d511a5a352416f80d30626341c20a87ab05f2064463b84cd0fad51fe94c94630701519e236846728cd51f60ec93d0990b07646424081a03202040f6812f0d35105620a83a3073e51ee2dd91e8865f145c1975479805601b2a3bc30f069e4e8aa3ac5970b32354a284c2b90b7219ba281c5090a0612b272ac237045e39526ffc22f1bfd51ce2df83eca8e315d410f546fa8de23142c788eaa8df164c2c588c0a8db15dc2b9866ea8d716ec337857707dd51a6596858b1655519e94c946306fd519627081d2a3ab083c8ea54638e9e1caaa30c56d0ad619baa2fc5eb215d4ed60cd867f276a0b0a314c601086218a2888c50f0ac1330604f9110997f330465f8190a8bb14f40dd87b4a8b71b3438d82bea8b316d42d984aca8af3dcc7c183b51ead485607f81a90b72449413f811f26264852a2ac27f0fbd514e180909528a3061c1b9544f8a1e4b3239fd2ad0e7e4a92a26c5070a1a1832a25c6870c81512618091fea88f12f48cf54458b2e2772a21c5b707d951061cd8426a87f1a3c23f543789ce19ba9a9d353286d50f685c815ea8771a3c242543981da03ac15d9129032204d48bf54379492164c5335435835e07f28cad19504c550ce1d58f74a863066c162542fa5c60b12a16c43107123f3237cc46d056614f437c81f2a777066c9dd47038ade0e720b0c16302c21c0a9dfc71d0e321c1438593bf049150ae32f86530ac14c6608591eb205e462c98c5429a84e141430654278cbe194c2858560a84b1424281860ca84703fc1314385870a0c9aa10c1a9283f1a3c298541585b65052a0ec6810cee2c424f1c4390856278aa0dc4bb24c51f8621587e0a75319f49d453a18cf64e8225fc031097d4d0625e92b8a64f1a3c8a6530f8c224d028e1c5c3264d462e275930e975304148c54a9b8c322ea2543c469238528065008a9b150e2b7254dc26d04f22a6a543c271150d50667bf81db1d95505e0f081d71de9505627184aca82719f423e5411a0960b8a5b1cb6305cd503e0ed8ed2a81b3b340ed8f84a8170794373871ca813147c1a2538ba71640baa03c30123d53a4e3e6911f07860ea4749540580ae4faaa01c9990376265aa00cfa903b63b729ffcdf703b638ba0e3c051038d3e8e7ee81db1df93b6676c81db1f454fee9fd8a30a7ef4fdc1368279155936166c281e303b23bea9fec4e5039d3bde88e8ef8940328cc50b826f1401362677b81df03ae362277bcdb103b23b426e3cdc703b6360a6e4cdc903b23bda9fdca2f06ee28a29fcd0a1218a40426e8d3f91dfe07646e853f983c6076c6c453f7961609c454653f5944228241378a5ea497020c92553f3875a0efc7e64e8f878a0ef41d58e8e9b9b0f146b74d859b0a076c6e653f183b237d29f7c1df03b23b4a6aecd5d03b6358a9f6ce611ce20ed473353e7896e3f826c3d3ed27ce07840eb8d86a7cf4f9c6d753ed83be078c0ec8ece9f4f12dc25e84c31f4d4fae2729070a7d313940fb9070a7cf076c6bf53e5a7ca0f341db8f7aa7cb3d7c1dc8f549b2336440ed8d7ca7c736ac0ec8eca9417282c53153e183c6076475753df86ce41ca9eecff7024522be45f88b707ea22ba7e4c3a9078237127cbcfc91f3e3eac1d58f969f933f241d483c11fa13f267ed83b51f914cae0d8932aa75f15ec9d7519f8a3201ec8cf8092a7b710bc59253d98256) (q (ReplayFast.packedGroup 6 0x307c19b9246985f11ac233846d22322d62611cb6b061e11b4233846b253e2d6260fc397072a10442568343004e010c3c187c096d7119c23682eb07fe2d3c5b58c15982a0f041de83ab19ba104466a4c1599b20ed41e38d1f082234c2608c46d08ce164c5a74b6b88da119c1ff8b4f16d6164c5b64b6b88d6119c2368b5905d62dac45188a5178a0c6419084df00b20e542568bf997f22c6a5b5c46d08ce0ffc02c82eb178a0c8418c84df08d62d645a788a3114a12cc213817f07d616dc5b54bc587fe016406582eb178a11b42338b4f150a0c4c6084a85950a34d2608c46d08ce2d3c2358b5902020ffc235846708da2d64a218b6b8b1e2daa5fcc33708960d425e2c46d08ce11ac5ac8311062a010469a8b4f20360ef46a0844b16da0404a21858916d523566a9836d06e60cf40c3947309591bd60c08369084d0bae236846908d6119c46a82eb17222d8437a841587d20f9c0c3866506e50bae234846b05d610542358469237a0bac5cb8c1107fd0bae8de88d507fe2f145fc8bcb06020baa5e5d41f0b6e4dd25e2d1bd11aa0ffc5e283eb07ce05dca0f830117952f1623684690caa19942988179178a407c5a64bc591aa1954298817707d20b6c23f90d30b7e16dc2dd91bd00b22f141ff4c07a3520b0a5e2c469179611844598bc491ab11a423588d5180e30548de8b96982b23542358469180e0ffc86b868f172a30462c48b72980f23541ff8bf90602301ca108bca980f46f446a4bf98352507c29886550cae1a2c1f6945117952f8e181854b06e52f2e236846905d62d32542c3c119c12356233846916fa119c234805907fe2cdc233846908da2d8437a91ff150a11ac5c891eb1556235416f926d1796061c7fd810906e60bbc0ea8319007e295c0dd911c979751cc84a86650b760db45e2c33309591d4e3a98cd5079a30ea3a9c3b50ea52efe1b6836f0cca1e8e0c383ee8eff0db41b7865f0302109a3b7c46b08ce1d443b5c44b165d1d4e1dc8c2e8ea30db41b7865f23a1107e20f84210cbe475a3a7c143230d1d2e234846716f91d06235846716e91ce65998b350b122c8a175c46d08d20baa2fcd34906d912ce30a8619095912462a1901e882b50845ca43f98cca0d9c1f7438189ba16ec25642f19642162458f42eb96ca16245b340cb87fe032c178855909de0164236846707020bac2488415096648ec1fc87368967333c67882f300820c7a248c55908da119c1bf874b0ea21ccc3bf923b182a0ef467b4415896634c42488cfa87f31d3c1bf438187fe032c2ac84b308da119c1c085cb06fe1d343a987a90f4640fc27b438181960bc466c838106222f4a1c0c3ff019612cc2fc42f18ab2519a065c3ff09660bc40658ce685e334e439c83ff08da119c17883bd1a8a0d3c6088d19010a1d0439a874d08290bc61ff846d08ce0bc43b5876f0e661d3c91d83811a060fe46084bb58082406a5d9cbd3078a2eda3e0cc43078a34c23c1c3bd079630fa3aac0b907011ce639c805907fe45045d9473999ce0ffc25980cb819634e237ac46d08d211ac2338b9106022d82369c68b2299193e0ae80ee8bf3078c2ac846d08ce0dfc3a687530f521e8c28084fb0b16123429342eb88da119c63b837f01231d343a0405985d60ffc04880588a4b1a342b044418d1a16dc2f7432ba4aa1cf2178c46b08ce4af2048c32b0ab20bc40a2846908ce0244681923b0e721dfc2928d451a720ef4220409186561564608803505e205141888be303c602e4236846707021d5435986bd28f2001c048432b895e11b4233837f0e961d4c39987a324760cac681831117c634e40f185cb0a01149611b815d18991246267923b0b96110e3998bbe85e312bc19582f1046e08bc6268745195d105691d83811a060fe605c831117c50cae23684670ab20dfc3a687530f521e8c295848b091a162c27b42eb80b2131c1ff8c0b098e0bac11b822f188e32ac021874485d735341758d41046e057462342eb828a00d423484670c4e110c3c186bd18d2323a02cc05917f20164236846705d60e043aa86bd006a496464142eb80b20ffc05c8bc5046e08d420a8c2e85c7164c80341718a32456a065c46b08ce0f042e582e325f60fe202cd05f00b102162368469192d01661ff849900b22ed439385f9203a02145f18c77007a0bac5e58bcf082243ac11b8bb6810b1ca43a6846d08ce0cac1c0837f017212bc04280692311021611b872700621cb43b887970e621acc292823500de076411786f502e2193c0f9870f08d61ccc23682fb203a31dc25787c120320b44325816b02de0a2c24880cb0016021428c81e88923193c32687c30da612425f3c5850d9114963df846b0e6611b417d80310d66193c326823500de076426c8491a03a31dc25787c105a212645f384910d92149460f864d0c8a11ac2338ffc892312442c3900a976b12bc3c78be3007a428a2fcc72d0efe17e45f18bd7078e30522fcc5f907820f1c69845f98e5a1dfc257832b182a17e405c8c0686572ed405c8c1080b30ffc02c8727253101663ab8059076a0e4202cc059203a31dc24c84af0656307c1718c230e59307e1e083c7183d308e3bf877108d6119c1fd8c15183f34c468f92951a1930562348467087d0cae02c8499182a0cac5f34c15846e30ea5f3c23717d90cae11b822f184603741118c3f050a0f0485a8c1e80b3) (ReplayFast.packedGroup 6 0xc2c042476b80b215fc32681650c8a15643b5477f810a1a2c1fc85c70196166c02c45f98caa04040d49279023d0fe6042830b08d211ac2338b910d1e2e52065c08501961a5c345868f0bf201642b886550afe192c23481650c8a11ac1fc8b9715f22e548b284290ede0994137918315511dbe316918d2515032e23385f908d2021432a865700b215bc2358b910602032a2fcc74b010a194c32b80590ade1bd419885f9084606041b9846b08ce0c04597474b810a01643a0c68f0d16167a2fcc08500b2194c32b856f0dea0cc41fc85f90e811bd61b686f5203d1d06235873f88ce2cba2fcc08500b218e4347859e87f3021402c856f05e3195485f40cb8f460dca042c0590e8202142b780cb06022efa065c059010a15bc3a080cb02020fe2065c46505e102163a08059010a132426291b6810b1d043a585f921ae02142328467116e032a2fcc2df05ba0b6c2fc40cb9aa6032c46a84b3095a0cf480f818d0e7e19ba3a5d0d7010a1d2a3a0d0d7010a1d0220fc44708fd0ca657c82791499021686b808485f715b42b79250810b0ca42e380590b3e0214234846708d62e4430880590c7e0bec997856f083d0ca604280590afe192c234846502d60594322846b08ce435c5c888cb119241b419489db01ca4d145ce861128ea165c2cc863f0efe4cbc8d1833d175e1dba3bfc61128ea165c2cc863f20524cbc0c1833d0edf411433743ef82d619141328119029202e45db42c58faa1c8c1624329810a435c233846b00b211a45c881a107de0ca42d1856d08ce11ac86b808508d22e4485d8b2e87df04e4636844f2346057a194c059099211a4233846b17222cbc226835a810b0ca40bc8187010a0fbc298846908ce2e8420ac5b721290fbe194818700b2171c180876f228e4252175c317176a0c7a042c329010a1ce41f784150e7e0db419e85bf00b2119c175876f8992131418b476b85861d4e94685d6882b021419483ef082a1cfe32e83e50de90fbe0c6818708ca19bc18083ef08360db239cc0850662471a321c7a7209d0ffe24e84ab0b350e462b790be86530214180837285e351842b7856b03120faa175c2dd0ade1044256847f1129021633291d280b3021486b808522ca0bac042805908da111458a82eb010a111402c868b0d1e0ffc23682f080b30164185c6570caa514a065c4a1094a0c2c46a4059810a0bac236846b00b2032c3478b5d1a762cca065d0d70109016604282eb00b20ffc236846b01960ca42c4864308fe14c4223817916be0e4480f464387fe0ca42c4808505d611b4235868b16be34ec59a43918f063052194c46d08d62d2c17580851a7611ac59140cb8b8e021417583ff08d6195c23f8445088e1ce2042c2eb07fe11ac233808506520e4460a86430602032c80f873f0b1e2e6a39fc6570cca30541b885f30a8642441cac2810415032e2358467010a190c18088c906060e5416f839100b20ffc232818d06d6032c86f85730b1e164c836909d1739032e0c381790722190c1ff80cb06522a14189811c8c8702141ff82eb06520e4460a846b08ce0db41b78665030e42543b7859317390e561ff82eb06520e4460a80850efe0ffc175832907223054042841f08521d4c070805908d6119c16d83010606232425986f52552276c1ca876b17390e46042846b08ce1cfc1c8439588d6119c46481650e9e407c56586651aa6190c8fa439187220214235846717890e4604282eb00b211ac23382df072a021423584670e7d0ca604282eb00b211ac233832907221cfc16c846b08ce0e565ba8395116e23521c8c46b08ce0214065832907fe0e445d9830f178b10545ba4bb388d6119c18f873f86022dd21c8c46d08d60c4418a91ff19fe34941c887590e6a0be43d584cd22f231aa194c0cb07fe0ca439f831518850ca61ff805905d602143c1832901962ecc5e2830f06da0dbc3328187015202b484a808505b20bac02c846b08ce23246a9839b004e0bbc5974bc59a6a0f146234bb38f060b6423584670086034c80d8bb30ea20c0418288c9004e12cc8ef4bb381a6010c22680ee96d7195c1b647c18602474c332836c8e7f0ffc02c82eb010a1e0c065846b08ce2dac20f91410e7e2ecc1d58d250f822f3a5d9c085019611ac2338d3517a61f061879477017210544b547838662406c02187830f8210445b5cb6b078a0ee468f4b6b987e0eac61d473f97fe0eac601432985b20214175805908d6119c25084a50606152c46a836d05f70cc45974085985e2dac39f830f08da119c02c80cb05d611ac5ac88a3114a2f1460f8b4f07fe11a42598c4d072a12b4289808519ee2f4c17d8d0c810b11b4233805905d60ffc5b58bc5169e0ef40428bb317ba2f5a042c46d08ce016406582eb08d62d6445188a516d6307c5a783ff078a0ef42598c4d072a12b4289873f061e11a40428d1119f60bee02682fb0e6e1d0c194408588da016423582eb07fe2dac60f873f061e2f745f68c33186e0214026901505f52f76233846d2282112c6088b6c8e7f11b40658bc5183e2f7468a8c0b1a9a02e4015873e989b109c0bf83e9061e310e69a83ab1a49307e2368467183e2d3a611c13d004d307e5b58bc508da119c45288a308d62d6417580cb00b20ffc6118d35063e0eac1848307183e3492611c05916d611b423388a5114611ac5ac82eb07fe308c1ca8c2f095a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ede07f931a976b170c99e4bb388224eba5d8d27318b12ebe30d82969737083c8f7920d23c115562aa912a972f148420b834a972b51b41d14b938992168a5c8c56f16d310441d14b658b7251525afc3f30bb918c62c586308ed7125c3b54acb88e6466a554c12b050d2a160fa9070949b00fca424a3b82f6062408e475d8eba1e224acc679025a10d48d648d58c8e0a2a452c337265d225624a84a10b451e9613c913e84fb09f43bbc5b90bed1d96209839c8e134f949f646fba8d2164c9a546db89ea0792361c665280a098235cce551e6e08b473e46b1898612dc7ad46a187520f04712464b9eae3dcc1db8e688c8b127c24b85108c57128c24d85108ad7129424e85108aab40bc548453ba3d6462c8e144fb84ea162c11c44818b72097a236c46d056e0ad45fb822d045e089c6168ceb196a2f6c6408ce5097a4d0436e86db0d76412424082ab0c424a3a240cc81006a0514634446d856e0ae492e8c9c889f12f4374934082ab00fc93f81552065107e4da8b2d08762c9a123d19d18d1032603d869a8103302401a808119be130c12382e90e621af4064872b20923234059846f08ea351c1ad904f20fa0dec58d40c9a4b23232040c08117b2032418a841e819302045ec8c090192337c1888cfd1a8e4d0436c900f062a410c193428986fa28ea064cc09006a130c0db86dd0e5e0324123c2471a964b7469183a91a65091e1e683b5089e3112064cff51a8d020660480c91a961304040846c812702e462a4081991a01ec14484c1048e00d45d8847308ca11d40ec8c67225633f416980b90902024c6a386b70a32467c86393f901021b243128623042214ec26992c6891f47343c7446d848e0c9601a86b1036d0326064824788e611d4025804d064903266048c8d00f611b466f84c925ba348c16b8481017e091c0648c451952010c989857101de0a8c2d14481806a1a8435c848e88db00d426184678f1e1cc435e848e88a70eb45a5444fa5be348a123c0c50186091a20fc32703c2078c0ed8cc317b20e146a58237022e3112144c5670aca091e65493071a4505ae33c82750f621c7499b871a82c319dc8e240f384d6083c2d786030ce6162c20f86fb0f761f2c83393010bae18b43158039077e12c4079870f24220a2c144816b025e1464384855501d2418c36140f38b16180c339820f04d6107c3e5862b0c5a10a42d787bb0bae12c427786fb20ce4c0401c80e1277e05843d8823b0b8e1c14123925703b61344078816f01e61c24299855508a6113c3d9828321ed114e1df843b01d21e9427d444f94ba288434a856082c309ac1078160883f1c0438593c085f716dc1f341658eee1d92065c2bb0a9a19ba042c3ef0992120423f81750d1e48ac17d40598196424c04280590afe192c236846902d60594322846b083e2d5c572844f0852119c5b381a9283e2d945a6856b08a6271c9a2876f0f470384132874b820243da2b5c08508da11a458c446781960214236846908a22c62227d1650195107e06583ef083e0162224c44922d1107ea10859e87df1a2c20f42fb8846194c23f40cb810a0164236846b08ce2d6417d810101960fac2b585b72369032e235846708da02145ac80590196113c18382fb114a228c2b784ad236a11ac233846d010a2d6402c80cb089e0c1c17d830f062611a45b088a5114612cc23285eb20ea05ec8168b1b0a3e0d5217dc46b08ce11b40428b590e9616dc02c839108da119c042846b16b21d2c2db846916c20bec85f839707de1dfc1908783808603ba3bfc03f01dd0fbe233846d010a113c5a783ef0622119c2368085114611ac5ac844f060e032c45284ad08d22d8402c8bf90b450fbe235846708da02145ac810105f6272408e8121034e06940728ae707de25623a5c46b08ce11b40428b59019601643a5817f0b4215bc2b583ea8e97032c02c85df089e11ac233846d010a2d64065846916c2229445183070966016421190bf0ad6166c2258b1a82830504611444f88ce0214236846b16b20164227856b23d1113e233808508da032c2358b5900b20404a2185a085f711ac233846d010a2d6417d84a1060e1d2a17dc2fb08da119c04280cb114a228c2358b5900b212b42b7856b217d0bee233808508da11a45b082fb089e032c02c876b894e168a3a5c46d08ce021402c846916c20bec22780cb0b3611ac5ac873f8b6e47a22fcc1010653068408e42fb80b20214236846908ce2d842358b5901960ca445182fb114a2a6c88c84ac86530164194913d08da119c042846916c20fe609c83f886530214236846706510fe60d0815e819711b4233808500b21324065832986b62c6a065c059010a11b4234846716c215fc32581650c8a10a458d844b01962db4a178ae681970214236846700b2131426480cb040e2da42348b61082212540ff8a3b25ae2d3c19485591a4a33841d48d34865335340ed8c7081970164264808508da119c1aa8b1a810b021418583290196021432b865300b20fe42fc91d9066218e480f86f50b3605e40c391a30bd2047a2fcc46b0e961cfa1fcc74b08d6119c02c84c906522cbc1988354865302143bf86970ed60fe4065846908d60ca413285f88eff0214234846708d61dfa3b5c08508d211ac233876b0eff0c2c5c8476b87f211ac042869308d21e0c5c9869715f21dac02c877f098a353427a8a4c8f07) (ReplayFast.packedGroup 6 0xdf40d287e8835730440d5820a98230a6441f82a7040e0a941028851109a20343f486030cea04ac0ca88871089235646a82489807164c422486582862192475c49d0956168a472c54903f9238600a94252161236e2a7939491af0054346850f2241232e8869034918f134425b81db09f923060bc818105e6057a45cc5b509d91f3688f87cd1d2633ea458c67925c60b02281c0150c2e186c28148a987820eac7ca489f877a0eec1d38f98912710cc21e8439174521f60cc8197032a24f2432c1b10c3a0a5a42fc187082920d62a1882f8d1a444240ec4270842184423147ff802a061c05480ad0246293408f47fb8616425a243ca451312286c9998a4a802b005424347f18d1a490a012c5b10049190e228943e895310e49b7449b855a04b494943e38cee11f216fc58f04ea4ed216ec5af04d64d9216dc38905b30f8c0b390f0804b0e2499d401d9c9208bc728401590fa190c16d943f05be005416e88e4802b0b7c32182db287e22e400e881d004a005466c88d708660b6216ec64305b650fc16f88b9003a009400a8cd505b303bc16c42db8c86459416f82dd05b50dd6134938085bf0b6c1f884770ff50b6632182d905be128a00ec64305b20b7c665849b222a007446388b1119610ac1ba84a39fd239dc1d68f9486eb126c3219115003a232c66588c7116210ac1ba885f105e09a425181172795128e32182d905be3dd41d48f5886eb09fc2dc8b651fda513c893807706ea22a43ff401d8c86445466588930952190c16c82df07e2235c1c48835003a09fc5b291270fe209cc7f88f74803b20d4321801d09460b7c43281d304d2227c7ba8eeb022e07646e1489f85b20b7c1dd8ff11daa045c0ec8db49127190c88a8ccb05b20b7c25483f11fd2235c1c48e73077e3e52254c6431985126e44988c10c86332c254849b05be168466183f311c2236c24188eb28de50b2449c89f119645ac4494b6b874e39ca468cc1107820ea47bd48cd82fe047a460c3f107ea230244fc8b107ee234216ecc4d11c10b6e60188cb05b60b748b788cd19ee1ffc1bd889f16d6435a601c8b107ee300c46847fb8ff60fd445c4c4d87e622e2610c3d51f211a863508e190756387a45ec71927a51fee16c82db118222e418b83190a1e01dc45e837d0ff5300e16c82db1806227c1bb83170a1e2332601c2db05ba300c9d187fe98070df467388cc950f48fca184879855a2a1c39091708c8721e416c82dd0c8523160cb812d029522d630086790c59226603e80350986147417492650e4d22460ca91f490f3009416c801505be21e43278e9290f312a424d88718c7e168a42ec1850cdd206e6018e1a902b16e412e464386aa2242315d0190c85121e243862b1036217444c88150952009424d8015112203bc2d180e5087218fc74a485d903618ac40a84a9004a126c16c801505ba0b7c44880ef0b460394672863f1d2a39d47468c211d11206e3158025002a22440778cfc8c574f2c154862b1a22224408b8cfc8c5712a424d85a2890f121c15484a90936168c8b593cb05b60b7c6888117022233f41f488c5117222c403b82a5053e1fec43c8871033a4edc91188c104fe2172243c4a9004a126c00a80ef116a168c67e881b118a34449e5811904ca0b6416d8317189a23043159351090e22e2626c2650502508443c9333117122d66788015004a03bc9e58d1519fa344445a881b04ca046415391b310f2313445c4d1585b20b7431f83589a2312a401282d905ba345411a82271e923f047d0822325320a143938d111e353456254802505b20b7468c8f5704464a6414287272032345268cd03b1e5134567b590b71e1d1ba601784bd0dd206da688d019216d34360ec8ef49a0f499c8084d03897614ac825878e99ff197432985f299fb0b6416f911f1f4233ee74d83b71f9533de03b93ca99e3112c66c487985b20b741aa887899db04ac301888699d710ec0cc867707e2444c8d8847c99cf0b6c16e8cb68fe308043f84ce5888e3362670c25503a5337e0f193f08fe307fc3f848a986f20df44544cdd9bfe38aa66cc2dd05be4aea66accd5087a10ec45c4cd5903610dc40e47f184061fc2443c0e50b264d1243ec2db05be4a7a3f8c37510fa221c1bd87f086eb153c16d82dd015e0dd2667cfc71f360ed47ea4ccb8272478a661c2d905ba0d644484cb78a860db265ad311210a03648144caf8aee0e72655c27f237d28d651a8a2e995310f44dd4c9d9ebe08cc73e4c978cde106c5ca4a35930e4ccc51a4c8f84f64422646d03302bd320e09f808a990302241a64c7789864882638c5c3271531b62b785a298d73a6c1178e5891ef0df447b4c678d0e17da628c41108b93136217838a988f0dc42aa4c45947a0de452e4c43a10a04fc8194c3f889640a261dc68f21a530de1f8937c986715bc1d14c2f810e148a616c6650cae17da1a0c0a90681308e2cb85990959307e9748fd684fb1a4413e4c158576029c044819094a70fdc1f88a5298233d541d58f5e981739f41de8e769813302474c83c11d4d30261e183cd1fb5300e3508e23076a38a2273c4e70b6e0c325ffcff5006e47325fcc30d093e0d325fbce79078a3ea25f6c41108bd2f762e58edc97b30b6c183810517b12f6e2e58ed297b30fac1cc84ac97af2414137890086830d0480f4bd38a864e9a5e7c101178b16dc1f54bbf89c2)) (q (ReplayFast.packedGroup 6 0x8c2433c8670c5612ac0d88023093a06bc00982350466089c760925b1c69219e31581af03623acc2558023093a004c116822f1c6e496c76948618d6e40641078c588c8730b4417462b8c5606bc0d8864301fe098c42bc65521ad1a5e2ac90f88c571a5c31582c710ae220c0d781b10c862ed44408265029207bc10587ef01fe2d9413185a70caa19940d1c88907ea19f40ce856109de17743e1878d0346504a42bc6430c560b1c132814903de1a5c1058847100644ec342871d0f7e06bc0d88bb50ffa03fc5b28263100e169c32a866507ea4e142b04847858e05240f7820b035e06c45da826503360afc38e87210f7e1e3442380ff16ca098c2d386550cba19942b08857119e22ba42bc4ef0d0a12ac2ee9123085221dc32088bf086e23a2423c26503360afc38e87bf035e06c45da88c901fe2d9413188df0b4e1954332867f0ac213bc9ce8b5f115d1fae81482aa8d2f190c0d781b104122d942b58bb50036129403b9091061a0c7a321c62b058e05240dd82830c860824a108d108c8718ac163814903762154141826503de1fac105819b057e1c8438d86cf0f32190c14f82a910a621ac42b86030cf246bc431885b0c5b164c21b862c8c8721543f5819b101e215c42d91f710c2219442982ab0952190c431462b829206ec34b88470fd618ac1398855054a081c14c82a7101e219c429886b032a19d40958603110e216a315c697029206ec423862b0fc605240dd880f0046004c077885b01ca212e0ed8e6c8fc705243f581ef053e0a94154885310aa082c435819b057e45bc38d87991a46425c42b86530d1a42ec434885b10963132315c62b22de05240f79093041518ae0a481bb0fd6218c3158855040e21ca315c149037607bc15e820b0a1e21a4431913b0e421b3c38e87bf0aa61a1427787eb0fc6348c42b8c610c56349405c8d1e98c315741898315214a0db41ad8179030e0cc408f886101c20574630880e9a4b05240df81b1035e36243158519017236540da822f0a56175c3d385a90d91211e0a481bb0d2e082469288471a2342446884d25835e01dc6c34d2390c61fac1bc88589a3f06bc6c681d71af9346e0d78d15a7c23642688c86310b20ddc43348a391460d5267ec50f0b6e4b3267dceab03b63c4242ecdf103b6384a0c1c18310b933de0cd82c299cf19e4a1844a9833212a2454c3bd11511d962bb876499cb18449ab4cdf827a510266cc5b32889151e342941c8683151c1a04cd5802a07bc0a49128998710d49a34c8f88d64792626c67926b91c1e1588706845710b41154c11878a4fca601c19723ed025633f809491470d6c226834c90ef143c8da4843908605240f7820a90e70df44334851a27641ec0f94243848605ca427c86b109e3354407484f901e214c665886510c121363a1924a908f082424e84a5108d212e431842d10c121262d686d4908f4c9c2884845806e31a2421c1b1035e323a420d4172831201688488208d2f06c40d79108834721fc21b843911160aa440941498292080c0d142318d1215820d1c697046205240d188050feb1fd4451837b10051fd61be83770fe92016118814903462014453837911b91a5e100814887ff3b440ed8f8a846305241008230850f066c9e94231850e45ac0d890d70ca606bc0a4865703fa060414b868f0d2e1a2c338820303460ffc3f68841046222ec1bd889c9083205c1bd881e8463052410181a30462239c1bd88ac8463129424e8149050e080c28881a3087a08c4420837b10f5210621e914b0e361e64420837b115521060d7935d0b12208c7d188b5088a21ca3f6c8050fde1f9440487f7100e1fb48a5843d231a4d7241fc4330f7108c60a48203110a207c473823110ed20f6222834c901b06bc3f4ccdf1ab918ae0d7851b9be207646af428d84c60a0a143c14904021fcc143916f11350a1e0a481a306f622320d1c0af0a9e50d20b2c1650f7105266088841029220340cb81a310a20a8441f8ce7057e1c843678287189a212a143c1a310a2457442142318c0604ac33c819722e24f648c887190e361c2c3cc82310519068e0a48621034508c682c81ab8c5640420d1c851101a3044118414982920a1c42581ab0852068a143c1ab0552339442841ab853e20fc0a482a910a206ac10487e88357180c60888410cf2066c661871b0f32300c3164149908e0524154880c829305240728844829330444208197109a1a0c67382c30e321c2c42382a1107e04ac0d5814905160a1c2fd851b006a01ec42481eb10961bbc35d837d24b106ae6088841032e21343418ce705861c843679117041e20f40d881af0852211c0d580ff21fe098a424cc111082065c426868319ce0b0c39086cf222e10a442381ab0d161902423cc1110a2336440682318462212443282aa84633044420819719861c6c3cc87210e2e1b3c38e870519ce06bc09684350c02332c868814b0816213c118838716ca2f3c41e91e1108d33c621a88c499b33364673cc11108206bc13a8267109e2d9441e4cd999b21c6c3cc884d10a20a7c41f884322d6212c60186032182339621b884499b3304442092e7109906ae0d588ea99ab1f543919170999710d445a4cc3982221040d881af0f6209941339109107906ae6088841109a06ac154880d032e0a8431f863b107e1214425914b0e421b3c626c4a9108906ae42681ab1096) (q (ReplayFast.packedGroup 6 0x21dc08283e88b2313142f58d36893b41443a74171824e17ec14b416f82de05c4132816d040e237c13387f482e305b40b78171040e237c154829f0fce20ec411819b0f621c6c3cc88270c0619e48d788330c5a20aa124ce17045e37e20b8c16d02de154c24e87e506ba081c46f87e71016066c15f87210e321c6c38b870b0f3205c44118865054220c441d89591996458c21a918f0b224a94802905282e31b3c0cd8149013a05b440582b3036206bc142812b05561a240b88821176a20b4235817301e2098c87f8429215a20aa0b8c19b0fed05be0a481ef02da238c0b888431042082c3f6883705320a9441d85391046202c33a8603041e04ac0ca816e848708dc729416f82920274159828b0e1e1c4c38887150e0a1bdc3da824302de19341244243848619423fbc12b041e47bc14585fb0c8210a4856888f089622ca135c611262d05c60b8816d036206bc132826b102a20e2135c26b029207bc10588e302da0a9c152883710762ec433a819519da20aa135c16d04d6099c4128299104509ae0b6882082e305b40b8826504d61fd60d881af100905c60a481ef16721fdc2c6858b093a1fd40b681b1045e3cbc6fc817126811fde24e814903de06c4798820b02da06c40d791090532208410788228feb06c43f7cf05045e3c5224ec7ef040e05b4255849d0b421f943f787e7104a1fd433c8685107620cc31f943e8feb1a3441285430afe11d4a18871d0dfe1fd441d863505520a84284880b104620ac41080e504ce419a3fac62111d51fce21a88808fdf23ac3f6c14903de29323f2c7e511c61fbc3f688a7110a0de484988dc8fdf238c3f2819b0fde229c1bc88dd113645ac40f88bb01ca4594228844511ce236433c859319851fbe47187ed8fda0de446a47eda2de23a23f2c7f5102e1fcc3f2915d10111f963fb87e52842201a3f2c5c7212616243f6916b0fc91fb63f785530cea18840a291710fda1c6c43287992372200240bc37b111a45744568675102e424c43d4817a2ba22b4a18871b0f3245ac8b29421102e1114455889d114216246654c23a46e40748064bb182da202a526c2a7041523a60b6883291c705b43f348df82da209246ac16d1051234e315811c919f13142d148c980c248e245fc50d0a0e12b2408c81102bd22de435815e915f09542e2488b815a009a444c19d21d1220e52883771471220609690f11ad64c8243fc37b263921de1f391eb0b76088243ac17900a641d2280c065004d0a4e14982aa89ff199432b85f08913140424484fe805b00b4037416589c650da012c165004921be13a92c50f61005600a8c2290db005452644b3802a12ca1c0c0150701050600a814090d700548d24869802a5132433c0152849218e00a945890c30054a1c485f802a51d242dc0152851216600a93dc90ab00549954853802a4f0a427c0151aa5211e00a9212903300548bf4813802a4332408c01523911f5e00a87d6901f0054885480d802a42723fec0152089183600a860c8ef700547fc462b802a3fda013c015004d12b600a84ac848b0c2c86b41a38e3a1c64382870b11a905b60d7862b10ce099416381a304761dec14185e30bd617a45f8816d11d62eec0a484ab0362008c24e81af00260a8431a925b0cde391471a8dd71c6614cc430803524b2083c8e5886c82db05b412288eb05420394437424591d60a84154881082db06bc2f58bf10bd2178c1328bbb029206c40b6824511d618841548635103219bc10780e70a6637bc75f8ea92396511a122c813055223aa0b6c2851776051415586350cde14cc0b680e510fd05b60a48197057e1c7438c87050de607cc0b6820f04891dee0d1823b10ce0b1c141862b101a1dea3f1c5b723a51dee3bd862b0046004c07787fc8ef718ac406886703460aa414f82c70c5606c40d787fd02ba50fc40787e30ef63afc1178f028fc706c40d7888b10da1f8c43f480f836206bc45b887511c61f8e10785931d811dee31587fd02ba054c43381a3021e06841548145177605240d881af0ef61c7438c86ff0e0a1bcc1ba8cc10fc6211c31392b711a622b442f81908fc7068c43382650c5606bc6fb90671d6206cc5d841a390ce0b1c132862b0046004c0d1827f10aa1f8c40687fd10b603bc14f82a902ba214c435943f0c06164c431843711611f8e0d1886704fe213c3f182a9101e039442d484f90d2068c433827f0c5606bc3f182a90c7e203c42d943f1c8210e443147e38346219c2f5857f058e09fc42a82650c560524435867905821c643798cc110b2213c84887e2909f21541558285109d21a62558023093a004c92d4847845e3aea406c1b1035e08dc1168ec08ffb06c40d7932283471ff40d1862b035e06c46f784ab093a08bc2d08df68ffb18ac0d781b10956127475f822f0b423c0a0d1c7fd10d218ac0d180b3041201dc2b588771a35068e0d188068ffb219c1638283101a1ff2401d0a1233a14aa3fec867058e05240f7820b035e06c407f82630caa19942b081af0362219c16380ff04c6169c0a481ef04162ed413284ef22de068c3f787fd1006067c9de41a390ce0b1c0a481ef041645bc0d781b101fe098c5da8265108e199432a85a71102068c441480d835e18ac05982090ad601dc68d880d1ba221de25e80350a3212ac0d8849d035e467c92c86210d7a16743d792291d7a08bc780487389de) (ReplayFast.packedGroup 6 0x16445fd8cd719b6208c24a86af19d233449a08cbb0fc9208e1db81850b22327c2b8818f10e202022c8c18f01022204193838503b612dc645863f071a4b740c290af09920c442e385a309fa15c43ce8ca5194e208c39987e4876f22041c2832703b6164496e888d1a420edc63b488d85c222041c2832703b616444e28c769103063c040945f102916460c780810c7e0e3440a818517de1644612487b875231da43bc0572591210e017804b03b201ba418c38725ba4b7c27d4815910221dc66682371856063c040818519360574068887a8c9f03443274185845a0834440818f010206146158bef28be1fb20c2c843045e063c040838d02ba22046668d3f041a4b7c40a81171056305c0c2818f01020e343108d59111a48f44188cee911b12f40c78081106233bc1a7830f1a3a2234684483187523fd490c872710622f7a421c2f7031e02041c6820d108522361af90068f0711bc2398783119622165298a5e90f7062c0be887a90ef062c0be8877023d22060c780811102221431f8233044e2fbc61284c526092216119823518a5220643b822704ca063c040818b02fa08d465980d102ba21ee077803f024521de0c7838d010121be89681d2907711cc23a882c90631d5c832482d89be0c32352c3d50fca1a9460c466185020aaa0c2c661030a0b1c9cb482b97d208bc5e048279a860d32411cc35045a3282410cbd5177a2f443f2c3d50f5519ae66d8c6528fa2f5227dc47108e61fb496c87f518791196239847119624b64695440f83fa082a0c7c18f0fca10a41ad418f831605f4335811d09f60c54193838503b6103c0c7846f08e21192404c6f7169d1e0e237847311962922335c4fb0992063c3f284290cb2199c2388475008619ac18a81170bee03bc2d0801f094e0d341ab46f193a6273c1fa89d68cd713ec335847508e2063c021818b02fa048c077801f09921bc42d084a7069a1f9421483568de3103c27d818f08de17ac19383850de226242178a448de306e463f466b831e010c27d818b02fa048c0778019003e1324207846f08e22df433585eb25fe2082335c47108ea2d342398b7308de2df42d08b810942129c1fa909b069a33e41af8d0e88cb2624522842f1485103e27d818f08ca103c1d983a70cd61bc41878315031605f42388475188233e43c1801f024617ac8da835f094e0d3468746f1881e0e9c1d982f718091ad6651835f194119ae20783af074e336a207c4fb25ba103c66b83bb1a41103e27d92dd081e1bc432c8c3d1a4219ac237866708ea202418a8077022e0c9c11885f70d6a32f2404c4fb25ba063c23286f1187a010c0778d2108f2006400f8d2b031611bc239817d08e211d45e88123101233d46498bf9105a0c3c193855903ba2972404d2dd08e211d417a835f063e342c2f5834d094e46d2378c4fb25ba32e227dc6590cc210a4320840f831e13ec2078cc489f711bc238889309f610ac21889ec89f711c4237889313ce10dc4f0446588ca10cc237847108ea271c21c8b6088cb11bc2388475139210ac4e3440f831e11bc238840f25a6274a207c46f08e21bc21b1c37915c1063e0c7842902fa06140af418f85524b7c0708363031e10c4207882b054a300417b8465197a3484239846f173a0fcc1de8bad0bd634ba232c46f161a09cc530418f881e0d8c214846f02fa0614238829f054a0aa40af8b01031e09cc52b418f88e211bc5d1859325be0384232818f074e32f46008d2f0bd60bda0c7c18f031605f40c28cbf08e211bc566827f23da2aac1078ca688cb11bc23984711fd6167c69f440f85520d8c21588270412208a1b1c4290cb211bc239817d030a199c238836316fa2dcc14f82a50552057c5608aef1706067c9118aa107b22e0413f9125262617ca1ecc19f07ea16b44374363885211bc0be818506c60f64154829f054a057c5638af7081e09cc525440f95ee11cc5bd86850c16067c40f8aa70316199c89f87190e164184106825f04c6449440483db87ea2e3a1ecc2a917110d8e214846f08e605f40c2846508ea18842168601169e2dd414f82a502be2b0c57880e125be0abc098867910622e6c55184fb037244ac1ed8809049a21941b18bfd05ee08bc41d8bde86c70f541af83d906c64d9c20743db855e062c2328667197a097c62d820d06c60f6c905906090cb32941ea8ca089f7062c237866704c60834830870f0dfe13ec5b28b86901303840dc824d10120e1417b8843982e08bc5fa4809901220ee2f5859e906311bc1398a44905b1f94214866b0cb215841878350905711bc2398471173a2e8c1c48b88904f11d4413842b085a2d541bc8968904f11c423a882506f23122412c961086e25da411c47108ea208421b8ba506ee2d9a410c47108ea4bdc5a6480b86f62d3a3f2c7e50552202a40fc5b104ce083c9df82c2902f2c6c1bd8b3e902b34bc1178ca49013202469f480b88de11c4403c801100e2cda404c22f194d201e5a18431164d2006400843708562cf2402c7f7138210b44dc4801965a10b459247f7885e10ec59e47f5846e34ba3f6c7e718a608bc61247e7846e32623f2c4710fca1f9c21c93da8fcf26e421589b48fcb11bc4dd846f255e2c9a3d8c3f722091c4e13f85b916ca17dc270917920e204847f6906a85b71f4c38b87d10ece0b6a388c237273d1bde1bc837b170919368c591ea8bf7)))) (q (q (ReplayFast.packedGroup 6 0x7743b34cf5892a44d2677c1e321b533a6044814106990e0e26181d9210d02461af83830122492a28eced11ece3dbc041c51d01060d7c92684f299c318ac01380cd023d336e15c84ad180a15d40834cd789ba17120b3c42d02cd3346602825e999b30148c14cc5830e05e408f4cbf8a5a0472549ca9715260de448f4bd98a4612b25d4d28117b22ea230bc61b0c2e22fa65eca110c06298265dc67b0bb932e63f685a0989f0a5c30b8c4e9967301c7504cb18cca195c2f94c5f856e16443338c5e994f19a40c483ec994b148c1c04ca38c2e0a5a64dc65d1935328643185ee993f10ec9d84c9b8a46301264cc61d2629325e348887a992704ec0c880d5052d3236040830c99171fd486e4c87866a407a2e6ce270b9a38a263fc01f016113ee46584fa987b226c0e646378c6e30f263cd32f073931ce602859098db1974148825e98d7016c0e94bfb97f639ba632c6870a11318e36081d298c309542c845fba0a217ea62fc6170959317656585bf0959316e1bc8ad298af0674444864724611aae2188b0080df1aac0374c53885610dc5834825904a10ac216896889ff005427f421b84360a5c627c61b095931260d387e698870aec0b29082988325541bb8962983f481460f4c3d8c7a164261ace0f0b96384a618c46318a20d52615cc2b07920f2c7af4c2b9eb20f347c44c25878e39aa60dcb87171e10ec4eb4c1793de10dc4f54c15879a0f2c7cd4c0787860f141df8fa4980b17042de84ac980712cc600c14108492ff6290859097f708b47974bf998123e7a5fac5e30bd2164241dc1a110752fc643280de97df164414b85750b892fa61f2839c97cb13b43064bdf89d233825eacf811cde0efc7c3481d903a116a5e8c1d310d61dec0c84bc98cba194c2f84bc78d6600b25e0c1a10eb52ef606888e69763218c3374ba5896a464a5cac119022206423b3c04b09a249f21f1c86b03210f86068802682cf18041f1878b0f0e1d9c3ba83e102ce102a5b3c4c918d92cfe25b84bd1c592cf68679258955706040c380de954f1a1c550c60d0c81294e25988e2949b18ac8234a43811206424e3c1410845000e0a384bd000527169209340937312f42608ea692ef00d495648eb8112021c3ee48e9a4b2032435b48e78aea0882471c521069923862f58cd291bf502c16148dd8966109246cc51705aa12e42b2905d20a5140e15b85030b2123566358237045a3d22464c13f0276009a459d00f091122b6044834a9157420c8c54847908e02f2453c2b901fe0642345c27f0b721a1c63385f30a0e143400a866f0a921c4a223c68b088e1212450c43d097d227666a81fc9137017c02d8190911b03742bd92a088cf00c42334885a3860e82440c267227d21ee2db85f681030204464416581020592408c081102121c604088e090cb0204a38486181023052421c081188520ee0408c8c9063020464b482b81022e52065c081019505560408154904702049ea4821810251aa40ac0812115203604088608feb0204a3647ed81025182284c0810a111f9e040927e8fbb020481947db810249a23cbc081216115d604085748f0702049004055810201520fdc08103f5183e040860e8d83020487146b581021f72357c081213119be040880c8cd7020481646678102416a32cc081204d16560409024819b02040664591810219ba0c8c081032113ee4428a48897f19cc9ad448d832e301c88b4475832e516c60144738342493c08f4099810251b404c447184f20fdc1c5446f90c617ca232c559209d0ede58f895106f22d021c6c38b14310e163d39228864f135c36442f789e60d7c360873685cb0c6426f8510831f1264288418b8aca2d6a0c2d1730406440a0bec4a10b4102060c78081031605f4172811d02ba03841c68831070a2054237847108ba18841db8465030a0344077800d08e60bdc1e0832685ef342417b8c16864f0c9c2b28bd12432324a239cbfb19a20bde41d82f6864f130494c872d0f2e16542e5832710764b245e4921918bd06161c682e510620e140c28cb3194a20ac64f8c5707564862232c18f010205740708185008603bc0688bf519420c3c17b43b7831e02040c5817d05ca04740ae838d10620e140c2847308ea0bd41db9309008603bc0688cb3194a219435a83ab16950ede17a831d076e0bd42378385030a11cc23a8cb3194a20ac64f88650756130402687db16960de45ba43b788e211bc0c78081031605f408e815d08ba188440a80d101de00349648385030a0edc2328be519d212fc63943b7a43e0edc24644bf83b221ea246cc79177a318c62e804d097e0f548058727091a4baa1dbc3b7178e335c4218c4f0fc90ede94c93d10e4e07643998820871b0b9440a8185031e020465383b71882057406880ef180a003402182f7259219aa172c815071a0b9408b8c4085cb16441c68385102a19643f684fb18a62fbc1d5831310ee30d460d805109ae199c618803d25da0b92333c31517dd196608b88148b23205408b838d18820e1427d8bef07aa0c4c61a438d90620e143fa83b7071a0c4c2c883d5046e34222c8c38510621fd41d6846f08e611d45a58b7506f201dc4af438d876e0e1432c86670bde0e343c143b7870a08dc69f438d8cb20e1433385ef0fce20541c68d0517e10e360ed8326870b0e140c78081071a321a1c2c881070a0c9c0ed92dd076e) (ReplayFast.packedGroup 6 0x3d5a374d07b0dd241b269ccd891a6a34e42454d119d5607646c64bc397863442888cf6d0b963dc2831d0630cd5354e3608d528723040462e8d0f0cca0e44a0a510d80861f9a885ca0504ce286a42cc04310b143b6264922aa1c704048f5947303a505ee0bd81890245436e0bc90ec97af2f5c48950cda19a357a869d1410241433e0eb8d80a19b078c70950c1a7de0eac0ec8ec8988744ac62188e4a133426473083c51ebd42de6c48d3d1a6934ce69993e2a163131c88150ad8a9e02bc0fe425d980a097284ec10721a9426e25a84bb1f1542661e083c31ce1422e8c5831ea11313142884885910a469a112ce1b0449421e8c583189d9b11e4766507d877a50ca61acc351c2d41ee7c78237045e39bc2d28f2ea0db36cc11782371b2a2ef46b65067913645ca82dc5e70bc2416a831c56d0c66233a82fd02f15220f9c1f484e926353b366d681d91d99416e33787ed119d042629d81cd2316073c0849472a0b336b43138db0a08f386c1114fe9909e0db25b5ca5f06fa244a4f3c893086e279a00ec01d045a08dc78444a39fd2128c1df8b6a8c3f17a43f6861ea0130aac64c845c9967485c80448e39966301a20bc35b06aa105c4714fcf969e0d9453e4abf91462afa748c1db1c8a08b475f4e3d9c7a3f3c1d68ea49c7b0eac1e28e9096db0eac1e28e3c94df24cc1bd8ad292ff29bc48b4363926e0d8c578495d92fe25744bd837b16d925761bb837d12b92f966808be49c3f37ec1178e1ea08b3eac1178f349c07380c71845ef8bde1fd445f5043893e439c4724bd397a6158230fc61f17e940fe0c381fca077093c1478190a06b153c9d350339a560d52816c12d081140a618183330959056e0ad81570321326e0eb93d084370504213413b8276086a623c4b308452eae623918a96e3199464d497f92fe2eac1bc8b709c37035470d44ed8a8213b2813cf8d045e3cb23bbc68f0eed4096736822d1e59405631a85a296d34a8c2538b689a0b4e942b880d981b20354682821ea013494415550058a3e148435786449ffb005422e4ffba6ee1fb25fec51f17f92c764ea88f506fa274a40bcb1d102d0e5e1cb8bc49ff32914523837d12153e569ca8f948c27184c2d14ff791c649242844fd7869e400a59ec51916792c7683e894f06f22c727d1ca2914620dec48348c7918e3e7e25b91969f3b18d47944f9b8a12318a687d14f1a1d3cf601e8f3c98e70ae46394f95804216422e0c5c122f13dce2e085c3180a0ccc1864f559f3a3a5c1e68fd89e7b00d401c8ddc902f205c4a64f298cba194c2f74c458cca197c2be884e957f30c41ad483d907a0d6a0c7c4a1031d0ebe1d78fca93972c9c4a3837d1651202e1be880a92130df41bd8abe90ff272c47d837913d10a264848c45121221fc1444f05909e0dca77aca31120e0df45174b63806e2d8a779c9bd09ea26fa775d02f275e193276acf07045a393a75dcf3d045a3a2a75cc785201248da345c2b90d15119625884649d5310f49aa42df87e60b7a16dc43105b518b633b862c8fff05e43ff4469832e11a2406c1a110191ad632a86b4982b0f1460a48ab89d622aa6acc4bd251d338e01b8ce28af315e46ac4ea1833242223d8c67d0f61337e30a8cde950f08240b7434b88220d3c24b834b003e12641d146c183721b02235c46b23b521e60ca8a86893710d443c448f8062123a234c4690935340e28c8d028c6319cc3184e938b864c6273bc1a1287939d64998c5b15b139ce95a8a2e9cd73ae41178ef89cb32b7456f858915a932ce1dd8cb298172c9c58a8379128d301e72c8c071815399e72683cd1e3539667cd8fa1079639d2724ce491cc20eb47aa483d907a0d5272ad11d1db92f66104816f17b132ce1e08cb29c930ea41e18e669afb15c46be4e4184be4db43bd4cd199a206bc12d4e359c6a09d41398a329c6b285c13b8adc9c5b0d141a3849f1c4f005c8384e258cfa2c4a3b7c6730edd388e86f84269c3703640c84e1987ea2c9a6ffd1fd058537e608091e90cd2343a6f8ca0914c2297c0798a109b8f19fc2464dc38ce6162c2eb4bd9901e2f626dac4b323092d7e2d68b5e938311dc20f8437087227026c8c73f02020c4c0914d838b6e319a62ecc5d0b2135f62b780de9abb15149fe46b5835e197460286b49ab30a4410f4d5781120d1a6a9c89b20e1354628584ac9a9b0a4440a4d4b8cfa163c9b587b09a931fb48da4d47a31634366e381e31a1935162d6867f05824a345af4d43a4ee413a6a0c67f0581329632e8ca49a7f076c7684bc39776075c5e14d3d897650442954d398f5a1cbc94c4bc3977607645e14d35a11a368a699c1df03ae360a698d21707423262697c1b9039e1b065dd86c08ccf4b0c2cc88d68b8b127c25385c50ccd34b630088b09a57158484b92488a071a342ae85e50a0519363268bb49a530c7c030811c9a4b06ec9a14ba59de63f4c5d28f9a9a4705042104d21a412262268fc17f01161dea456c3a10f991be60a088ac8d37027c37c41bd837a1a6a68ed16720f2423c6464d1b837633024cac439086e2652688c7ed0b35343e41094730959342e76181db1eb534260f081d71e01280e2a2940484df280c1378a18946b28d450b4d05856e064267cc65b0cda15824f3c42b13cd018603081010619077625b81dc99df19549604ba5807a13440ed8ba48ecf12dc0178cee83bb)) (q (ReplayFast.packedGroup 6 0x16f408351d1821a01cc406c80d0415473603a8073004d449e32a912686a700dc1a942e585ca0c82888c19d26b10ed66d98da3076a36a27b5d1111ed53e167c48f7d0b963e128e4ccd50415471e13c82711239386e70d821ca38b4dfc5a14307860e0f9a537ca6f15b5470e1bd8b1e8a970c0c2a5836ca36f02e4412408b826a022a8d8c3f707e62cba8d6d1ff102d356e6ad82371ac902b61b8918b015946a6427901ea34f06a408e4fc79c7e08dc77c49719d2a3f541dc8fc687d74b6c09c83ea904b20944b846698cd20a0a8d2c28f0555466e0ac815300a9465e12882910b21464e4458372a31b0adc10e5189828241ea643c0271116321a49ac935127d3e4615582b71f210b2616486989f23064414985909b2f36f41178d969d9b3e443d58edc87030e048f4449d893a087a49ac9351279017602e80b09b83372c1da8dc098373b340134995932a34824b8c97112c52e865d08bac92e325ec2188970982f306c60b8439087a2eb263fd06b0fce31fc077518782f2507a70ccb2b1c322c8a8c2c24d24bd45fe0f193d0980b1a0c2464669980a44d2056c36f06da02b49f543eba1be4b6c25088dc852b42fc33483ea8307093c1288295030606428b4cdd303b23c028a7c1e303b6362a457d05f115d45366bb8d6783b6359a49ac37706fa24d2573c37b15cd3bf66e781d91df9222e054888aa28f214c08e48f386ee23ca89ad42305053f3603e846699bf337c10e4f939b2e076475a4d819b02076c6dc4bdd97ba3b6a14ac191052a411a3bdc77b04c532be3088cae91530dec576489f8fea437a1d7c8a9113e0ebc1e38f92875f227c1d78fa09a4334845224fa5979e40bc14143eb82020fac62ec65518b9333e548831c9153333c4548fa507523f325b0cb6106f62e7a4f6c13908411aae3558b0c93c327b421889e0a25b36f40ec8edc98bb19743328c5c8443169411080fb023944a61be89ba939321fc47c837b1391449e32e86650cd2317206cc0d9044144868ff8a912159447e2d091f90b7a098a7c9c3b11f250f6e5bd83db171144765518b7515862e6c5be50c1912a4e0a85bd10115220c5a692cd250a5541f624a849f0942345c666507b8966109a836c43d131d412e50b8a2f130e446c515426f84de28fa7f9c5cf0ba638ba654c9c119522d0a7b9c33d18093c8e67787df13fd3b3631580649d5730143ef4dffa5e2122a6fcd10913fd36d621c838a9ae7034440a4c2b893e4a7227fc20902de14fc2a084fe879b35cc1e68dca984b30ac7308c251ce134f601b92889a7314649444d25a0960b9a68fc1871a3d340e81b926297df1eec2ea4ba1886a2e824e6c8fd06f227325e1cf5b03c6368a565c2032315040e081832094a7021c0584979840641c2081d16f020525be468945692d736cc11b8d6c9043406c008882a8da31fd41ce445f9fe6117c4b583f312f1171611a82271b4114ee791822f1ebd145628a8dfe8207081c28781031c6a081c28781030da2048410185c5008614ea2e2c5c5040e143c08186d10242142c101820902de0c648c589ff01fe44241308f7301a24e42374c50108bd171628781030b8a081c71a45c5840e143c08185c50da33fb44ff45c586aa048410180430206143c103853b93fe03bc07f801901a245cc12d450186f22f0c1fb83f116b9117e1fb83f112dd040e090850f0a16081c277810308be45041048319145e28cc50b89070cfe44fc38e87bf06f228a41808a2d0b5a0fd42ee445f88be040c0bd81210a1e142c2ae855f041205bc2a98501061e447441084fa8a030d6c22f81030a1e0d3c75584fb0206142c0bd90db2166143c2ae855f040608240b78553178214ec2e28acb18ba46d428986e888bf040c86d855d203e117c1048e7288bf040c287850b0aba08240b7855306aa0c3c88e911f09f5040e090850f0a1615742af82030aa6117c08191410632462c69e41038a02117c0bd90db024242cc282850f0a1615742af8207040608240b7855306b60c3c852911d19722084681801f003203440698a5322e6040c5f786410da1340e090804302f603bc6458fed0552073c473829f0da120860808df9253e208419b90ea99af0e9c5ba4bc396de0de41fa8b4a8da33b3488486d116ea2bc45a78a7d17122b0c55186790a7a3492368d0c120fa36ca280c55304061574285850f0a0a117c859820902de23741ab90d321b6407c09080e10632462c03081230326068469c8d331d9a2d044dd86d1166d117e090850f0a1615742af82030aa6117c280923d063241ec8c58d351a723624688862102ba340c28c8bc317da3f2485b450188be080c2a9834f0632462c69a851b1b1200dc25d90a30e5641248278d1088bf436c09090b30a0a142c2ae8203203e140491e831900c2462c09181a1247a08240b785531a7218846da845e8a031574282850b0abe080c104816f0aa60d5488e850119b63fb429185c58a0a142c104816f10b612cc22e45018242010c187817b21b642cc282850f0a1615742af8203041205bc0e7911f1972146c28084ad0fea41b486080b91fe514062af8207041205bc25385c519ae140430780eb0555140604588530a01447e65291e8a23b36ac7c08e0f1e1e12f4401c5191005445625e904e9a7b36246998d111a6a34e428c8d3d0c420eec1e08bc31f1141ee7ab8dab1f02340c7874eaba7a2) (q (ReplayFast.packedGroup 6 0x3c22370c0131ea612f468e82c704163c242a986e1209d347603d8f089a2709ec1054c8183de40447844c6189763492602c3151e6d2fc628c85171e312f9632a869522692e4644d9464959b480c57d4ac980c20c7a560c013102d2a2e1b6901f062245f24f4c0eb21c9276e545910a933f0df4593499b8cfe175a4cac49f092e46ec550481b8da22fc20b4cc69233a4a3a0a6c169016a0532350c6a1103525b601f811e9107505c0e24865a81a078477d4859a1ba0eba0c1c18301b11da6828921723e5062e16b818a8c63162c31882750ab2175a16cc5d50f861da438b82d8908f1c8c67348379a260c8220bc41706aa41cc2c848339ffa17842f38bfc83db14640f648319962136a414cff11eb23dd41d48f7c904f265469046fd824206a442c46ad8f062e422b5c59104a2219206bd0dd21be035c08f4551805e1ab2029c0530161138e0c091c4891b09540e7447b96e2098a1c6c22f1d690dde83b91f6834b191c9b2411b89c64f7a05ecb1b233229ca051c64121fe2f9203bcf7316e1004e08d81a5041201dc84880bd002615ac0b6932706ed02860a985948027004c05080a3103245f208ec18f2369046e03b811b0026047407580ed264e0694847847b108d046e009838d023603b407581a5211e4f34423912f08f705b41bbc83710660ddc414411b871a06949e6811a871b004c08e810f01da03ac18f81a5211e02f442380a3035e06c41639201050504760d2917d0179004e03b90790402004a012d3d11b2d004e68e8013062a06949e681231a3a082400984c7062a08140d293cd023a010c3a2906b22e603bc01185510bda034c7d282651a3a141c9938013062a43640d284c7279a047402180ef004641ac8b9910d014a034c3a2914101c20824906820502760aac434944b04d610a4012838d0dfa11ec5788b8513a63014561447b88f6318489d871d0e421c14367848d12da265c1ba8998891b12344628ac08dfb1bf44f488270d060b0438e87051062267c4cd938d13b520c623a848d1599209e57d8a8d156a29b458083890376083c75b46fd87e211ec4b686fd08ea123456446fd95fa0ddc571438d9b36076473540259a4e00941c6898f23fa28821c6c3f111050096640838d004915463228668802701dc0d29221040a069468e83190aa24f3408e85ed0bca137c10488271f4a034c009835527be20c2009c2091a3a0c642a881a5017a423c99385e50142143426f85ed1f2a4f3408e88271f4a034c077802900264364828906f10b6459c092850d09be082462782ab0c4219bc996851327f61b4c8058d9f1c063f346df46d3a25a08bc7c94551834a347418c885b017a06949e6811d20d60a0c07082090c8a137c13284ef01420294416855124023e942e18e93041a4ebc82b86711c921b4c8b2883d08521bec11c86ff0dfa1c743e887bd05822b7456f90d10c8e175a724c20905421a62325ce490c95170612d85c12305347603b8d1ca45711848b244cb899632828adc4bd22b64d0268ec1a51a3a48869e681229a3b0c7c100918b279a069405e80a3211e0c8408e804301420f849009167040a03bc14180d309ce3e9468e93a7092a12849108bf51f3a168a910cf29242727749cb520d8246482e2f5817d20dd319e2fa8c670b4548260a881e321f148065da920f06190e361bb838ca3fb11d452b4db983c2077c6dc4a8b84e609a454547118e223d4c1168ea6824b130c0924c8194ba288c88d899098c32b841bb8af2804b293c4c78a0914ae2844219802482fb12540be4b1983ee31824f4c9e9161211d45cf4ad383ae3b6a3f9cb1915a61fcc590482789be347220eccb31901036e06d8089083a209a77dcefb28191fae90b87ea9e7f174c9c44d9f9b3e08bc6ea4dbf9f8a08bc79f4d999b3208bc6df4f479fb208bc7a351e59e8a08bc7ea4dd39ba608dc6bb51e39fb208dc74b4efb83ae3bea8efc0ff023947160c380df1115421e21a843b14ad317e62f8d7290b745ec84343a590b650aa04cc099267e0e928c6c55f17f9327e49d893d085a250a574cc9f27352b9e03a80268bf747ac2fd4acf87420eba49ac93515d20df457348e7a31a239a498cc4f055524265678909126145166e7822f1b39366e6e5822f1b3537f6714822f1bf941b68bc907d244d26564ca906d14c1234e03988d29c7725341fa89488197005443180ca9c47037c0ba811e9ae3180c9c348058b7e20144dd4d4d8336451405d4d4b8342234a689c82d063133ce71d81d91ae10d4e1a99262962f0de41fa8b16994b41ec22e4aab83fa2aac44e4c4986063c125d0c3f707e6276a3fbcb5312ce0dec5c541d5a0d6460c0ea45bf8fee47121cbc653174104ee011813a860f16fc1834105820a0e5a1f0c1b107c122ee0b78209117520de0b78209106d2f460d78bd0988312cc7114ba989322ea260fc665194911ae158846a8937065c24d4ba18cbe35324f7c3f71a95279e9fb93f493cb0ad462449e384ca307a4f0cd1313ce2782404ccf3101231024e4c8f3190d0fae1f5849921bd23de5d089eb13de10b44f248f3860a464a43fc87f13920df443f88f3139110ae4f18439085623da862c07b18d243140f5480986fa20225d3cd8705112e865d0843b085e2e9a646ca3b1919347e68f825ea3b74eb44994c8da1720c7490e8c8ca3af4ebc1ce83a3176a07d43c141078942) (ReplayFast.packedGroup 6 0xade15b8c928037006c4794e05a522381239ec6650e792a1602d8a848cc70b8479e413f827e0a5a1cbc663072d067e0cf801322212afe41e8abe9b83131482d4d1f8572475a687d36d1a3d22be27488ae8a0302cc2804cb9899232e2653cca71a1d2ea62558ba891e700344794c539f923702355cc530d55391e252907c9c0b418c8574a558f82474c19991270a1633ba507c4ad066e2f62503cdf107ea281c52a80f3141d1e463c885d69bdb010c7ff48b7834222da6bdc5f70d22082a654c68d17a5107e654841e96c32d843418679168d2d8656d867515bd26e64028864904b081c50046c7846e3ea2218c80912ba10dc2188b61104903a66088970801300cc17387310d8e0d4c00480e892ef38146bd89b91cfa37b44bb8ea49c0b3a9c4dc8e7d09763814752803d1cd625ca4bbd3d103be25dc7384ded937245fc73e49b99bda1cd47028d7b061e3a1c02689b90aa137b639a8e051af6391c4bb87358e6a37b2749c55906be41541bf87a88e6b3a947498d7b1d4e156425b83111d0e1cd474d4e939d4e3a946f68e5f83c6160c36cc6d9201e397a728c0670241391e0ef8e708e6b3a4c1bf873492ef3b047538e051af637b472884bd1c8e02e48508c5512ee1ada760ce511d4e07bc7028d7b27f237b2723ce05218e35ea4bbd019050a38146bd802b0a32076472384e1230a000c8c5897704223a1c16980c89d6f46348024e9385a6133c2ac8c5d0e6a403c27b85d10b9239ac91487a720321b24728901118b2181c34d4e6b8a32394239ac7a9209e39421bfc4cf0e6a403c3a682f909ee0fd41bf4e5f896e1564810844e9c0b0c5473e83131d0e130c01e82e70e4e1cc439587330d7a41247538e051c8e0bf47538e7d098637b47288e49a09e0dec6404e05862a39f401e84c305ce1c9c80c917b03de39448088dec9b7f12dc6424da1844e000a66fc46308ba0d3c828849d0e9e337a6b8c0b92289019603288c89a3b06040bc815e8a3b147478942bb85760ad4646c013041522e645c84ac95cf100c9d74ab98bf60e8251dce3d23c5206e5928ab9152a2e6c591461f80260e5202ac2a903120684655889500aa439c977832880ab0624140801304164a1402a82a90ed6225414f81a1195631d4856861f103634a44f4c1a1002605bc03a80730222056c45b481b802605bc0c3917d0156029c4f48ae68c3f0a7c0d0801302de2d9c646807500e6044445b815b03f22fd4209861e831b004c140818c8d5b35c4458452d84e6099c50441898342047c09080550bea30b4655801302de01d40c382a51a7e214c85b8d1d20050156009816f034214b42f5811f024201d461d83150a0e32ac98d818900aa493c152820b215a214c3568289126a2024139864a8a5b206c19481210a5a0a04009820b215a068402a8cab053e28ec70d85e50bf214340b7924f207e197c409857d1876208c2268816903701540d08cab2202206c65882a51a7f004c207481b802605bc03a807310d606840889285032101560098cc5050201540c6c0af041501560d08181031a45f402a801302de01d414f8cab198a0a0469f8027030e0c4ca2185ed0a0e143405881f90d5e12cc40d4d3f814e082a68ec34f249d31be829807d18dd32b60f08d0a948736cc1178d9490ab060c1278a4310a9060e2ba8182828305041d14c81806a496262ec1db2561301628c905d209d231e01a81db118d2f1e2ac8d3e844b074c250822492ef001c02281eb03de41c2246c65d0caa1b04246473d8caa094447346e18cfe09e4985469f802623c2294c01306fa23c21f3d0c3185a3e6a1dfcc5d07cd0e0e1db8e7504f239ca192c01f001e2272036c4bd1909000e00180351c09000e0018f51064a3b040ed84d1096e14a40018f510ab23d4a016c0b90705000e1928ec10006368402581d9005e00b4036869f0db23d4c9a08e04805b000c6d080b91c09000e6028003064a3b049e881d7022e3cc2001ce5f005a000c6d083151e6e0f0c7a44003864a3b040ec804b12ee0efc1928ec10096076472f80031e821b847024003864a3b040ec8002877f00b472f873d1e822f1c79b84c72036003c0088f49077e0eb47a68b691e852f1e192947d1d811cf61928ec10096076439e89779e6e130c935473d864a3b0402581d91cbe0c3c79d84f3178e1cf2370c0b90dc1000e1a78e051ea63d3405c8002805b00b44bb8da119020c3c79b4c81864a48647604977862600b2370c039195a25da016c3251d823cec0288e5f0dc236840ec802c8dc3397c3708f53097a154c01c83151e6e0ba43959049209e3c22370c6e11e6e320479d83151b420c9476080511cbe00b6016869f0db2347425e8f529a3b4c7c72f4c81864a3b040ec83151b411b860098f531cbe00e426182e90e4e40641928ec118ee075c79882c71c0a320410543258dc236841928e048dc31b8468e8f511ea60c5479b92990e4e40646408e049a07340c80843259a3a0c947a84d1d9ea61b840f78d1c9a4f40dc8084d1d9e12381480890190f4e1192370c6e11ea212dc0d7801323163cec6928da122f250149138495093e13a46668d1d04f6397c7a9820b0072154c7848e0500f6413c3d387ad20321aec11881ed012e0a149174d25896e34860f192529a3b045c8c146e19c0a45ec6d083259ea612f468e91730dc2011479881df064934767a981ef27f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6a4aac02d172908960168224926700b44f448eb805a3ada42ac02d10a9238601688ea91b300b48cd4833805a20ca20bc02d082d0efe01683be87cf00b41f348c3805a2e42410c02d104115ae016856a830700b40c148bd805a40ea050c02d0141227e016910c913700b458c4893805a386a43cc02d232d21c60168c5e813300b404c4849805a227a422c02d18fd210e0168d728da300b4368483b805a32e2415c02d1aa50e460168390904700b46e04815805a322a408c02d208d056e016815a8ff300b47ca47f7805a2ff23fac02d1ff51fb60168f9a8bdf00b42f747e7805a338231bc02d0c6d1f760168c628f6f00b45fa479b805a30f23cbc02d17811e160168bb08f0700b444d4777805a2f42040c02d0101059601681648eb700b44084743805a21c238fc02d10851b16016883a8d5f00b44154155805a0552353c02d104519be01688148cdb00b43fa466b805a1fb2331c02d0fcd196e016875a8cb300b43ee4649805a1e5a2bac02d0ae918c601687828c1f00b4307462f805a1aba305c02d0cdd1826016866a8c0b00b432c4595805a1652066c02d019916460168590832300b40c845ab83ee50122adc20322f51366a10845c8793278490388930d4e2e0a07ac3c901e911b611382331cb5103611a897687c7003c80b43c7807e1d121b0d12504fe16e434792150be61ddc10b88ce85cb35940ec8df685ab06540cb82bb802624ca15bc02d03420f8a159d029235107ce1e083c312ed00260a3800883e312ec933878482f712ec68140f9805a352207ac3c712ed0316263901a818307dc8b9409f898e0d6a027d16f013e07fc027409f813e013ca10915d22d603044eb89d5134a2764339837b0336270c8b294491a7610a44e789d10b5a03141618279131103164ec8601134a0ab402c87190daa155c8c840c1813e013c009816f284206a48ae80c115ee2e345c788c30d060dec5aa916521ae51248ff8d3b06e202bc2a78429069e194c5bd82f517060c8c2d6812d018a1c74390871f0e2e1e6c20691810c9218243028ac7056e42b44e481b9149601d427a82e50ab61364257903c818b452c57b40c1818203148b88af2818b030404f837b22e22b840609171018a508457a84350c02013c1b8832322c61dd407c40c58182027c062837b01ea34ec8b88aee8183027c02794210e3a1c6c3df87990182031433a837b01ea34ec5778b8122ca5124214863081eb031c5a640c5818e2dfa060c71b0f321c8438b86cf0e3250840098059025a180421a916127920c8c1b887f70ce603045798b51055a332c1b0862f0daa16ac46c40c1870e10d40ca837b15c2435c462865512b2463c0a68033018a42fc234817b01ea2d2a04fd42122ba45ac00988f512ce25a406389612126027c0098969018223d2063c44522c9030600982ba813f10d4300846c809f45748b58013018e23d44b489650ff2246416a8539013e424c8b28937085211148b889610e421c6423489590d9e1bcc46281f103e600cc060804f11d1031ea10915d22d60164849916521ae10a422286710566031c4eb89d5134a265c4ec89d106f6066c29c8601138609144e785ad13121b5413c88bc818f0acc86b8671284201640638af7171a2a0c5c78b8306f6452c5aa824516f616b40968539013a065439087190e2e05cc37986d5214e182c3db902d14960f5c27a86e0818f435c3389421018e2dfc5778b8106f645c45a6871d0e3609143df87990c632dcc2d68630818f0acca108601018e2e2c579917108db1c6c3cc90d085670ab41598a6a818f0dec300819521ae19c4a108059018e2a0453b8a6b048a45c48c78a790e32155c42440c7813a04b40ca80c716a62bd4122914b12b2463c43c846916f21c8404780c101ea1c5c0bd9160818f18040968195018e03e63e590d0818f14e404e86010de61dd435486d5214e1ed48b0840b0b5a16bc925804f018e1d0c07c42d5a2ba004c4aa89691a76258430082d5048a257a16ac01312ca246429c82b322ba25a4a1089670ce645ac47a80590b5a1b5438c9093057745c449b42b9840e29aa15ac035097a05a20bdc2d500fa1b12016c02d0cda196c0bd830f062249d20bdc2bb05720ad418f92710a1e0a0c0bd42bb805a0c5467c82ba86970d3c1a5402d802600b4336865b0ac24a12016c2bb08da198c5dd8845181e00b45f093d103ae045c66348458cc64a1c2368bbb0572211428c8c7b27a2075c1178c7d11c23252422c46d0aa600f4630466388da0ae45f586631aaa238400992850aa630a44228c1d046631f2614cc4b0466331a422c4c317761464827844f25121eb40eb86bb185203944224d5580264a142a9846d0cc6355474d8ea58a32318274dcc1d046e32526aacd55046e312a4c6d24520cd262e270909c8fb71f6c2fb484b909638da4c1c68d22e91f864c1898d13161f844c74e9391160dba743c571172539f615885af25a930461fa9412879711741ab43b38eca1f32074c0e918220f2c1d98fca982b065c945476d980e305447183c91fa91d662588e928d6741941ea87590eda0fea298c1190a6101ae05c802b0d661af4953806a864f0b4c193425384a630f2738c53903e539ae15c85c30c1d224685a8ce311224962649d0ff13b92da603d84bb08cd0d2e1a5901b001e00445b44bbd88b646f42304ba9894e2ea2479d2871779) (ReplayFast.packedGroup 6 0x1fdc4eb45dd83e6399a294c40d12d5001e05c84bd25721e7c36e800724f50a1e34286771c49081631986390b2102ce1028529050e261c05989b70b5a08244788ad313421a7c4dd85dd06f226cc2a1838b033a1b84277823113811a7e8b78204850f081405989b70a520fd45404205816626dc29489b50a52171c4c38ef3137a177405989b70b5a32ec3e28723050e268454189bd0bba14a405989b70b5a171c4c38ef319761f143918287040a2682143c5dd050e1a7a4dac3f3136917762ee89bd137e2acc4d045dd8bba26fe54c85288bbb081c4d040b395a602ca294c5dd137e14a44de4aef84d2323a4dfcaef136620d44df4aef841223c41bc85dd937e50844dd40b39342004c47881010bba261c05989b3048a10544dd89bf08e226d2569c207137a2ace0098a8391e2424c8944959834e0a046c88c968bbb261c2ee826504f226fc67e8a828bbb004c478819b020202cc4d98245082a474c4ac89bb137e169c161871d0f7e0df423c89bd0bba13bc6774a9984f2261a541c9bd2842004c89488f092b31a0c3428a81137902ce1ae80b312b20de4540d16f137523360ba88cc94ff38648d88b3307e22d02171cd8700822acc80182e31107342454042e394fe361c0208ab3200617d442e83112036220c17181d703c2269454c834b16560eac77642e39b0e2acc020901b1106400c1718aee94ff21746c380411566400c188901b1106173c1718a7f240a2b4c7b28a8306964acc7bb4aef8afe17d45598b2a95a73b3c6c380412832400c53f82e30bea2caa559cd8706220d3c42e8ab307fe2a0c7678ec51d8e2b1e5dc905495670c444d28a99897a075c0f08edf1dca0d7c8038235044e18847808e871d792a0e0ed8f6505ee3db2171ca811b0e0f041de83ab13a221941ff831105c63b3c7bb8f6506963db417b885c85c7361c1e089d1077a219418883ff0756076c7648ec506963b1c1af82e310b92a06a078f8c94ff076c5ed4a779d66076c79644d7834e03fc82041c789ae071a17dc2fb0ade4cc22f8c5f1179216e46974a0d9496167a4fac12d02e52656104816f190d213e10780029097283422e440d84661032325cc4125c103564278052801329e42b882a10446035400c801f043e0a9c981863b0c6a06c4004866527d209843258321236a1d0c905464b802629dc4aa40098ae20a84111801f043e421431f8cb526260a9c31d86350362142452589f50ad6265412c91431f4e0d6471a864b1456219442e89d10012212a53cc63f0ae206c426482a10446087c65a8011003e16848018a7906ad29f619d835694f7256c13a89348d831b048384a798c7618d4284885f1fed29de2b581f90416150c058480f841205bc4074a71a006004493744e78102139a0a4c1ef0292204a0fdc1fb2269016602c8e7c8f2301643c8479380b21e4a535c05926d1293602c922482e701640b946a980b21aa2328c0590ca11e5602c87948dab016436a4a4b8c7618d42c84a3b8082400a4fac60901f127a61f08e40905703b415b41fb83f620aa4f0d101197d1e0e3c181d291c703fc15b476d9f1208bc79540f591c6301c3b680f51d29275e262866b095925d63cb80ed111525b61b0906a91a74c4c14f874485c712e4171481b8c062aca406c2a504151d2e03a807310322932242c91f152e0df454c4455991207dc3174449a7a2368a1d1c21d179a087a1ccd42b0d450d86224836102020e640ad916487330e8c1b0801302de12641cc84a705290e660d0818106c204042dd83ed01020a94009916f02de20341b08399054a45bc00985f900ea47221d1c36103420e8c0ae90eb05e212121d1c361048a0a940d080130bf21d2c0398fa50746007c05882a51876347c1414361854a004c8b781a106c250fc46980eb01da11548e480a088ab45ac8b78455054a0d84a1f8e3511a625b437d859f25b60a7c7f68f891f063dec1d3881a92db004c0b791d091a70a94009816f0da201cc03a88b68da344c419443b3801a005c469436188aa45bc0ae897508520a7c152801322d605bc4eb815b21ee469c1328361041607d485680a703f20d1c4b688ad0f9a0ecc1ce86d10a461264347866892db115418a831105d630ec24c86fb073a25dc51d896d1f823f1c78d80831f6925b61d68fbf1f661d647e8436192da0d8440d49d788aa45bc0ae8975053e0a940d0818701fe224ca10828313fe090a4e1cdcf1a4a3eda4b6c6fb12d925d602a859e92db2c945968d2d15a9246608081a1056e25b483a42b98572508453e897514fe004c1be891892eb45bc53e82b90026246441a837914ed199e2878cd90ccd0ae64e182b9138625d48b78a7c92eb29c44ba8013227e1c843c689f51232066c4e18a8102920de453b854314aa29e42d683f518221b8421484ef0ac208c48ec8a83085a29ea4bac9c312ea0ae24e1c9c3191925d64ba8a809387424c53f801312320df453e499791c221b24bac27913e90e3e1c78b8a91eb23d44e1837913a51d4e33f875318290ec65b78b8681d30ec40748e8f12ed23f62c7823511fa25d423a89408487090c4bb8971845a000a121c22f0485160e3d387af20321b7c8088f110b0636321d8c0e912e225dc1d88e8c90bb265c42e49d19a1632b456949a583ae078477f499783ae07846fa495991e226cc1bd89bc84a7375c0ed8de8805b00b412947db805a)) (q (ReplayFast.packedGroup 6 0xdcc274808713d2135a171c311008205bc02f82e3030e1ffc1f48a7f10810b8e8ff820b054e069c0b7836f0fce0cfc40682e313711e7689e812080bf017c45a913d09921e74090405f916a44f402f48b58cde010c06285f491230a0c0d491de8f5f38ec4a8479d86220baa39acc77078700ac1e180308d8318d431d87dd11361b0212ec495093e072c12e40cb8d0e18d42cc80ca89fb1974636884304bd13e69c98844888714146a84395a13200aa1b5cbf9181239ec1e28faa85ff15744eb40a5814a0dac0b7866b0c16168a17dc56507560f541c940e7807a00d470e40858666218c6bd40299116009c3d7901e8047125425085b518cd00060008028800b15bc63c4001804600e401880351e7a3f9400085c700260c4418a816f1bbe17d46f484cf0992078425b84fd0f3a1ccc17f800507a60f541ae835f1bc637842b787030696021446b828880473cf47f280010b8e0c540118311005200e401a8de31bd2377c6f58b3f07aa1564267844305fd00a601c93aa80473f9479e83110e7e3cf47f2831511220bec79480230b221a3c45a8fe51e7a224417d84f9062a004c01491ff072900a6404895d01ce1cd2011c0131fca3cf444888b50caa205401185b3073a09fc17d905109f20c542e388bd1e7a00a480d84af1cae43e438884cf0ab213dc3ce8733000a0d7486b8816917b3ca41768ca1066e19cc54d932f088a202443f895d01ca1cd62c98734916b3f9479e831511220bec4ee85b719b213e41ce83ef0622004c343839523fe09ac40b42fb8f6e178c5b383110c220bec657489189f23cf47f28315267213242b7884d802605241ca44f99e7a3f9418a820902de2134448853f09f24ce400a8b66916713242b8880e89f33f9479e831104fe21348738553062a171c01c80351bae094c6f18de91bbe134425b84f90f3a1ccc3f293aa91233f9479e868d062a1582426c20902de125425088d6909715142a085431c4e4e52409c5a719de13bc3a9476d83ba1db23fcd17327d615823e2d21b0f5f02240c8479f86c248aa3cac5450a864cfa162c679058a22d2145c603041e0a2a3b3d18b27fa0dca112c24d04491c361b68e9301a23112384c8b30f511a961d386a48db32dc468746c99fd20dbc2b7857109c51a761bd8b98844b01cc08c81cd03ea25542c282248d37081c141467386663fa2337c05f0be918962b880090b45181e83290fb182517f607f92ce8b53069c26b8cc51a0916160398075119107160cf887d135503562cf859312ed01ae0b7881301a901365db912e805701347bf84b71e1e383c01a802b1b5607147c085590a321194227897300d21e9c3d4816d28323d5c0a29019201e0c4486490111ec60a140f782d3099e45e49138c0509ee127c666906d0b0a135c7c18a79055501360158dab009a0c547ab404d809a154c7c08e0f006e3a94787404d805636ac1898f631f0212ec94c87270e621cac39986bd209201340ff917b1d960bf47078e491e1d0136009820b03de3e04707817b1e1d00ae2d48f7f00ce01347c08e0f00563d5c851806b0e6116a67c08e5f1c1d16062d485fd0b0219cc36a92be809b36ac303830f1ec601341698e0f0c4a3e046d5802f038a001c69991030bc23c3c05c93f9218e23a40f78285017e4c444c546259b56383c0098607038a20c47c18f811a3208dc0188f0f01a24fe486381ef050a082c166866e8c0f383c7c08dab017200ac2a984bd1a863c3a2e8c4bd1eb905660a98159032117260108d57068e502461781908b0f493c8704535917a2042148c591052219ba247ce73196e3bd2123d18b1b0907c636c934083bb08d46d0412f97ae471c097400d8d1a15842a08cef2856425c9618321063e400c264913d16ce003400788d70ff232a42b88bcb178a4aac0bf817702be4e5a097c913128209b4493409386aa02ca034c247209d017e18a81208063376c02f8e6d006201a4730405f80be35b401883151cc1017e73784bd025e39b405c802b00ce00c47308e4b167a42849fc8c55050a1af40f781d90f5e38dc827917321aa154c00c805f216212049888092825f04bc05c802b03c61d9c0ee8e631c6e462c5658201122104be2ac8e6e806339bc170812f006235b2097c48f0ab239b42a981f11c6e392c94c872b20921c9c399848f0ab239b4009816f0976154c1708519025e35643108313226e398c2f085e709e60c9c73285630fee22fa0f8c03d002605bc17085ab09c245ec0f78e4b03e204bc732908909a7179c319448f9c9600f47528e6e80d339bc0348d6d1cbe376a034c4ef00d10dfe31d866a84234d846684069862239bc7318e691bb639b426782d30ab212c47258465180a31743d387a92032403c1bf901118b213dc30385c90ba21a6a018c0311c9604bc73740319cc2130c01882d11bb6392c737807b27a2428c247872700d240640648c59017e0a1410893111ca504be4bb84c10486134c3848c25025e2ecc73244d392ee398401e8243041a304c398872b0d7a41246ac86271122376a097c5930e122b9c611409392ee13041068d6d012601ec4bb84c11ada119c73080b9006a309c0f18e6d061e398c169804d1cde146434e90c7233e23a435b86bd0b0e188c312812f0f5e1b24145904f0a6a134c38687948e6f213439b46e1949633d234fc84b08c518e62f18a4b0b2e166440946338bc2) (ReplayFast.packedGroup 6 0x2ad43dc838715f62f3c585859f04ee3e22076c36115e200340d082a9161a164c0a9815f07f204cc09b8b010d56206c55a80ed12ee048c13f8b0b097e1f2c385822d20c103b6132859f04fe03b4546415386c20aa4132800d02a6167c14f827f156a2a340ab832901f603b42268ad882af0d8415481530b3e09fc546829f156a055c132800d022207ec51d8b93089a35f407641fb82ae25540a9945f0552167c14f827f18ea0d845108a8d156a083c0d088950f060b947d381fa85cb37bc0ed8e0081db2c0461980ec83f70d84510827f151a00340a2801300aa080c41a8a6d00a606ec03c83531d69054e1b08af105522c342c9800d12ee054c4b841b18c0606c20a9c29f02a611340fd82a906c209fc58593a908522bc4586859304ca2ad48428603097e1f443df8fa5221e2b320fdc36115e20aa45868593001a2a3414f8ab5041e000c82883a30f99054e1b08af105522c342c982651602054c5468283053e2ad41078b9b00062bec9d78bce83630a7c55a415386c20aa45868af116021804214827f161612fc3e98717053e2ad43dc935f15f60e1c7d24123951a4e3c42740ed979e2e6c57d40eb88ae2b62073d06116f90296068873d03610286052830c81172dc43bd408187ea480c8838c1080db004c0b783b280c3004c77a400d854a068407680eb053e0034030806d02b205fc08680ff1522230c18f406d830233543eb8e470f35018608b800d01d603b40d080a1030233544c6908a801b01840ae82a9001a01b42878081179e110467e8b6722650206287868d01d6020492891a326722052040c65f105d01b60a9829f02ba03ac006903100c2004c1b0816f00da020427d808b01ce048c928865d0a42185489a84431b0d048e86e8577094e12642b986690c92361a073c3eb13d9022e076801302de236407383eb1a4502060a9829f02ba03ac006903100c2004c07681a102de2ed432d91190506436c43a80e71806509c8b6406d82a60a7c0ae80eb001a40c40768061130e0684045806d176a0a0c83a406d81da03ac030898702a60a7c0ae800d2062022c04082a9002605bc1f590dd083615cc324806c8117045c2e089a48103054c0ae800d00c2004c0b7842124a2148430a84432855003607580610552004c0ae829f06c20034045882f06b60d5c2cf80e70102157c18788430d5e4a7c0918dfd1b3646dc8f241238b3e13ec22f81fb05ca048c6b88cdc85cb367c05c8e0283f7000c1728d71017236646e286a51b15048e1de862707b502060ae808b00c20d5c07382a9001a20bc04040e782a603ac0d0801302de23843ad408182a6004c1b081a102de0c7c03680811032021c05087971b0e13ea045c0ed01d601841548153002605741b0814502de039c045888b106a25d405086c51b0e13ec03640e78aa6143c062859f0df604944038f1d1c563f7c07380688117022c1a28347092e23848a08320811703b4009816f10a6003407580610552057414f836103421584292859f0116045c4d091ed03f5022e091832117ca4f1c80d400d81da03ac03089870552004c0ae829f06c205bc2ae85410a7e150c045885306ae10c4030855d0cbe195c33280ed01d60aa40a9829f03420032218c3570cca045c361944f23da167c0fdc8070ed90036009816f0642048c006901b278e07ea045c01302de0d3400b88e1010e2b2441540618026082c009829f01d603b41b0816f19aa07f485681590a9a043407e810f020218ac030831f106e022c15484c7018a0ce4418857f0512202449a895d086209cc3568c3712ae0de49728b56936713ec01549a593fe00aa036c59f1a1a4d4c6e58fdb00da3be24d0d1f10fbd26564e18fdc9327259c13a8936931748144f1802a930f151444e461b83ba3462291c61b0a45181e1d4860692e7150c4ca402d82fe00b23edc5b50fb523c624a88f0894b16ec5d4425d894a09722efc4c90bbd006e00c801a8f2b08243ca496b802605ba438ca87141d06c60d88870813319b404c41d58cca0752493c11720d912d625a89729227077429d43ff934a0ffa0a6c1950299170607f85c091e3128462440a1822a0282473c8e704b20a42474c331015908a64bb80030452090a45ec1af0942074c2538571199920460bb8187102122d60d38061024520e6163824983ba09220d6c1ad14ce20e452f88b500260d8410389131326298c0ca8675149233b414c8a14835b22d441c8a5f035a28ca45ac83914be0d8445a883914be46f445e48b5907245bc52f4839907222d453148399072264c5248439040e289423b88e9146520e61548a6708ee004c5b58a631466081c512916f1492297c21b883891d3297c41cd0f30412244c52f8379147e20e452a84fa917b22f45318a67144a264c009891322e21c8438d8a330d9e1c5c3cc916511d210a45248a5b279223141dc8cca91d334ec1bd8a3e917b298c52f88b586fa004c489405fa2de017c1038e350056017c45a830f06222b2c1048a7f1b0e0c0473948b584120b8c263831521a5203686d90a485c70c7c188816f00be0b8c5198ef5145e39cc3fd90a5212e3f8c5168179030e02a434a83f5023e206482542e38622017c1718cef23d229fc40648259eca172c7b4480d80be33bc015880d0b56158434a8e34901b00ac02f87df10490b8e40b831123fe082c020807305c616ac8bc80ad039a))) (q (q (ReplayFast.packedGroup 6 0xd84059429d8626092c8498013041647fc46d834903fa461c32240e38496038c0a29093237a0aaa071c0930496424c009820b0542508489b829d0df6038a14ec24b21260a8414283151c6a44dc0188395046e385c78a8f5f11323dc2049c3130496424c009820b23fe05bc18a806709de0994298942106c201d403991bd22ca19c432280270692024c16a8fa314de237c0dc824b212614c432986552842004c0b7913501ba086c230424b8026205c18991ff22f601d477a829d00263bd41d98485102e0c4c8ff83ef037605bc03384ef03ca1b94380824b086e110494f81010ffe4542220cb3112920df459744378026205c18991ff0c3e0ecc66943ef94e629d41be89168767004c40b831323fe0ecc68991ff22f62d948f58a7f00550ece00983b31de90f3e006877e8767004c18a8817062647fc42d8075053b205c8ff826502de082c134848501fe442426b86c301a2464a0b0c16113220a741548a64853b0a7452c816113220d8452e8a470026244430083b31112288c0d6818904ca164c972429d82c226441548a6507660a7451143b3948e05844c8836114ba004c488829b1426180c44481ad0502062214eca4702c226441b08a5d00260aa4532843721e60fc451882890e7229420b0ca47002624440ca83b3035a0a74509816114ba10e43e387890d9a12a20b0c29d1426058452883b3035a16b452383f321260f3c1328a0b01fe0fbc52c904d01c243da1f7c3b3212606b4511829d1426004c4888a4707de299421e8c4d108e1f521e7c3b3035a424c511867f053a284c0b08a510b5a291c1f980131222065416193790e42299438b83ef107e296214ec16114a20ecc0d685ad148e0fcc0098911032a163c14e9093144609d45f9429d876606b4523858f01ca058452883f3002624440ca814514ba10e43e3937b0f16288c3af83cf053a0e1c1c4849314b10ece1d98a4702c22944a108a5d07e20514009891108e62994675844114b20e1c249c1430c3a108c3a7846306620de451e44738766291c0b08a51284229741f88439053a124a1d9ca4702c22944a108a5d07e210e40098911032a284c072936f07661b3451187891d420a9c532416182c250840d68013122206540b09093144611cc5328a47087a16242528a59018e28c2252c6790c02330c3d1876e88e746f40b0c013122206545238a5d087205845328473094a06b43e3937b0f12288c366936f053a284a252ca5d08e625645238439092743cc511447394ba291c080801307ee11ca0b0ca5d0202004c0b08473835a105414444419d421d747544161948e164c0728439002624440ca87c721d20fdc3c485ff02c21b34227814e886300342394189801a062220dcb8704f22912205ca2b04f22caa1f5ca3704f22d4a1edc5b30af90ece88b907722450e1642b91e8865b004c22f85010d3a2d62194cba113d60fc44ef42fda2020f9a02ac00d00a9038e1948117021a0bf4071801f11c2029c64189a123d90bf6039803f05f90ca618a812500a207fc08b803f00e60ca419682fd87c20bf2196c519001a07bc03c88e1014e320c0f582ab2032188480642fd81c60c4c18a805103fe01cc08b811303de004c0b7803f10da1f9c0fa910906520bf480886ef0e761cbca0d8fa11f32308476643299e2a3c5c64d8eb085fb385c35089da81c701440ff800300e6045c08981ef002605bc01f85f505fa12c4071886d0fce07d488489ff1da63c547bd84d10a320b5c2b48b5b09261b5c3769013110606da071c05103de01e44708bf100a2045c2fa83291e2a3c6c2e980e2865307ac80c838485fb01440ff8073022e044c0f7801302de00fc17e81f51e3e1f9c28c807911c238bc0f58fc30dde1cbc375941b065a3ea4188835f1f750bf608b8f8d0bea37e2112c5c1244d050609586030f25036e50381ac81930644318814080a3036c7c7805101923c0a06dc40d04ca036c7f0898b0bea038e0f081ac81b73f6c0398313062a3ef47d580db03ba2ae47cb40dba5321cb43b8803f19364f44781827703ba45ec86583e103ea1c7c7e840518222045c08c807312ee036c7d5836b01c601447f040e383b631da06dcfdb00260c4418a8fbd1fc209740ed80db0dae4c7a06dc73320020bf43d584f30fca4b2c1ae83d31f8a3f440f780db14a60642064c117002605bc112871080a30c541898fbd00a23c0c08b88770e2101467d592990e621af439382d11c6200d40288f21019231a4071811712ed0ace4c585f50359097625e93e684870bbc25293b883bf07840ef8d628453034400680ee83f7180c45841b185663c120abc24d0af211520a9c243046a08a209bc8630bed04d68b88d6b22c504ce29184ac824742fc94f830f19dd03b6009816f0c5601cc02982b681d700341b081230efa1c54075829f156a03b4580815707f103b683091ef041a449454640eb82461df438a836101da00340d080eb02be0fe40c08137026a43bc5808ab520c247bc1068a8d2212170412e81c900ea1dda075c3611616048c3ba87cb085203ac58681b121a103ae1b080ea82470d8409182a91619048e1b08af1024610a4099829f156a054c5808157889a0d8456c41538f724d7c57d8387179d04ce1b080ed001a0684585829f156a03cc8df8a8c82470d8457885930c4203b400681a102be0fe4093813716021aac40d8a210816) (ReplayFast.packedGroup 6 0x2e2467387190e1603c40d0800d026a2a8c14591ef024e2df40af844d012904d613f818881e3274c00280f301ee2b0c578914b0e3a1c14095896302de0dec5a781351546099c107938d03462dd40788414826b452c38c870b026a1a2c5c4413582564844145820d224a2a8a07bc96301e62bc40b78005053e274c15e87e3012a2dd407b82b923fe0dc42a7915706060c8c1998b7d026a2e24345878505da143443790ac81ef066c8a487190de61c7438287210d060ab429c809d0f6a06e45b28aa304ce03dc2d891e102e61b5410681708263185c86140f3800a03cc3488299054e07fc1528989133a0ae44ec86030a7219d44ac89cf0e26500c577899881e7001407982a712d2424c1be8b8881e7001414c942101e62b0c1be892e81e707fc15c8005284203cc04e81950c0604ac29c86750d220df44ac8b750e2611ac55140f38c060ae429c86750d22242c4ac895f0e26248413491e6800b001484980f3000a058409c801312ca04c44ea8195012a0a640ff8ac5057204ac04e88090ad223a45bb8b65154a083c134870681e72e2c1218b8d071e167c002816104ee04e4201801312ca03cc13d8f8f1e2a385c25e807b0a3214ac69e80950f4e3d7c80e832f1ee20cc41a78b510f661bda079c005154a03cc14c8ac4827304e4153800482732dfc098813908ba08ac002869102c20c2c1348aa503fe1c4a185c0050d2225645bb829903fe2b143898b9b154908ae09889d5171a10d4002816117160e3c2cf8277058e3e2209cd093000b004c4b2813113aa0654579816104e60afc39086cf0e320ab445d8139170a20241158b8d000a2dfc217812d0486053434587e30d5215345524005827208ac5c6801315e620245c28095055a1ce4474915f22ae2ddc093800507e908ae5c2801312ca04c44ea819515e6058413982bf0e4218841ba8b8b07b20c2c5bb822b16fd04e60098965026227540ca8af3035204e45c683d70841001621480050485108604a90d722ca1a3c222838f0a411026027809487af04c44ea8429087645945c24243848602521bac13106ea2752185cb850026259409889d5032a10bc0968409101108ae2b48094827346cc04a413186c22e1404a830b089a2dfc0098965012a11dc404819d0852115c5c68677054a0a7c5798ac5055a04c4115832306e20ae404e9431058a43cc390838f0e2e05cc9af80f107ae04e2185c30b054a2bca185c2a9171a0d845c28685002625940ce880907f20c2c5bf8421053e2b12210c42d1716004c4b2819d026210243908ce687eb1a140098965033a0ae404e943121e61c841fa8173171603dc24d4375971a10ec0a286770026259404a847710121f8c5bb842108ba455c15c94310e3a1c140b088e906ea126e5b28aa4884319dc0098965012a11dc4048421154a449410685310e421c6424d870b16fe48448aa8ac48a63004ca18896489371e343679123029a126a210c2ad0026259404a847710120674440922301ee1c8456286cf22aa05344fa8b7e86172e340d0800d053e06246558ac505022a943018af3103e493c09cc41516ed0016009809508ee202445d8005171a10b421d8b7f13aa04e454d90bb23b20cc402a84210cba197c2f740058026025423b880905521a1c4ea842f16fe18442b48331000a4aea121d15d170a0aa44ea8243085e0c2a121cb8b002645744048531170a0aa44ea82a715e625940ca85770e421e348918c1104861f045bb457797160a9c579915d0aee2e12298c2a913aa0a9c579915d170a004c4b281950852112c5bf812d101214c45c584090e4215da204c78d0e2e30445bb83010f824a7c1918387081114c6009915d10120aa44ea8965054e2bcc5c286850852112c5bf812d055a065445d868b0fc62a945bb888104ce03dc38c8531235515de3d2816086170c2c5bf456980261ce4404430b8ad20252121c333066a22ec1fa8b7702020c0412190950616329c18b865d098a19022b4c477002615a419888088ad3112c95d8611002625941bc8b510e724764002c00504d5153607b8b768a6302d4354452386020cc43a84521858a2dfa268c00d21c112a6105917327d608c2252ca4b0555124e07a809488e709fc890861e88df21e4479432d87e60cb221bc00d1bd9102e476890f0876245206ac62101a90bfe2af82fe857b50844044095857a025456a8013040e272a15ec09521262b5204ac013128e223c15e809522de06a4594820b06f62c542a780af237a45943cf837111e2106419e829d0fb1025621b801308160af44478b27181602541c58a7f0202501c2394095812a10a420f880707f300341fc40958026272c2378a95086e2cac00989470336102c94587190de61c743df8a2b111e025458a945d04060ae204ac2bd012a29fc08084738602454494f82830ffd02562a18873012911be21b8013128e102c4cf8b290026302c3448b271656251c0cd928b0e3a1efc447940714fe2c8c1c58c0d085215fc1d286408887004c6054437a84210da220c00d1ced10de0098c0b106a272a1f7c5570c4619421d9c1a924390a760fa88a70f05016e0e6805b0ecd04de348813684971a4423740e392d6110a049c24b2126004c0b7820b0126029c1b081a921ae46f432b81fd2202229c2c282aa8127024c12590930026082c0b780e300ae07d403a81a90fcd038e125829d01c6)) (q (ReplayFast.packedGroup 6 0x25dc30f81f70972164c00e8c2319e5022e1b58315048642e4009816f098e141c83d830f22fa0dbc32f850f0bda435c0b6828104ca1174045820d05fa07bc22a91470542064c144880910fe24d40e8847501ca0afc679871906be3ae43858aa91579022e2f2808a8487141c187836b0bda435c263816d0bca004c0b78043001a04548a084370e8a03bc83582f30cc61c348c4933f08ba0964306824286d7004c0b7836b0a1e131c1878507062a0624a10873f024242cc02182f3018232c467f83ad224a31941d08ca4875b0dac18a90db0242010c009850f0a0e062483589e503a6103a1b5c5f506d613241eb9125185a20bc02182f328420eb400990db063e407c5488ba6875b0dac2fa84c900860bcc00694212186004c0b7807306221cfc8d1821b26190dae2fa84c921862334090804114760bcc1b5844b16ce109a1b5cc2d0bea14940c4942126190b3e4d68ab7151e475458141d183a207cc73f83c51f6507ce1d683ab12ed07467408fb507723ec2031c41b06d644e418c8acb079a078c0f980630bda440c167889100320b22031c1d100c62f7c54883cd03c607cc3e680f50b221d9420983b30bf209fc22e801922050f361e68dbd1ade0f146db441b86d644e420d908104bd106e1b5841b062d07ce7aa81f317ed10863e68ab904bd106e21081f308363bda210ce55083721dc12f436b837207641b587cd083610b42109400885b06e40ec841b03b608dc73c87cd08431ae41898ab8883736dc6e6912c86d707cc0ed8f5503b20dac0f980f50f9a0f340498355176623521b5c03d0aa60dac851872b209244542ee43cd83e60f3220bc1d71b1510562c491b882b306440ac91a504c5100e25084e125e50fd62c7809487d7506c3c78d5e87b3118c1ec40339b62368c0198d5e87b3107c6c243d78086234a1dfc05700c60c7a1c7c59f0c7620ea1bac0430c9d0d9e021822886a3194c9cb432f801a1982032c01302de01920d7c5e5058e140c3a182aa811705b432f855d0afa052459c406582da131c18a8043061e334c009806501a21cf414884db113a2ce2032c2c7021e003408a8043226a19a432e8665035e019487f82f3011501969cb82ab03020192084d0d50212041c86e430b89921892148c55d0abe0a4217fc01316710bf6287861e85ef149445992c285a70934913428b8dc640420d2c1a5114109b611982271cb9077e0ef90cc84cf00ac01883ad078a3dea12fc6b903e6235212cc5e50c6e0d5a121c57d029108ae2d091bb0ade0efa08ec55d09b5030e54f826d15d501f64c980c300f9030608e85e10bce143c2838243001a004c0b7816d098a0304049913d063208ac3fb86330cbe0d9c8358391106d08ae89e831921665084006801302de0964231845b0b2e182c34582a7093a08aa12cd13d21665084009816f11ba48b45d58b651dea0254242826910510306009816f0486141c2f385e102da096486d90b32842143c00684c520d6208c0608b651fde08ac0d382a703fe227c46790a90fe908ae32f816f041608ac9cb4259a84217842f3850f0a0e0034009816f062a044c1aa835b0c6620cc470815503f20cc420b4243802605bc0b684c5024201cc18a811d0a0e143c2f385e10312024c12182fd01821424319860b06a212cc26c424382da048408e850f01260624283807506260c5403988cd198a004c0b78243034e1f9c936825903fe41cc1aa425982de208a121c5e10a1e141c0b784c5041608ac0fe84c50cbe05242b893968457165c0a4860a84470ca4378420fa2de118a100c99b251a4a2a0d7cc2f0b2a022423d417189c642920b6c5eb023b131408e817d0b4246ec25582fe82bb066c0cb88fa8237004c4ad40c386c60de420d407d87d62b82005c00b0f3a368c6af803d001636c494c87310d7a1c9c80c872b09763634824925918d2413c9478c59032a19d467680948067338c6c6400b9b62002c26f830f1b460d546af80330c42506c3959049097611246c6816d02f6413c0f78553226e046c2694033a8361cac82484bb251e3632005c1711b4600ac0058dad08f2369426286251b2a00cc01884371b520e9c359403381c20482005c1711b460bbc6d282d31b6213141a78da71abe01f41af82f7254a35fc3a381af09c22efc3128d9502ba00c401980c30016011436c81d282bb131431290af1c0a05742f384810cbe41ac3ee417185c20c6209cc0351389027e26185d08033006415380130271006600c82a7098e126424b81af117e142c1418255013e07dc31b84830026024c18c809502e20c0440b409f83ee006415381af0932125c45f828304aa18dc04f417190b20ebc06980f480330a9c2858c8d0542126400c8d170a1606bc24b88bf02e2131c25782a90492083c0b4903921be14ec10082a9005625bc04a845108be1bc4046822323fe0c4c2338a428447202c002420f8542126400c8d17177e0aa487f825f02d341aca32401982e2131c25784e10c4200c4107801903a63cf40fb815304b218dc11b8f8f1c2e3c547c4814702d1006610781c90542006410e8152841f126415091730032088c0a941a386b602520b8c2a70542142c009820b237a12640b891ff0626048468b81dc82e306bc24c8497117e004c2858a7a8273142c1054135841205bc433860881ef421489a40f181ee0aa407840f781e62bc44b180f71586) (q (ReplayFast.packedGroup 6 0xfae009894087b7004c49643b9802625ea1d9c01312850eb6009893a874b004c4a543a383b2375a1cdc2371ebd0e467b685591edd0dce6da80948033030400c436f89760faa1b5cd8701824fbc20b8db284db09b45fd433b9d3e35d474e8e5f1bcd0bf606983ce85ef15ec94a42e585a242aca0d4209818233ba0b7c20902de0e9214dcf8f045e3cba14bd06b1c8e41c213ac27304ea06b2138ccef226909be8bb938c84bb0f2422e8d8484b3004c8fd40db81ca025206cc0d901b6090c10389fe81b7068400691be81b3036c0d0800d22de08240b7807300ea03644358cc50e9600ac12188a70d8a007c857842908ae11344b9845f073e14041338b8916fa2e1c88e86010b160a6c45880ea81b7090c0d0800d053e08240b7874b003e01cc03a886b198a229c10e807900560aa406c805f028a45bc06d90b702a603047d3885d06a62742121c50f0c8508865a18b2106f2254a105caed12860de4586420587161ab206cc00d00e603620fdc26f0187030c13882791511074e57d893906f22b8a0c9c68904d50636004859e8293128c04a4133899247e2098c50f130503c630188a081df00342c340df81a2239a06cccc51231032e5228a3706f2242a050c80912b605bc1c0832c812f27344f5408b802603c2042c0830226045402181a1034e05e40ba801302de02143a28437179e022c098829681170304835913d099205bc18f8023061a06c42cb82aa810b020c08a80010bea004ca1f8175034233fc263816f0a0e2a9c021843708460f243a2876c8107022c042806b086e2f3c08b800d00860c7c04184c90bc617a4331906b014205947ce8894810702140419125011601ac08b831f152210dc0068281000250fc009816f1e524ce4a2583db065e32cc1e48d851dea0a2417690290a9604ca045c08500d6045c0218083224a0004009816f02da131c2838aa701160214187819281170034a1f801310fe0af4144895d0cc6164c21e8c6b1df901ae035801300020214a1f8473102d01ae036808b0082000404283110e7e044418a8083224a0bb41ab861f08e62184035849f094e147c19b9043150a0e74555406b802605bc013811119d20d344aa80df073601ac0fa88b8811701b490e917d010a020c892808b02da0c7c548861f206a07f2045c08b0a0e0214009816f0002131c2f68aa1088242e414080831261022e00084412172021414080831e52512c9cb408581160214090804100020c542fa83572005022e0428121008201b400083152186004c0b7811f020203ec2fa926f198a1f9c466818901064494a1f8297062230b41b985f5099201040b7808b244e410c0ff80cb0555022e616816f1556082c09b833b102d02160c480430116004c04b85f5227a03640b780730046020c89288e10fce31ac00090c3132e271c18884c9287e03bc8ff808481df13e4144887f101207fc4328841085624d41d384330a5a3ddc5e38b9e81b3436c331409783120c5486d889e81170624021866321b60c542fa913d00020d5a041c367002632ac04184c90ae2022c9d28d0518ea088400f806b0c261eda045c0830ae217f408f40838cde32ac000828120a203a40418001287e004c0c6880881070004a1f801301e200143409051179e1da40b780d91126128424c829f154e067c1e48b1d06fa25844b489371242257c8c782c522e20ab42d8872307dd0006041836b00020d9c13f808b0502099421480132842025c14f8c75055203bc1a7844d26722a2c404893512ba164c45881fb0c022422077c36b04fe000404b829f0745025e000808b06d609fc04b8cd90542087a04bd42106d6000413f8cde8107000404582f68003022c1b5801302de000404b85250105025e2f185e909920814335876b112a12b2048c4c104b9020ea1080010116004c0b78083012e2a2c1a7834b1dea024418f83730082138a04bc5c7051243e438884b70ab2024472b84cf09ee1e84824904f0039024618892088107022c794836b0502010c0068117022a03bc18f80cf0106139c909408386d6010c0068115031a198a02dd1ff00b5000604593390002022c1b582810992020c1a7942100aa02445b3845d0e9e0aaa048ccd91099020e000865700aa18fc86b84628003004c0b786570cca1fc432f853f09920e448b7836b04fe35742a285410a86154c299808b00020bac9eb90028003004c0b7801509920dac5b3808b050209942e3834f05de0744000814900e60c448c48ffd028a03b403c8083012212dc0ed80971d2231bc0e940979be63b9c0348eac812302440e980971d75074e129822d05c9025e1af80970d6e1ccc80e84f3254a3bfa048ce211f723eb425e8c6e8107074c75d8ed501063a141168f3881070d7c048808313e6472c50c41d39f3e12220e8c013001a04544224149802605bc69490b903423292045c36b0bda131c2f2831504fe004c0b7850f0a0e090c045862f0c1612cc0a4801703a60c9430f4149a1ae004c0b7845905de352c22e408b86d60c3c28785ed21ae004c04582ef235a0bf41b5408b86d60c54121917d061e1cfc28785ed21ae131c0b685e504fe004c04581a1053e224c30f865f23fe05242be8817089a1a9a045c4c705e6022a0c9d1ff0c3d022e1b58315048645f4187873f0a1e17b486b816d05020994009836f01160e84144880910fe24d423a80e50e22) (ReplayFast.packedGroup 6 0x15a40cf842b038909861c48412843f07dc47341cb8396323210ecc351fe617320c4cf851e7e3f742e78fd2830b12141be8af080b72a4402d4179848606220b8c56d202903d68ff8288819f087461c821e8153006c3058abf217d01de06c81028053142c0148077020610dc091407780e60c4c94f91e90d6e178a014c207198a04844668797062647a432e85fb272d006e01481710a16141400d80a9019e081c8b788350a060aa432480c121fe01dc081402982e202a4067810302da006c103916f005220d404a80f50da2118a0b8c0a9019e0c8200dc0a9019e0c8405480290242142c41a8543003606140548171094e142c10388350a8618cc2af857482e3142c014917d036102a61038029106a150c03a81710a16156c18990a5196e18c466280a90666038c14182190c6502a6014817106264294662816d0a161414103916f106a150c05486890a060aa4341859100ef0a0c03b845a8153033c014817106264294662816d22de02a42318492815300a40b88313214a331403a8543015232dc285820722de20d400d86a505062e5c22c80770c9105c667791d30a8608c403a80cf040e45bc0148835003605c436c86270cb60d042488595067e255422c839f029238d401541718a8633bc8e98231019e081c014883501f605c4130901f02f2047c2cf8355226a22b404a426182e203ec67791d30a8608c403a80cf22de20d400d855304c20da415b869f06b6107c53f8ba484c3033c18b41718406033c8c58316819f00a42a18a8b019e01d418a83110c6208c46778203214a331413083310c462a1416984a1205605c2311c311214a0bb44608207106a0a0c89a82150555121e6f28e991d023a5c62e8e3e84c3033c18890a5062a150c3fd823122de20d41758495150a01d48018311062a29fc37d813b9c523ed40288ef918ba3f62086cea303b63912067c543003600a4545820722de20d409090b922fa09948528301061e08c456586d1019e0bb4177862b069e0cc431180fb079235f46c284fb035a121c2c78fd4819f20d401482070a8645f4852830f0da22b2c1188301024209948b783d909f628d2044cacb04c100a6014813b021a1a5434486530a86006c06780a90922150c00d810d0ca61a2434a80cf00520224470915904b7017c08140cf801a0f8401380cf272d04ee01f8043020500a608686950d12194c2a1801b001a043c08a82ab027600a435380d1272d04ee021855f2265043641a854300361584282850b0182043401f8043040e040c18c80a506021a6c86b800d021e21240c2863308f60ccc19e845b075e0252086c8350a86158400d850b030a14140868117021e0454052806506321a6c376836908f504362a18561021a0c54187880c821b003410388350a86158400d850b030a030428285530206043418983c7079e096c069813b13fe0aac4b7802b0c4214ec12480371bfe3de479786071ecd1bb606680288ae715cc32446eb8d1245d43fc46e983ee3232215c19b08551b8e6ba8d211d051b664b591cc8027004c549422180260882105c0130415074e00981d2812f004c04b40cb8026032a050c01301410576009815c8dab25ac623422b92d608aa0d7c96b035d05c64b5817080fb004c03e405d8026017209bc96b026d03ce00980f2849725ac12542bd80260af2205c013081512a600984a8819325ac06446cd92d6306a364c96b0d91132e4b584ca8d8b004c3d742e380260b8a339c96b0ce500a64b58028838b004c0e246c380264cfa2c2c96b0b09123e009848e8d6f25ac4cb463992d618e2325c96b0c95199e4b586668d67004c47e40a392d6028a357c96b11c50ec600983b08d57004c47a42b792d60ada0d8c96b03610e0e00983828d4f25ac46446a592d622da34ec96b0ef51a2e4b586fc80a7004c029447b92d611ea341c96b154101de4b580768cf325ac55346778026327a337c0131c75026600980988cd3004c49a466192d6300232dc96b1391086e4b5821a8c9f25ac4e3464392d6249a320c01323b518de0098a6e870325ac1c0463392d619a2318c96b232518ae4b58c868c4f25ac445429592d60a52312c0131089188e4b59028825f004c097461d92d6313a30bc0130dd118564b58eaa8c2725ac83d460d802625fa1dbc013076d182e0098e728c13004c7d1436380260d8a2ffc01312b917be0098ff88bd725ac63945e7802621fa2f1c96b183d17864b58c408bbb004c40445d392d6329a2e8c0131ce916c64b58b708b4325ac66d459592d61be22c3c96b0c2d0a2600982888afb25ac3c2457792d61a2a2b4c01310f915364b588d68a9725ac3ff401592d600522a2c96b277112ce4b584b28a7f25ac434453192d6218a296c96b10bd14ae4b588528a43004c9c9451f92d6182a284c96b0ff9140e4b5860c89f325ac31540b1802602c2013c96b004d139e009890c89c7004c47f44df8026241a26dc0131201134e00988ec898b004c48244c18026246a257c013125512b60098902895725ac25644a38026245a24ec0131215126e00989208913004c4b34485802624da22fc01308bd120e009893e8903004c4a244758026247a235c0131299119e009895088ab004c48744518026248a224c013122910ce0098928885f004c48e442d802623ba215c01311f1109e0098924882f004c4a74413802624e2207c0131279))))) (q (q (q (ReplayFast.packedGroup 6 0x4e625e813885671564384905480730c547c68ac706223da2019c00b062a0c447b3802b00663dbc03980390b9e17d44c582b307fe438c15a834f06963de41ea8b32856b00ac7c391651a9d084e00d83b6807301cc1888f670056010418a8fd71f0e459401c847907fe438c70a8543030e3de48d1803117aa48d20c3c3d519ad00e6039802b1f0e459423c8a4517aa0e9c35b8f788067002c18a802b06460c447b3835f00660ffc02b90e3015a00e4018818704263de41ea84528427015c2ca88cd0622438c538839d19ca2d9a0c3c02b00160c542e785f513160f145a940398622015c8718f6700560c5401c85f513162d741ea84371ef100e618a8f8b06223d9c26791a31ef20f5417c87371e2500ce1888f6706be0c8c019851d062a0acc1888f670056015c87180ad234628e41ea8f7880670c5415984c906223d9c1af8f8b00560c8c02080310d9200e40198ed100ae438c51c83d51ef20e841364033896e0cac279400b9abe36c425e8d8d030e36b401a80330062051c15a806920b215646d9800b1b5d00ce0198da31b6212f46c68519030e36b410984ef001600ac6d9847920b20ef4941915b0f4e1eb411790190f0210dc18790c9087e36a46d290610aca0c9c8e7870e842700cc6d18db11b1a14646d7855908ca113c3d385831b0e40640f78437231643246d48da5050a0b5c2678b5b0ac6084c68b8d94830f061c0198da3051b00048574187824200cc6d18043045215b2019cdb105c200ca01bc237006100ce6af8da3006e363428c80331b66002c25a8dae8067357c6c68da30afe00cc1da8187052e040c0f78c8d053222142b64033846e36346d18d5f080a01ec28c84bb1fea34f485a803317fe1c9c395819502564064824814b20224a3c365809d0a7219d48fa86f3149a159c73884d505c9061e0dc8da30976357c0c3828d09de03046d98d8d27a2079437286f3052e14e43da8b62852f404437790190e5e1e9c60985931ab10a362ac8dae830f357c6d18d8d006e12ec03d904f00d234e43d3814501ca4064018901103da41ac0f78285052e0732036d421212644cc1468117063203c41b080b305aa09949e987210d9e13bc07091bd22ca10a4462911705a60aec07883610166038458f8187048a01b2169c37b074a32641ed42bb8e361e641b080b305761bec3a942bb8c8e16b42d790d1166a2c84a038a9c851b0d8405982d501e213bc132916f057e1c7438d87bf0f3250848de9165168a2d1c214934f1b8509860f18eda830f2cec6788b48828700542fa40fda15a323206bc06d22de035c20c80fd247a0bac18f849711c21964169834881af435c329806d035203f491e82eb00860c7c24c8073022e035c10d40fda2de0c5c049831880db435c32a86530cae1a3c036916501fa050c37a901f0742061c2a580ad0519050e04a81a9088e10641b4833f0822181432c868b0b3e38d44b740fd812a435c3478361016606a422387410df603944bb406da1ae1a3c34986570caa06a4223809501fa050c0368837061a045c67a841b0c11050e86b86530622050c036830c8287125424f84a120364504007801121720d249a640fda25606a43ef80fd02860c4464683250d1503f6049882d01fa44ba0a1c0952536128467a8a0101ae25ba078c26106c202cc0d48a1705762b5c8b78adb0a122b7c5b0830315ba16b427a80951cb20fcc3cf85d50f7a1e640788ab102860cf4296802b05060b4c453452d860638d219ec33d04c114268de8260867b45bc31b4303a842098215dc26122de091431b42618576098456c42f1810e2552130cc5b003619020bec50f25850596a25853f1f3901b60d4896d00d904d686b838705e103e600684311a3a171422040cd885a26ac1bc837d1346006c4d640238b3e1a240118113079e03343ca80f90461008e8b78207237615fc01181030992177c284861513fe0dac85f89b2804741ac0be8978802b030400a828104c2008c0904015860604d434386350a5a059400a833d1b06310c646452d80460c7a181c52d04c2008c18187b702410c0e01185990a060c0c18f426184c20cf614081350c723232130c2a7055241ac8618687001244943ee8023026a436c6168d3e8047008c13080230b2e1664407884c81f7046404140238182008c31a87b6804708c42cc85970c7e319c8618d8300460cf400485310ab60104801808514fa03ec36c455b8c7e0d6c31f943f158216642cb8c67004616e487390ad054e323207dc0fb1c450cf62988c7924de1c0c008855b067a400c9c14261818230b20bfc261075905560ba817f0302047c0aa90b28ab716dc4528530826b165c2cc880f026a08c2079c20701e5020633e808081db01d4076446f88de210a27ec65309f9002e0b6800a82ef125c2ad402d82ee00b22e7c0511ba9103e9e2840e8b9b12cc43845c5822e24ca2cac499117913f632f84fc8b23489c8e0456d8b8a290a2adc4a70ce5150e00686a489271104215800d0da20004190442b873e05b41b0800d050610ac039807506260c5435784910c8a323404991ff014e228a248c01b08b6486c101805288b7110c20d860a88570034368839f8342003413f850f0106187c03689e1073e17e48568836873f143c0d0808302da0d84006831301ea47fc03182bc8683003436842d3815e323215bc203016107160068120833f) (ReplayFast.packedGroup 6 0x76c0d5901d1982492a031c2a122a616fa02fc0110d1a425c1ec860a80af004400d831f1a8e28a2008d16f0a1e0044016810f001a045c34d8057247a157c2ae801b0a16141418c820f0a060294835864917be480202bc011247a015c008855f0aba00b40b6801b08860ebc33680e321d6186432483e5022e0c6202bc0110abe1574016816d0036110c42483ae8023015c2af855d005a007c02f80c50022018c0438815040e42e4215881c810f00b4287805f061e47ac34d406380be006c22184c700ae157c2ae802d02da007c074866d1042038c30c90b90849017e016816d0036182c031844280af00b40b683150036116a016c207005a33bc12d916f01b2006c1218383088600ac03a806704ce29fc7ff90be805b096c8b780d9033e006c305806701e2017c277850f06260aec1db802b011a19fc46f809f25321c9c3958733209200b43628b17165e351400d916f088500b6285855307a600a41c087ab0c42144c2938f66803f006c00f4021831206b200fc01f04b60084677802d003e45bc103819f00ae513c0434057a2de081c2e882030c1a182c033803905c2084c18b867f057e1c843a4803d0646154c17a8acb06ca21741ff8481016a3a9428a8c60804300b400f84ef0a16143c2828021010e03b4033916f062a015c30583b704060b4401e80b30c1a1574060855f0c92081c09285a701e20b54173867f04021c9c46f81bf0376004c2d0851317cd03b600f825a810f081c8b78382805b007c06c825a803f080c103815b0d3603fc00f842b20fe00340d0815f0322021c02e8521069203b424b82f30635007e0e68345068e355c24b800f002e021c4aa801f005905462a9801d02a21c442c68803046e0e8a016d01b106d007e103815b0d3603fc0e68345093e125c2e481a91aae0d1c0438955003e00b47d28bb50b8647ac735841f17da0a44123860a839b056c103802d04ca0734150916f033e0edc2e8860b25161c743df820908223e9414742098c221a8c65a820922690a3e33f8429088611c459785ad07e6163c2ec41cd840e056c34d802d05563264147821504a20a448b7860b07b206be17886d882b7081c13f815b035e199c1558c99041e1da20d7c15b035e1a34a04856082b70e7c154907f06c200340d0815f000248cc5e784590d1a4304265834301da0c82016c207040638b4246802d039a093464c82d7093e183c54282ab02b60fe216bc2031c5a07341268c99040e212c1a4800f002e021c8b986af04620aaa169cfa5106d0aee2878382839b073c61581cc856b154c046803104ce4a24159c2371f1d099e1e1808c845707c407583f706c508762c585930761086e8b7801b0c1502c604380b082cb00540b240dd81d626aa064cdef045a375a013c0dd0af64d84013880f185e03220f8cb0b12fa0faa0f6c2b30235051e1138f4482730cdc9d74101810e017206bc1ef03fe32440f4408d801600cc01c808d00af035c06c80c100ad035e060809306b60d5401580d7191a0a941538c51215223442ee40d781820c4c03991ff0bba0e5435b896e811b00e4019800b018245bc049916b00af14ec1cd83c7006100e600580330072015c565831680af015c01c86b11eba3d6c2ac8e07006a04040598417011a3c2c232851901ae1e9c7ac9019028e07ac0f682b500610406703814500d23c2a01ccf5b1eba274401c40579eba015c4e88e0706b63c2c06bcf5b0ab21ac488a87a70f5240648078c5920220a140f791790c86133401884f719920e6a02bcf5b1eba00e60f88e068067002c019803900ad010610e81391ed500e606b805f0622171c01c831501ae33bc8f480d9285645bc0158041069e01cc00d88cb04460404375859f043a06240a383c900621adc327410181b245bc1118041062a217443281470062080c089862481af00e4188802b062a035c115810107d20d2c171843102020c441f4834b07da16ec33291eb0f9e0c5403985450d6e0ccc19b8cc5051207f410d422b8622171c18a82b311960b8c02dc31123fe01cc0208315069e0cc4199833505da10c410d805b22f21ad44f48cc517c5086e4328c8d054e0f2206bc311008245941c2834f06963f5c8de836122ca424c04a846101ae099a01cc02b062200e410d874121ad086e10d84c90622171c11584c90622171c02082b305a61b2210dc5c700820c548b7942b01b2017c1ab80730c7e43b410d845c85670cb42ee403980560c5425e8825043a3dac1af92f90071015e019800b062a0acc188805707223db47b084bd099e13dc3d09049209e3c3202bc05700360c5467792cd035a03648b78311005601041db834f076247a4039861705761bac2cf8c17175a164c7c442bb8762025ca158865182e43d41cc85df0c9d015e02b82d7069e000415d42d78862459408d85e7010a0af4072803080af0c448ff8041062a323484982a5034e0a9c04181ad04b20d3c198833511ee13e4432811f00ae0f841124213a2de33bca278212856700ac18a83110566384c3ac8e0885670c4419182b300ae02b416b8031046e00e42648595234200542d142d7864600ac18a82d30bea00e411782bb06ae0dd479287591e590aee02f8b452386119a159c2b30646010418a82bb05a6220c117822914ed0b4e89e828d06ad0aee18a8031046e08b401c830b14ed0ad60f782850c850ace18a82b31c26)) (q (ReplayFast.packedGroup 6 0x17ac34d4057894e00a4103850f0a16006c02b834d002e080c8b9855f0aba15d43194057805200448b7850f006a0d5c22e816f0d3616f43244029814a004403b808700f245bc01a83c9062a04841a7802905de08a40a38077010e01e48b7803507920c8c18782070052015c8f5850f003601f40cf83150242038419486171fd604b40a586cb0eea1f248b18b9c814b004403b8087069e1414285868901821a0a043c077061e081c014805723d603fc10183152166048400882ef22de1414285803506ae021c22e816f17b2026e1148106810f184c2f084a7042100a603b83152166048418780110a0a142c04d8357014a021c22584b3005215cc32540a5813601dc18a800b00560c3c8b7850f0036048c22f8501017203047048e171c1638341af83ab169d026e0088077062a002c0158121061e45bc287801b069e01e4043812308be140405c8e091c1a061c7084087a5b651ec8754079802201dc1a78203062a42cc86d8121061e0bbc282850b0daa0ce419b80d326c20424366407784060044081807301820d6c1aa801b0162055432c81530022040c060916f040e006c1aa807301620d6c0aa86591e7a0c4c033855d0abe143c2fd88ad0aea01f407185130569015e8b7850f0036279c097837903f500d6008803501b201dc17784d101de0d3c2954035840e00440438cef00ee46bc00d800d00f203e4214800108ae0d3c226828d0456124c03383110b8a04448f48011010e026c8d7845f0336099415f87210d7e02ec38c86f30036140427d942b19de01dc17682ef028a1a6c01a84ed04c62f6455c8219042e335402b809917120874356409983b638f202bc05703e62db47784035849a007401a871080f301dc03c828d01f101e6008808719de1fc48d782a900f20a1c9d4939901d501e6008808719de1fc41548265235e006c03c836307620b0438e871b0f7e1e6407c842907164ecc5c44079810e33bc3f880f90022080c34d829f055209948d78429089a3bac04c82c1071601e439085930e2e2e8c56887b91739026600891af003603ac10581f103a6315c40d84bf0b5a0b6c1d6407980221134214826500ee46bc160838b040a1c841dc8bad17462b4438b82df26be2e741c3812280ef01e403b8087840e10aa03cc321002201dc1aa801b034201cc2e281110f8a0ada034c1930021014e029895480c7010c312405f9d223d3a02ec20303a100d62a98035097a01a202bc2b919822d3a016c0151925007e8a791688027154c3f48dd11a2a12f4401914c802300b4101808700261324008801f00ae0054004869b01fe16c423d8a4b2316280c18f4057805a021c009828d01f245bc10184c9227a081c155805700ba017c2c290bd0a9901760168207010e004c89e84c904060a3407c82ab00ae09fc34681711a5d015e9308cf50b3a34dc3198ca322f242e2009c203014a006c0398075005a046408b8087040e015c00f80130d12005436080090c7e18d434d91350292198432686650131004e016820701e20994052916f0026067c15f87190de61c84367871d0dfe02cc10181171e7a006c10d80870afe015c008801f055618342c2942b062e25549cb8463084a2b2c02e820d0292018c03c8239070e3b6409487250fe60b4439381bd1981004e0168207040602948b7801b01e2086c04380110b8a0aa414f809b0d864c4405a827f285600b413287b70a66183400981bb2396214423540b580360044016869b19ea19349c140a580220c8204fcacb063d021e8b78087040e00449618341003602cc04f80a500ae0044190802d25861a6c21b902f14fd029606d8976813f004496183f5076d021e016820700ae0044132801f022e044400d916f010e0c4467792c3091e17441f6869b076e19fc337819b162e4a2c58d8b2f0e3a1efc04f85cb046e3a2c1af8e84813f16b413289770bae027c1af8e5703b60934771409f9f5e076c11683d51dd2000c4468fbe810f006c22d802c80af015ca108057016a021c016820701e209fc54b8a2f002200b41328525130614cc53981bb2395021e016805704fe081c078826509be11ac23a913f0e32006c09886f30902346c2514057805a081c078826522de015c2358087005a081c078826522de015c052846a80af00b4132820701e2006c8b783b703364a2c38d87990e3a1efc02b8221013e03e421493b2813f027c0594057805a081c00d916f076e015c0088cef23d20c2485f86eb054203da05ac02d04ca081c078838b085203e4052c3730165015e8b7801b00ae4bd45974057805a081c078819b04ca4a2c8b7801b00ae4ed40528221016a036c05940b5a2de015c016820701e2099400f930f0546021c38c870b166e4b4455d40a5805a081c0788265276a162404a409f834a025202bc20701e2015c342867f22de2d0202bd16f040600b410380f1055a09942a980570036021c2358a2f112e2d045398b1b033633dc29e87190de602f466081bf055208842c5816b0b024eec2588c04810f0e2c21483f90552200202bc0570166021c5a0809f07ea25da04fc203005a045c51780111a8e0c7a043c02d040e03c4008826507164ccc214801b0732088202bc02d040e03c4132819f05861c6437982030022021c08b913d063a462c68684df145e0de402b40878022007c2a98e971d323a246f284b120a6145c72687a7089e) (q (ReplayFast.packedGroup 6 0x16c8a5872101ee03e407dd157004503e622a80cf22961c8438b86cf0e460ab433a908714ae0534162918f08d24f241ee83ee81ef1e340678ea106fa0fc424e405b819e263c1be84d28023004402d40f5802203f2077c01101f503b600886e881d700440e540e9802203d2042c0110109020e008808281430044050406b802201aa073c011059d038e008815c81b70044239400580220012045c0110115036600882bc8127004404940d380220bfa067c01102c1032e00881ec80ab004402a40c5802219a205ec0110c8102ee00882c8816f004430440b5802217fa058c0110bdd02a60088ac0814b00442f340a38022063a04fc0110bb9018600880608137004414440998022191204bc0110a8d022600893a0810f004412c407d8022046a03cc011220501de008851080d3004434c40638022120a02ec0111359015e0088a8e80a70044587404180222c2201cc011160500d6008842680670044557402980222bf2013c0111621008e0088c8c8043506c39590490e621af43939019097210145b18c5918d24a3c05b91f48037004430f4017849a033a009c01102c2139c1be8a4e802300843338023004e00840148011040e1a24118854119de183c00986eb064209c4176936102462f4c18f401380420044014823100261a240198027002e00e417685410d06177c1ab8d2b21721b52009c02100520044013844b063e00440108029040e1a2411880230d3645d4775854119de183c00b803905da12ac019802722ba006c8c582711166085c00980cb0762343400f87e90b96117c05c8dd28027004401080290d12008c34d91751dd6004c013915d006a006c11b80e5003e1f8404b403980421a24014801106b6112c8194013802600841038023005208c4013803904e222cc19040398042081c014868922ea0102009c021040e00a43448033004e45d44bb80390082004a01cc0210022457400d80cb0b1e06b2019c023004200a43449175006a006c899811500c5008e0138029002200841038689046215048ba8cef0c1e13fc08182ef05da12ac01189ff01360482011c029004208c4013810309fe00d401c8023006500e60148021040e1a248ba803900830efc254403980520044010802702060e641a7823109fe361c0d680411315009e0148053004e00840338039213608c450186210aa600f417387310e561b7c824929709160ffa029c029004208c401384ff1406081c7914027805200841188a03040e046403a80730cce09c401380210052004434486670d3645d400d8355062e040442a40278052004401082070d1208c4501866704e204440398075022e0464132854119de183c8ae942b006a006c17683111166028c2e98027054210a40298977090e13ec111845f0a02015c1b183b11b8e2b0a02bc09916d9014e0088311005200841188a030d12081c333827111660bb40888cef0c1e174c8ae80350036014c07280970446163c09d40538042004401482070d1208c4501866704e222cc18882ed054201a40888cef0c1e174c1068265006a45740cf801b06c60afc38c870b00a6117c28080e71585014e01480210462280c11b813a8043081c8b78035002200841ad8c31005233bc85f835508ba106419c805700360c8418b938300e6155424a84a11952166c02e8053002200a418b82f506aa0c8c01a819f003625bc01583630762117c94585010e421d241018fce80bb00a467782650fbe01da02bc05702fa0044010835b06aa00a46778035003630c422e80cb00ba0ce419087cd00ea01cc89989e9134901760088355006a0d6c22e8339066e00a467780a909f5015e008802106b60d5401480350036117420c859f105e15041218321270604140d74021806a008402b9008806739440194057806a0044010845d069e0bb4014942b19be0aac3a7821717b244641d0402180220bb4014942b19de00d400d83570042015c346882f0a9a1fdc459856f083a4e5a02bc59f0043080c02b801105de08a4014805d19de460c02e805702fa00a401a8079022616446c38827004101e6008805705de00d400d862480ef006c9fb812f06f2030a02ec05700ba004202bc02919de1fc4014942b19de00d400d805704ca01f403b8311119a03a48f483a1272d01de02b82650241015e008835700ae01e403b801b00520c7c895942b19de00d407f90b904c60e84074842304ba032a03cc2e1005200d400d8067007201cc15582030b0a02c44aa407780ae01dc18891ea80ef015c085802919de0c7c0448057021643f4817802900220d5c1768cef00ee44d409c8c7080ef00a404f405785c200a402b80670d3600e2029c20300a5015e34d81208053142c02b880f005205b48b785530abe01dc1898117062a046479e84210922060c00e87111a721ae203bc029006a01dc03c90b9010e1974103850f0d3609449cb4077805201dc00880870cba157c285805702da1414341834f17b101de043807700ae0c645f480290a1605b401a8077002245bc1ad845d00ae01e4043865d0abe203c10382650a1e006c3e688af06c61aac06583b10542204c2b5815080f301dc02b8029040e00d400d90eb00f241ac169408780ee015c0718011005245bc01a88eb0c1e0f2a03cc01100520176177801b00b901de00880570a1614142e64057894e00a428785050a16015c259855f0aba) (ReplayFast.packedGroup 6 0x1e40324063a126224202cc4dd1022100a02bc3250045014e04881b6808309e436d40398b9e08dc6bc40299b722f0a013d0ad24010026020802700a6002402b800507e200e4014405780820df4013804100ae104c1f8848480af014c00480398fc60312013c04100a6002401382a9033e031405e80cd022600e41be8005054215dc073403980c60eb4242868106ee4412013c041012e002402c819f00ae2ba423e87870eea0314066802706fa0ecc06183ac804f00240628059019a010404b819f00ae2ba423e87870eea009c061803880b3015c0208053001205140628059076619dc24280f3075a18041b891ff28920c8c17a841302fe059c203816302510176249817880b30df403580cc80af002402080c501f602f2020c009018a015c0048053017e1f8c57d8041161a15dc0b282a1151a2ad4134826f081d0106029800900ae010433a8569011633b42c980e5156a330c58080f122aa0cc4000835480af002406e4019803201e2029c009017e031402c80630082014c0ce808900ae017413b800507ee1ec421c858f0f1602043df80290bb20c042d391e880af0164029800900820014031819d07ee0aa401393350f161efc06280bf04ee0b740958057280e00a202cc0bf00b20df41f584f5018e12141fb89ef0b1e10b42ed87bd0f320aa41d9829f095e180c31640c780b20df41f58277017d016600480bf161609dc00480dd1616022405f84f5018a008ca248afb00b22d7c0c2405980120314078944915f6455c580854f0f76050c0c2403b8516071a004d1bd0012018c013803b00721804002836121ae017433881048077031c078400981e246f405f80f90cea00241228d3b00760d848b290d7284210a432b8059025a2c1457c89a909ea16242d683f30baa1f0c36787611d520e1c2cf827701ca00ac06a83d1029e045c05c8c52825b4594214942106c200ec004824501f219d405f812d134e26bc2d683f3071213d42c482d8825b03e430080bf01e200241228d3b00760d84a1090d70cae016433a8105832a04b444340c3a2c60c8c08240598cea104c1d683eb085a16b41f9814309ea16245f7403b809e03c2004c00901f203c405f803b15c62b848b589a30cea508457584f50b5a0fcc2c485d522ca1f0c222871722262b9201dc00901e245ac07c80bf0a6e0dec2168485007650841f5403b887a104c33a84f50b5a0fcc2c485d514d61f0c2578717222600ec1d6400980b2508400483ea80b3016407880c301e24594222837b0759030e0638ae480b303c48b580f900b2268c09780c3026a4f22061ca890b5e171c05f80c309ea03e433a87790f7e05042eb412f80b203e4078916b134610d4096902f070e43c43ba87cb082a2b8202cc53701f20dec02c87750f961054242405981e245ac21680f90c0202fc27a85c70cea4f241c3902f085e04bc15885af00b21e441d5848481f346f40a38aff048a03e20a3d1bd01f246f407880bf15ee508458983f30b5a13d48b28445160e435c32b867106c226c40a187bb0b1e17520a1c38907e61d8c3ba83df0f920bd4191836c82831624570413d87ce0ffa05fc13d14420d844c28a17028204f451091bd144e286c2c48143143e033c33d84c506f628641228a1d0b5a444c1f980be828704f40638a20828306b409e9421144104f6262813b86fa033a09cc1dd053504de20680371f1d04c624a849f09c2139427481370dc104ae2d683f326c904a69e787788247430c0608cfe8227044c22591d880d700340d0817900aa01ac06784930836001208dc1a7010642a2089c33122be09ac22592bb027a148c937410b802a09aa07bc60302560abc07b8241047e05cc9b940f78c060abc32880f70e2a08f490840fd8006002a07bc195028103ce00d8178817f0b6c3bc86290f7e15642ea406fa15a034a025c1c3009601ba01dc4451a6100261bd8aea800700ec08580030062002406082b2801338540188067011a304c39390190e6a08dc78983ff0b9e09b403d8009050a0a6407e81e68013002463a825701ee135c155403b800600c4079823700763e348128f110a3202fa01dc10b00ce0234001803118261cc411b872b20921cb43b886bd098600ec170802b012603041ad8e1708523c546ac904f216a496433a855706fa29ac1fd85ad080103ce0858559000902fe00485710216019c0468c130e4e406400185a90bfa008c07b80d68007019c046810b0226304c3968771001a00fc1148663000602fc857810b0056171c00a80f3080211dc80440bf8216019c04682e10345000e1e780bf007e08a417e810b00ce023460987270eae00ac9e8811b1ef6000c3038c191ed20f4c18988ab1105046e0858067011a304c3938757005608bc793856505f60e4c79283d3062622ac53b410b80ce0234170802b04ce042c17e88d08217019c133803f011a00ac1d482e104520bf441481550cb24f44857863f224a22546358ec90182076c7bb409f8812027a084cecf0466390a083c6c71cf104161b88022820710ac0e2410183ee07d487385b51f2103f60f7802281f3009c45483b281ef0684006811e802703dc0bc942100c2026c02d87e3002603e4530801502ca18f40a185f30a1a16cc29881b102ee0c4c86d40f9819e0df426280b107e2446a07bc179019e508403080f714420df426240f7833e033c04d87e30026)))) (q (q (ReplayFast.packedGroup 6 0x164002831d020e42046df805e80cf0b1c02c81e303b2008c083815700bf3b7411b8e3880b300146b782371b7900de01b80050a52103409b8031046e016201bc40d006e327202cce1716d23c52020cd611b7640446c74029800a00a200dc5df002a2d9a00bc23712e1001600d811700ea0b1c011801701de001426480410266177c31985491555001600b80570036001408b80cf00b21a5c388405980360b1c002801701de0a0c188802300ea322407491bd06c2435c1558657042a227200bc01b058e008c0398111002e0304020805905060634013831680b3006c1638023000a005c02080c1022e171c13f801500aa0aac2c2895503f21edc2bc93d100fa08b402c40178036001408b8f3d058e04940db86d72002019c02f8c8900de01e49e8801680f30c4c03c405f819e0994163800925ce1c74382811704fe017a033c01b000a045c028405f841a41445e787cd140a4784520401b80ce03f4002805f000a004e00d801280fb3ccc6fd88c71d69017e02d827503fe002202ccddd1cf2231c71c405184be31dc35c4017800a06b406781070d7213c41638023050632240f7823b03822f7476b401188da4092002c017000a0024033827301f9001600280170022008c0288c89215a063408b841b013d0146011811704fe4e3c2bc895503f202bc3db841b01b100ee360859e800b00ec00280c1002e008c0888011008203d45da920f2705010603986c103ea25542e285850555001608c8117195606d400b802303de004479e811104ca0024033841b0d721c44174801d0e4e1cb428c901920021dc480881eb00fe01cc0288d410e3a1b9c02c81b90082001202cc23b03de032401381c71cad014646a84010d0a3534244403b836a005c01181ef0022045c79e826500120a0c01d841b0d721c4446a801d0a32171c03382e90e4e1cb480c8771202207a40f5840107fa01fc342913f1a9a1c74382938d093500ee00b80110506015400a85e90046044408c82ab0202161407a8c99175e2554053834d09b20464a1d83590151005e03382c701fa07841138233002e103406085a91cb5005e00882c700ce03f40f081d7044e01d400b8229044e07740608ebc802f0b342d5801701be08947838f331c023d3c0f7817a802f07fc8bd4011802e069c04180670076424c16382e100ce023413b807d010e0044056403b80ae0b84163808d03c2075c11a82270212220c1eb8ebc802f008c004831100ae019c0f7801704e603f408b811101de06d4141823b00a2016401d81db0ab2017c11b93ff03563ac202fc253035638ca01dc05f046e094c7278e850076390a02fcf011e3e4ffc01d8fba80b3132401a405180ae043411b822d00a204cc02f401785c20024033801701de016200bc00904e607d42d5831123fe01cc871806701fa045c4aa85c517be1614252801711aa0aac8de80ca80b309cc0464035a23e0a0a019c2bf25ce038a00dc1ff0035000e01981ff006a025c045807b0596424c0418fa713a2000c1a9403580ca489a019c69103fe361c2f8827d0262073a001c29903fe01641538691000600cc13e85f50bee09a401a84c10afe169c22884330a721a0421d8a6a806707fc001814500e6069c153801b00ca00cc13492270d22024c09e887b2186020c42e87db27062744047808b02363a941be8a968067019413b8269155a0df40194097858e217202dc02300370a94849805b21260a9c05080cf013a1a0402c8539054a025c3488299003600fc2fa85f70afe169c1be8449081629ac25640978332033c3408539054a06b409d84490816136c2d780970f0e293414c84ac813b016404e80a184f6019204ec455019e0a944c7809d0a720a6450480cf14c219d422a8195142232f46f880f723ce256452740978f8e02c2049c2c7007d022672181d91aed016601182c7004601940448059012600fc04b80028127008c0328089024200fc02b80230182049486a80591b12025c05181b31a6a169417388390e4e4c9468840898046069c0448093244e42cc3cd409380b2024c04b80590006361a04bc27704d229a2049c023034e01643488083218634bc42e89d107fe506c39390192022022e67d81e103ae3aba044c02300cb03fc0d3811f20d2170415283c680b301644fd806506c22602032c0650012016484989fa80cb01644fd91bd13fa45c4390871709c6033c4f8837b13e6091469d89f713f2444c15c40598276138a01fc0590182143402b83130126019401f80798842027a01fc00300e60d5401f88e107c20772032c17723fe092c011405980ae0c6486d850702420304658805921b6508445a80a900460d6c1aa81fd1522155417b912480b3030465881230a0e14340bc8057060a407c02c80650d0e0a9c2be87ed11ca008a032c7e302f2508420f84630eda2b3c04a4059a8420ccc2be90a880af131c044807700f2028c08e8065062a030402b808b053201640a9856d0492186c21b80b9060e117a045c315061e019404484c7023a01e402b80990012008c13a91ff014200aa044c065062a0206042812080af424c02b868a80cb0b1c032830f02da131c18a802323fe020408180890542022ca108001014a02d48ee809e81130204011816d098e0224045c079023a07f2044c3150206131c28380010cf20aaa040c065062a45f2035c079013218ca032c085098e) (ReplayFast.packedGroup 6 0xb1c011800f050603fc8ca80ed04aa2832003c001000600b400d84c9058e008c0da800f000a0a348be90b9088200dc3f580070506005415588050c3a36147a584eb03c61b8c1168d9c800f0b1c07f919501da03ac12a861d09490006000816d000a015c90f8125036e1b7439782e7000d00060008044803b32645de40018006000408a805b0086003405b80af0cc50006000800b80ae05b4163802303de0072000c0050642000c0058001287e0182005c00500c60182001c025001600ac01f8003002500e6693836e80570094005802b010e00440708021001e001400690b3005e07fc8358fe701fe13f41908019272d00be0328022804306d4002803906d634cc117823507820082015c00b004a4f44013c05b03de07fc004827500fa381c9a0909f00d1002e01280050102015c01280050016021c6c380570022016402891a10b3e07dc1bf400b80b607fc0048275001607dc1c7800f000a054c21b800d07c600ac82f868b09f5002e02d81ef035a0bb4005801b215e46ec8b282951365002e002800b005e033c02b800f02a6016409c807f00a610dc02584f10dae3b4c0c58ec8804b009c06d8027008e17b486b82c7000a040c01280d303de05b400e800f00920cbc64c85870c5e04fc92493628093141c28685ed0bca042c28f83e326e1011e01280448083001468a805f1ba2341c3f44025804e009417680570b8e06cc0da8005058e034c0f78085005a00542f485a30cd603b468a8dd10fd2013468681ab0a32404486286ef01ca1aec3b98c8106fa1002013c027004a06cc0da8265001e0b1c0698009050607bc07f804109de05b4035842b0146026424a80330e3a1b9c00e8115008e06e400c81f503ee095414e81e505563e441498c99027e02ec23b9329107a0d7402482e70e521d343aa86a1009d012603b8079009e02e49fc86b31e2d011e01380d303de01040b6801d0132028c163842b050603fc11d8025036606d4007800500de465489a8bb5008e0604053865d272e437c3108c3f069a012417387270e564004824805d03b2071c6cc405d801e001402e8dc91dc23bbc3038ebe80bb408c9478eac8093003c00286d2803b003c00b86b9003a1c444bb822f052e3762023d19501564802020c025004e010401dc2c70506034c0f78047039200ea023c0051a2a017c6e8817b0fd101060138025226600b201ac0bb1f2100c600780051b2e078c03a402785da015c01282c701a60a0c07f8035004e00b600780052411009600293d1004a0a040168007064100b6002805d001e015c000808305da00b40ba939702e23ca2012d3d101160094003c00f000a05b46cb8077000e01e2012c05b03fe002406781ad0cf609941608719000a022c90f82ad03de4f447d381b70dae4064020855100e2011c024819b0d52049c0448025006207d4302408b85da015c02d81ff050603fc0f781ad006a022c013c00d004d00d6141859f0c7605c444d80348117003c048801712ee162c045402780ae03fc0078005022a227c83581f5004e0c7a045c00f003a14bc388407f801e07743f74003810e06d4002921f0052077c00182e70012008c393827303de406403f4065800a42cc0d3806480ff01fc7c54089a15e0d6a043c00503c2078c0054073801e00146cd81e300e501fe8088f1080fb003c7ae82271e6901e6007904480ef003c70f4075801e3ccc1178fa880e7003c7a34011801e054c060801080d33c2c8088f5c80cf003c9e8891280b3003c0ee902680a3003c2cf91a10c760aa40ea866a806f46f41a8847e804b02440078005004a4f44642838d006d00c60078050803f195432b83250d39003e033801f001e0b1c02c8030803f007c033c571001e2e4c00a91a0803f019c007802300d20944127824d003e010c068837519aa2274680811502b1007e033802300d20934037800f00ae001403a801f00e501d60028067004601a4126806f001e015c11b804d00e709fc448809a80d3003c02b800520a20a0c9c7857901064ce4042917d0002108c0d081a903fa512c1e49081132a08dc19d4067801e0d9c018c057000a14a409b840d006208dc70b8e5f1f190196834879a809b0014026405f80be0764130405f800a3602026c08903c6359a01bc0051f5236f46df8edc801f00dc0688005009a1cf41cb82c70046003c2d29051271e0a0c25090bf0c0a420c0fc862f0639003e01b800d006e08a4007804d058e008c12690ad00120994070820d0066045413f871d0dfe08e402280a30132345c29a82a103f211bc05d883d0df5013601b804d00b30a640ff806523d9013601b8009009a3fbc2d290510942126402c803f00ed016609280050bea21bc13a8d8712de017a026c023006e00140688059043e03ac0268045007e00640344059800a436c02c4021800a002c90f805f0072146c6c480211a21017e002800b18ee3214761405983fa19943ef4045800a0c8201bc037008a00140b68320808b00140904039800a34d484690ce806f011401b82c700b2008c0f7803927a207640ab805e80b300dc1638045000a0c74840803927a2078c0ec805880bf017c4bb8dd71c8a0a5c719405f846e37dc7818b691d610166002801f046e390a01cc005079a008c0f780050072356c7fa8727203240446b482371b25011601b8059024a019c0398551190a0114964805e80e7)) (q (ReplayFast.packedGroup 3 0xc85680a88017043c08a82c70856015c007806d058e0a0c02b8023001607d4076801904aa00d2005c00f000a42b45da9195015620da000c00d00160b1c01181ef000200ec0079125036606d40028ccf0081003616382650012001c00680330e421b3c0058003000200c403980e1004607bc0d981b5016601040cb81f50c0a049c0a583bb0129002e0038001000644f40398437058e008c00780851f4a0a0c005800d008646f41558c99177a46f4155847f006e007c0e486a68017021453f40078016001c000802d001e00148be90b9003600548928055058e008c0078005272e197c66781fc80370014000802d22fa) (q (ReplayFast.packedGroup 2 0x402c0a290190c42035c0174003800e000400180050242002489e800127a2004c01340098002001400780590272092472f856c800f000400281df0006021c02c8011227a00a46c3802f03de07fc00482731f1600e47884001800e000416380230006003c2158115001644940b4800d237a50ec00e832e801b) (ReplayFast.packedGroup 1 0x800f0006015c06081391226049400b803d00ce092403f8021283601ec28c83530e4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32944 : (runProg 6 (evenMask 217) (s32944,get4 s32944 0) p32944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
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
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h76 h82 h84 h86 h88 h90 h94 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5238 u38 38) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6080 u70 70),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u63 Z3127 63),(R Z6968 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4530,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u76 Z1439 76),(R Z5492 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6310 u85 85),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3272 63),(R Z7140 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4771 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u100 Z1796 100),Z5743,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2673 u36 36),Z6592,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3572,Z7396,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z748 79),(R Z5058 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5845 u106 106),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z2966,Z6769,Z2966,Z2966⟩,⟨Z3747,(R (R Z7680 u108 108) u118 118),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4202 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1285 u90 90),(R Z5264 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,(R Z6112 u85 85),Z2343,Z2343⟩,⟨Z3177,(R Z7006 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z328 79),Z4630,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5633 u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2531 113),Z6416,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,Z7169,Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4831 u106 106),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5795 u38 38),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u113 Z2743 113),(R Z6656 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R (R Z7488 u85 85) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5139 u38 38),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2133 u106 106),Z5864,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6817,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3795,(R Z7762 u108 108),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1351,(R (R Z5292 u84 84) u106 106),Z1351,Z1351⟩,⟨(R Z2370 u38 38),(R Z6152 u108 108),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3224 u118 118),Z7064,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4668 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5688 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6476 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3408,Z7331,Z3408,Z3408⟩⟩,⟨⟨(R u79 Z659 79),Z4857,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1913,(R Z5812 u38 38),Z1913,Z1913⟩,⟨(R u127 Z2837 127),Z6691,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3663,Z7611,Z3663,Z3663⟩⟩,⟨⟨(R Z939 u17 17),(R Z5164 u38 38),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2150,Z5980,Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R Z6869 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3861,(R Z7811 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4450,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1392,(R Z5309 u84 84),Z1392,Z1392⟩,⟨(R Z2399 u106 106),Z6264,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3255 127),Z7108,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨Z1712,(R Z5725 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6559,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z7368 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),(R Z4884 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1980 40),Z5828,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6721 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3713,Z7652,Z3713,Z3713⟩⟩,⟨⟨(R u18 Z985 18),Z5183,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2211,(R Z6022 u118 118),Z2211,Z2211⟩,⟨Z3099,(R Z6893 u70 70),Z3099,Z3099⟩,⟨Z3886,(R Z7852 u118 118),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4046,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5243 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2317,(R Z6088 u70 70),Z2317,Z2317⟩,⟨(R u63 Z3138 63),(R Z6973 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4546,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1469 u30 30),Z5600,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2509 49),(R Z6320 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R Z7147 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4776 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1800 100),Z5747,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2684,Z6600,Z2684,Z2684⟩,⟨Z3579,(R Z7422 u85 85),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5066 u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2084,(R Z5849 u106 106),Z2084,Z2084⟩,⟨Z2977,(R Z6777 u118 118),Z2977,Z2977⟩,⟨Z3759,Z7684,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4222 u84 84),Z35,Z35⟩,⟨(R u26 Z1291 26),(R (R Z5277 u38 38) u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2348,Z6122,Z2348,Z2348⟩,⟨Z3198,(R (R Z7030 u70 70) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z341 79),Z4640,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5638,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2537 113),Z6436,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R Z7294 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z619 15),Z4837,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1892 u38 38),(R (R Z5799 u38 38) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2775 u22 22),(R Z6667 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3633,(R Z7573 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5143,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2138,Z5869,Z2138,Z2138⟩,⟨(R u63 Z3019 63),Z6823,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3811,Z7767,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4350,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1364,(R (R Z5296 u84 84) u106 106),Z1364,Z1364⟩,⟨Z2378,Z6160,Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z7069 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4678,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1645 94),Z5693,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2575 113),(R Z6488 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3425,Z7337,Z3425,Z3425⟩⟩,⟨⟨(R Z692 u30 30),(R Z4870 u38 38),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1920,(R Z5816 u38 38),Z1920,Z1920⟩,⟨(R u127 Z2847 127),Z6699,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3686,(R Z7626 u108 108),Z3686,Z3686⟩⟩,⟨⟨Z960,Z5168,Z960,Z960⟩,⟨Z2154,Z5996,Z2154,Z2154⟩,⟨Z3079,(R (R Z6876 u108 108) u118 118),Z3079,Z3079⟩,⟨Z3868,(R (R Z7835 u108 108) u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z147,Z4462,Z147,Z147⟩,⟨(R u26 Z1396 26),Z5441,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6282,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7113 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4730,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1736 u36 36),Z5729,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6564 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,Z7376,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),(R Z4888 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2016,Z5832,Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R Z6733 u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3722,Z7659,Z3722,Z3722⟩⟩,⟨⟨(R (R Z1045 u17 17) u22 22),Z5187,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2237 u108 108),Z6028,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3110,(R Z6898 u70 70),Z3110,Z3110⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1241 26),(R Z5254 u84 84),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2326,(R (R Z6095 u70 70) u118 118),Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6978 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4596 u38 38) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u94 Z1480 94),Z5606,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2518 49),(R Z6340 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),Z7160,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4781 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u100 Z1848 100),Z5751,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2695 u84 84),Z6615,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3594,(R Z7431 u85 85),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z757 79),(R Z5070 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2104,Z5853,Z2104,Z2104⟩,⟨(R u26 Z2983 26),(R Z6790 u85 85),(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3765,Z7740,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4234 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1298 26),(R (R Z5282 u38 38) u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2354,Z6132,Z2354,Z2354⟩,⟨(R Z3203 u30 30),(R (R Z7036 u70 70) u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z349,(R Z4652 u106 106),Z349,Z349⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5654 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6444 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z7306 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z634 15),Z4844,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1899,(R Z5804 u38 38),Z1899,Z1899⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6675 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3641,Z7577,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5147,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2142,Z5938,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6827 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3823,(R Z7782 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4366,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R Z5300 u84 84),Z1371,Z1371⟩,⟨Z2388,Z6167,Z2388,Z2388⟩,⟨(R u63 Z3247 63),(R Z7081 u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6536,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7341 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z697 u30 30),(R Z4874 u38 38),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5820 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2855,Z6707,Z2855,Z2855⟩,⟨Z3692,Z7631,Z3692,Z3692⟩⟩,⟨⟨(R Z966 u84 84),(R Z5173 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2162,Z6008,Z2162,Z2162⟩,⟨Z3088,(R Z6881 u118 118),Z3088,Z3088⟩,⟨Z3876,(R Z7842 u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4488 u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1403,(R (R Z5474 u38 38) u106 106),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6287 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z7117,Z3264,Z3264⟩⟩,⟨⟨Z512,(R Z4759 u38 38),Z512,Z512⟩,⟨(R u100 Z1754 100),(R Z5734 u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2652,Z6571,Z2652,Z2652⟩,⟨Z3525,Z7387,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z739 15),Z4894,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2027 u104 104),Z5836,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),Z6740,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3729,Z7666,Z3729,Z3729⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5213 u38 38) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2243,(R Z6040 u70 70),Z2243,Z2243⟩,⟨Z3119,(R Z6920 u70 70),Z3119,Z3119⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4162 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1277,(R Z5260 u84 84),Z1277,Z1277⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R Z6995 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4608 u38 38),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5622 u38 38),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2527 113),(R Z6348 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,(R (R Z7165 u108 108) u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u76 Z608 76),(R Z4806 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5791 u38 38),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u49 Z2707 49),(R Z6623 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R Z7467 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z762 15),(R Z5120 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2125,Z5857,Z2125,Z2125⟩,⟨Z3002,Z6809,Z3002,Z3002⟩,⟨Z3787,Z7758,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4246 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5286 u84 84),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2361,Z6140,Z2361,Z2361⟩,⟨Z3215,Z7058,Z3215,Z3215⟩⟩,⟨⟨(R u40 Z366 40),(R Z4660 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5673 u38 38) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6460,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z7327 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z648 79),Z4853,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1906,(R Z5808 u38 38),Z1906,Z1906⟩,⟨(R u63 Z2815 63),(R (R Z6683 u108 108) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3647,Z7602,Z3647,Z3647⟩⟩,⟨⟨Z917,(R Z5160 u38 38),Z917,Z917⟩,⟨Z2146,Z5960,Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z6845,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3854,(R Z7794 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4438,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1382,(R Z5304 u84 84),Z1382,Z1382⟩,⟨(R Z2395 u106 106),Z6246,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3251 127),(R Z7102 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4698,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5721 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2619,(R Z6551 u108 108),Z2619,Z2619⟩,⟨Z3489,Z7358,Z3489,Z3489⟩⟩,⟨⟨(R u94 Z709 94),Z4879,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5824,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u40 Z2871 40),(R Z6712 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3699,Z7648,Z3699,Z3699⟩⟩,⟨⟨(R u18 Z973 18),(R Z5177 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2197,Z6016,Z2197,Z2197⟩,⟨Z3094,(R Z6888 u70 70),Z3094,Z3094⟩,⟨Z3881,(R Z7847 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,(R Z4520 u38 38),Z194,Z194⟩,⟨Z1412,(R Z5488 u106 106),Z1412,Z1412⟩,⟨(R u40 Z2465 40),Z6292,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3268 63),Z7134,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z536 u12 12),Z4764,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1786 u36 36),Z5738,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2669,(R Z6584 u108 108),Z2669,Z2669⟩,⟨Z3543,(R Z7391 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z744 79),Z4899,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z2039 40),(R Z5841 u106 106),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2956 113),(R Z6746 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3737,(R Z7676 u118 118),Z3737,Z3737⟩⟩,⟨⟨(R u88 Z1165 88),(R Z5217 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2263 u36 36),(R Z6063 u70 70),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3123 u108 108),(R Z6959 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4023 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4034,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5239 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2295,(R (R Z6083 u70 70) u108 108),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4538,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5493 u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2503 u108 108),(R Z6311 u85 85),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3273 63),Z7141,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4772 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1797 100),Z5744,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2678,(R Z6595 u118 118),Z2678,Z2678⟩,⟨Z3574,(R Z7397 u118 118),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z749 79),(R Z5061 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5846 u106 106),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2968,(R Z6774 u108 108),Z2968,Z2968⟩,⟨Z3749,(R Z7681 u108 108),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4206 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1286 u90 90),(R Z5265 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,Z6119,Z2344,Z2344⟩,⟨Z3182,(R (R Z7022 u70 70) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z331 79),Z4634,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1536 94),(R Z5634 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2532 113),Z6420,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,(R Z7170 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4834,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1871,(R (R Z5796 u38 38) u106 106),Z1871,Z1871⟩,⟨(R (R Z2750 u85 85) u118 118),Z6660,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3619,Z7568,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z788 79),Z5140,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2134 u106 106),Z5865,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6819,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3799,Z7763,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4334 u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1361,(R (R Z5293 u84 84) u106 106),Z1361,Z1361⟩,⟨(R Z2372 u38 38),Z6155,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3233 63),Z7065,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4671 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1629 u30 30),(R Z5689 u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6480,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3415,Z7333,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z660 79),Z4858,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1917,(R Z5813 u38 38),Z1917,Z1917⟩,⟨(R u127 Z2840 127),Z6692,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3665,Z7622,Z3665,Z3665⟩⟩,⟨⟨(R Z940 u17 17),(R Z5165 u106 106),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2151,Z5982,Z2151,Z2151⟩,⟨(R u127 Z3063 127),Z6870,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3863,Z7816,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4454,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1393,(R Z5310 u84 84),Z1393,Z1393⟩,⟨(R Z2400 u106 106),Z6272,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3256 127),Z7109,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4718,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5726,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),Z6560,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,Z7369,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z727 15),(R Z4885 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1983 40),Z5829,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2912,(R Z6728 u70 70),Z2912,Z2912⟩,⟨Z3716,(R Z7655 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u18 Z986 18),Z5184,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2212,(R Z6023 u118 118),Z2212,Z2212⟩,⟨Z3101,(R Z6895 u70 70),Z3101,Z3101⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4122 u84 84),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5244 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2318,(R Z6091 u70 70),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z6974 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4550,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1470 u30 30),(R Z5601 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2510 49),(R Z6328 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),Z7149,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4777 u84 84) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1808,Z5748,Z1808,Z1808⟩,⟨(R u100 Z2685 100),Z6608,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3589,(R Z7424 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z753 79),(R Z5067 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2089,(R Z5850 u106 106),Z2089,Z2089⟩,⟨(R u26 Z2978 26),Z6778,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3760,(R Z7685 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4226 u84 84) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1292 26),(R (R (R Z5278 u38 38) u84 84) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2349,Z6124,Z2349,Z2349⟩,⟨(R Z3199 u30 30),(R Z7033 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z343 79),Z4642,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5643,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2538 113),Z6439,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R Z7295 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z621 15),Z4838,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1893 u38 38),(R (R Z5800 u38 38) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6668 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3635,Z7574,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z793 79),Z5144,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2139,Z5870,Z2139,Z2139⟩,⟨(R u63 Z3023 63),(R Z6824 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3813,(R Z7768 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4354,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1366,(R (R Z5297 u84 84) u106 106),Z1366,Z1366⟩,⟨Z2382,(R Z6162 u118 118),Z2382,Z2382⟩,⟨(R u63 Z3239 63),(R Z7070 u85 85),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z429,Z4680,Z429,Z429⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5694,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6491,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3451,(R Z7338 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z694 u30 30),(R Z4871 u38 38),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1922,(R Z5817 u106 106),Z1922,Z1922⟩,⟨(R u127 Z2849 127),Z6700,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3689,Z7627,Z3689,Z3689⟩⟩,⟨⟨Z961,Z5169,Z961,Z961⟩,⟨Z2155,Z5999,Z2155,Z2155⟩,⟨Z3085,(R Z6877 u108 108),Z3085,Z3085⟩,⟨Z3873,(R Z7836 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4466,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u26 Z1398 26),(R Z5457 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6283,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7114,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4732,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1737 u38 38),Z5730,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2636 113),Z6566,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3519,Z7384,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z734 15),Z4890,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2022,Z5833,Z2022,Z2022⟩,⟨(R u113 Z2940 113),Z6735,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3725,(R Z7662 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z5188,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2238 u108 108),(R Z6030 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,(R (R Z6899 u70 70) u118 118),Z3112,Z3112⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1242 26),(R Z5255 u84 84),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2327,(R Z6098 u70 70),Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z6979 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4600 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 Z1483 94),(R Z5617 u38 38),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6344 u85 85) u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3298 127),Z7162,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4782 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u100 Z1854 100),Z5752,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2700,Z6616,Z2700,Z2700⟩,⟨Z3595,(R (R Z7432 u85 85) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z758,(R Z5071 u84 84),Z758,Z758⟩,⟨Z2107,Z5854,Z2107,Z2107⟩,⟨(R u26 Z2984 26),(R Z6792 u85 85),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3769,(R Z7754 u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4238 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z5283 u38 38) u84 84),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2355,Z6135,Z2355,Z2355⟩,⟨Z3209,(R Z7053 u85 85),Z3209,Z3209⟩⟩,⟨⟨Z353,(R Z4654 u106 106),Z353,Z353⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5658,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6448,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7320,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z645 79),(R Z4850 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1900,(R Z5805 u38 38),Z1900,Z1900⟩,⟨Z2806,(R Z6676 u108 108),Z2806,Z2806⟩,⟨Z3642,Z7594,Z3642,Z3642⟩⟩,⟨⟨(R u26 (R u18 Z878 18) 26),(R Z5157 u38 38),(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨Z2143,(R Z5947 u118 118),Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6828,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3829,Z7786,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1375,(R Z5301 u84 84),Z1375,Z1375⟩,⟨Z2389,Z6168,Z2389,Z2389⟩,⟨(R u127 Z3248 127),Z7095,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4690,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5717 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),Z6540,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3460,Z7342,Z3460,Z3460⟩⟩,⟨⟨(R u94 Z703 94),(R Z4875 u38 38),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5821 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2859,Z6708,Z2859,Z2859⟩,⟨Z3694,(R Z7632 u118 118),Z3694,Z3694⟩⟩,⟨⟨(R Z967 u84 84),(R Z5174 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2189,(R Z6011 u108 108),Z2189,Z2189⟩,⟨Z3091,Z6882,Z3091,Z3091⟩,⟨Z3878,(R Z7843 u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4494,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u26 Z1405 26),(R Z5477 u38 38),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6288 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z7131,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4760,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1763 u106 106),(R Z5735 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2654,Z6572,Z2654,Z2654⟩,⟨Z3536,(R Z7388 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z741 15),Z4895,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2028 u104 104),(R Z5838 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6743 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3730,(R Z7673 u108 108),Z3730,Z3730⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5214 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2245,(R Z6050 u70 70),Z2245,Z2245⟩,⟨(R Z3120 u108 108),(R Z6924 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4014 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4164 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1280,(R (R Z5261 u84 84) u106 106),Z1280,Z1280⟩,⟨Z2338,Z6108,Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R Z6996 u70 70) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z300,(R Z4610 u38 38),Z300,Z300⟩,⟨(R u94 Z1529 94),(R Z5623 u38 38),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2528 113),Z6404,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z7166 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z612 76),Z4826,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5792 u38 38),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2718 49),Z6627,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3615,(R (R Z7482 u85 85) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z766 15),Z5123,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2128,Z5858,Z2128,Z2128⟩,⟨(R Z3012 u106 106),(R Z6813 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3791,(R Z7759 u108 108),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4250 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,(R Z5288 u84 84),Z1341,Z1341⟩,⟨Z2364,Z6147,Z2364,Z2364⟩,⟨(R u94 Z3216 94),Z7060,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4662 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5676 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6464,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,Z7328,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z656 79),Z4854,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1907,(R Z5809 u38 38),Z1907,Z1907⟩,⟨(R u63 Z2824 63),(R (R Z6684 u108 108) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3649,Z7604,Z3649,Z3649⟩⟩,⟨⟨Z922,(R Z5161 u38 38),Z922,Z922⟩,⟨Z2147,Z5966,Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z6846 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3858,Z7795,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4442 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,(R Z5305 u84 84),Z1388,Z1388⟩,⟨(R Z2396 u106 106),Z6248,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3252 127),Z7104,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4704,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5722 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6552 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3491,Z7359,Z3491,Z3491⟩⟩,⟨⟨(R u94 Z713 94),Z4881,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5825,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R Z2881 u24 24),(R Z6713 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3703,Z7649,Z3703,Z3703⟩⟩,⟨⟨(R u18 Z974 18),Z5179,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2203,Z6018,Z2203,Z2203⟩,⟨Z3095,(R Z6889 u70 70),Z3095,Z3095⟩,⟨Z3882,(R (R Z7848 u108 108) u118 118),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4522,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u76 Z1426 76),(R Z5489 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u40 Z2471 40),(R Z6298 u85 85),(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u63 Z3269 63),(R Z7135 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4765,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1787 u36 36),Z5739,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),Z6587,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3563,Z7392,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z745 79),Z4900,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z2040 40),(R Z5842 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),Z6747,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3739,Z7677,Z3739,Z3739⟩⟩,⟨⟨Z1174,(R Z5218 u84 84),Z1174,Z1174⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6064 u70 70),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3124,(R Z6961 u70 70),Z3124,Z3124⟩,(R Z4024 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4038,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5240 u84 84) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2300,(R (R Z6084 u70 70) u108 108),Z2300,Z2300⟩,⟨(R u63 Z3136 63),(R Z6970 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z218,Z4542,Z218,Z218⟩,⟨Z1447,Z5499,Z1447,Z1447⟩,⟨(R Z2504 u104 104),(R Z6312 u85 85),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3274 63),Z7142,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4773 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1798 100),Z5745,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2679 100),(R Z6596 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3575,(R Z7411 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),(R Z5062 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5847 u106 106),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u26 Z2969 26),Z6775,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3756,Z7682,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4210 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1287,(R Z5266 u84 84),Z1287,Z1287⟩,⟨Z2345,Z6120,Z2345,Z2345⟩,⟨Z3188,(R Z7026 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z335 79),Z4636,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5635 u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2533 113),Z6428,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z7171,Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4835,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1885,(R (R Z5797 u38 38) u106 106),Z1885,Z1885⟩,⟨Z2755,Z6663,Z2755,Z2755⟩,⟨Z3620,Z7569,Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5141 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2135,Z5867,Z2135,Z2135⟩,⟨(R (R Z3017 u90 90) u106 106),Z6820,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3800,Z7765,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z88,(R Z4342 u106 106),Z88,Z88⟩,⟨Z1362,(R (R Z5294 u84 84) u106 106),Z1362,Z1362⟩,⟨Z2376,Z6156,Z2376,Z2376⟩,⟨(R u63 Z3235 63),(R Z7066 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4672 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5690 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2569 113),Z6484,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,Z7334,Z3417,Z3417⟩⟩,⟨⟨Z671,(R Z4868 u38 38),Z671,Z671⟩,⟨Z1918,(R Z5814 u38 38),Z1918,Z1918⟩,⟨(R u127 Z2841 127),(R Z6695 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3668,(R Z7623 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R Z941 u17 17),Z5166,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2152,Z5991,Z2152,Z2152⟩,⟨Z3068,Z6873,Z3068,Z3068⟩,⟨Z3864,(R Z7817 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z139,Z4456,Z139,Z139⟩,⟨Z1394,(R Z5311 u84 84),Z1394,Z1394⟩,⟨Z2401,(R Z6276 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7110,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4720,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5727,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R Z6562 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3508,Z7374,Z3508,Z3508⟩⟩,⟨⟨(R u15 Z730 15),(R Z4886 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2003,Z5830,Z2003,Z2003⟩,⟨(R u49 Z2920 49),(R Z6730 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3718,Z7657,Z3718,Z3718⟩⟩,⟨⟨(R Z995 u24 24),Z5185,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2229,(R Z6024 u118 118),Z2229,Z2229⟩,⟨Z3106,(R (R Z6896 u70 70) u108 108),Z3106,Z3106⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,(R Z5245 u84 84),Z1235,Z1235⟩,⟨Z2319,(R Z6092 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6976 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z249,(R Z4590 u38 38),Z249,Z249⟩,⟨(R Z1471 u30 30),Z5604,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2514 49),(R Z6336 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7158 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4778 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1817,Z5749,Z1817,Z1817⟩,⟨(R u100 Z2687 100),(R Z6611 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3591,(R Z7426 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z754 79),(R Z5068 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2095,(R Z5851 u106 106),Z2095,Z2095⟩,⟨(R u26 Z2980 26),(R Z6781 u85 85),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3762,Z7686,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4230 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5279 u38 38) u84 84),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2351,Z6130,Z2351,Z2351⟩,⟨(R Z3200 u30 30),(R (R Z7034 u70 70) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z344 79),Z4646,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5648,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z6440,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R Z7299 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z622 15),(R Z4840 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1894 u38 38),(R (R Z5801 u38 38) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6671,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3637,Z7575,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z794 79),Z5145,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2140,Z5871,Z2140,Z2140⟩,⟨(R u63 Z3024 63),Z6825,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3816,Z7773,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4358,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1369,(R Z5298 u84 84),Z1369,Z1369⟩,⟨Z2383,(R Z6163 u118 118),Z2383,Z2383⟩,⟨(R u63 Z3242 63),(R (R Z7077 u85 85) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5698,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2594,Z6492,Z2594,Z2594⟩,⟨Z3452,Z7339,Z3452,Z3452⟩⟩,⟨⟨(R Z695 u30 30),(R Z4872 u38 38),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1923,(R Z5818 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6703 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3690,Z7629,Z3690,Z3690⟩⟩,⟨⟨(R Z964 u84 84),Z5170,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2156,Z6000,Z2156,Z2156⟩,⟨Z3086,Z6878,Z3086,Z3086⟩,⟨Z3874,Z7839,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4470,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1399,Z5460,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6284,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7115,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4751 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u100 Z1750 100),Z5731,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2645,Z6567,Z2645,Z2645⟩,⟨Z3521,Z7385,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z735 15),Z4891,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2024 u104 104),Z5834,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),Z6736,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3726,Z7664,Z3726,Z3726⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z5189,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2240 u108 108),(R Z6031 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,(R Z6900 u70 70),Z3115,Z3115⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4156 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1273,(R Z5256 u84 84),Z1273,Z1273⟩,⟨Z2328,(R Z6099 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4606 u38 38),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1492,(R (R Z5618 u38 38) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z6346 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),(R Z7163 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4783 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u100 Z1860 100),(R (R Z5789 u38 38) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2701 49),Z6619,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3596,(R Z7433 u85 85),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z760 15),(R Z5072 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2121,Z5855,Z2121,Z2121⟩,⟨Z2986,Z6806,Z2986,Z2986⟩,⟨Z3773,Z7755,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4240 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5284 u38 38) u84 84),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2358,Z6136,Z2358,Z2358⟩,⟨(R u94 Z3210 94),Z7055,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4656 u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5659,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),Z6454,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3365,Z7322,Z3365,Z3365⟩⟩,⟨⟨(R u79 Z646 79),Z4851,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1901,(R Z5806 u38 38),Z1901,Z1901⟩,⟨(R u63 Z2811 63),(R Z6679 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3644,(R Z7595 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u26 (R u18 Z879 18) 26),(R (R Z5158 u38 38) u106 106),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z2144,Z5951,Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6842,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3830,(R Z7790 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4426,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1376,(R Z5302 u84 84),Z1376,Z1376⟩,⟨Z2390,Z6242,Z2390,Z2390⟩,⟨(R u127 Z3249 127),Z7097,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4694,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5718 u38 38) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),Z6547,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,Z7356,Z3465,Z3465⟩⟩,⟨⟨Z704,(R Z4876 u106 106),Z704,Z704⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5822 u106 106),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2860,(R Z6710 u118 118),Z2860,Z2860⟩,⟨Z3696,Z7646,Z3696,Z3696⟩⟩,⟨⟨Z969,(R Z5175 u106 106),Z969,Z969⟩,⟨Z2191,(R Z6012 u108 108),Z2191,Z2191⟩,⟨Z3092,(R Z6883 u118 118),Z3092,Z3092⟩,⟨Z3879,(R Z7845 u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4498,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u26 Z1407 26),(R Z5478 u38 38),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6290,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7132 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4761 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1765,(R Z5736 u106 106),Z1765,Z1765⟩,⟨Z2665,Z6580,Z2665,Z2665⟩,⟨Z3539,(R Z7389 u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z742 79),Z4896,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2029,(R Z5839 u106 106),Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6744,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3733,Z7674,Z3733,Z3733⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z5215 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2248,(R Z6052 u70 70),Z2248,Z2248⟩,⟨(R Z3121 u108 108),(R Z6929 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4176,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1282 u90 90),(R Z5262 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,(R Z6110 u85 85),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z6997 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4622 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1530 94),(R Z5624 u38 38),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2529 113),Z6410,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z7167,Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4827,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5793 u38 38),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2719 49),Z6628,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R Z7485 u85 85),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z767 15),(R Z5131 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),Z5859,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3013 u90 90),Z6814,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3793,(R Z7760 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4318,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1344,(R Z5289 u84 84),Z1344,Z1344⟩,⟨Z2367,Z6148,Z2367,Z2367⟩,⟨(R u94 Z3219 94),Z7062,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4664 u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1606,Z5682,Z1606,Z1606⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6472,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3380,Z7329,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z657 79),Z4855,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1911,(R Z5810 u38 38),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6687 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3651,Z7609,Z3651,Z3651⟩⟩,⟨⟨Z923,(R Z5162 u38 38),Z923,Z923⟩,⟨Z2148,Z5968,Z2148,Z2148⟩,⟨(R u127 Z3057 127),Z6847,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3859,(R Z7796 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4444 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,(R Z5307 u84 84),Z1389,Z1389⟩,⟨(R Z2397 u106 106),Z6256,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7105 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4710,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5723 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6555,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z7361,Z3495,Z3495⟩⟩,⟨⟨(R u94 Z716 94),Z4882,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨(R u88 Z2892 88),(R Z6715 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3708,(R Z7650 u118 118),Z3708,Z3708⟩⟩,⟨⟨Z980,Z5180,Z980,Z980⟩,⟨Z2205,Z6019,Z2205,Z2205⟩,⟨Z3096,(R Z6891 u70 70),Z3096,Z3096⟩,⟨Z3883,Z7850,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4524,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1427,(R Z5490 u106 106),Z1427,Z1427⟩,⟨Z2477,(R Z6302 u85 85),Z2477,Z2477⟩,⟨(R u63 Z3270 63),Z7136,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4766,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1788 u36 36),Z5740,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),Z6588,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3564,Z7394,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z746 79),Z4901,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z2050 40),(R Z5843 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2961,(R Z6764 u85 85),Z2961,Z2961⟩,⟨Z3741,(R Z7678 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R Z1181 u85 85),(R Z5221 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6068 u70 70),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3125 63),(R (R Z6966 u70 70) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4042,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5241 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2316,(R Z6087 u70 70),Z2316,Z2316⟩,⟨(R u63 Z3137 63),(R Z6972 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4544,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1468 u30 30),(R Z5599 u38 38),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6316 u85 85),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3291 127),Z7144,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4775 u38 38) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1799 100),Z5746,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2681 100),Z6599,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3578,(R Z7420 u85 85),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5064 u38 38) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2083,(R Z5848 u106 106),Z2083,Z2083⟩,⟨(R u26 Z2972 26),Z6776,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3758,(R Z7683 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4218 u38 38) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5267 u84 84),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2347,Z6121,Z2347,Z2347⟩,⟨Z3194,(R (R Z7028 u70 70) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),Z4638,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5637 u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2534 113),(R Z6432 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z7172 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z618,Z4836,Z618,Z618⟩,⟨Z1886,(R (R Z5798 u38 38) u106 106),Z1886,Z1886⟩,⟨(R Z2774 u38 38),Z6664,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3632,Z7572,Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5142,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2137,Z5868,Z2137,Z2137⟩,⟨Z3018,Z6821,Z3018,Z3018⟩,⟨Z3810,(R Z7766 u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4346,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1363,(R (R Z5295 u84 84) u106 106),Z1363,Z1363⟩,⟨Z2377,Z6159,Z2377,Z2377⟩,⟨(R u63 Z3237 63),Z7067,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4676,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5692 u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2570 113),(R Z6486 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,Z7335,Z3420,Z3420⟩⟩,⟨⟨Z689,(R (R Z4869 u38 38) u106 106),Z689,Z689⟩,⟨Z1919,(R Z5815 u38 38),Z1919,Z1919⟩,⟨(R u127 Z2846 127),(R Z6696 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,(R Z7624 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R Z943 u17 17),Z5167,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2153,Z5992,Z2153,Z2153⟩,⟨Z3071,(R Z6875 u108 108),Z3071,Z3071⟩,⟨Z3866,(R Z7833 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,Z4458,Z141,Z141⟩,⟨(R u26 Z1395 26),(R Z5312 u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6280,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z7112,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u26 Z479 26),Z4726,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5728,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z6563 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,(R Z7375 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z731 15),(R Z4887 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2015,Z5831,Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z6732,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3719,(R Z7658 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R (R Z1044 u17 17) u22 22),Z5186,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2236 u108 108),Z6027,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3108,(R Z6897 u70 70),Z3108,Z3108⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4138,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1236 26),(R Z5252 u84 84),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2321,(R (R Z6094 u70 70) u118 118),Z2321,Z2321⟩,⟨(R u127 Z3152 127),(R (R Z6977 u70 70) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z258,(R (R Z4594 u38 38) u106 106),Z258,Z258⟩,⟨(R u94 Z1479 94),Z5605,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2515 49),(R Z6339 u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),Z7159,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4780 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u100 Z1847 100),Z5750,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2690 100),(R Z6612 u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3593,(R (R Z7429 u85 85) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z755 79),(R Z5069 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2096,(R Z5852 u106 106),Z2096,Z2096⟩,⟨(R u26 Z2981 26),(R Z6783 u85 85),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3763,(R Z7687 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4232 u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5281 u38 38) u84 84),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2352,Z6131,Z2352,Z2352⟩,⟨(R Z3201 u30 30),(R Z7035 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4650 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5650,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z6443 u118 118),Z2541,Z2541⟩,⟨Z3353,(R Z7304 u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z630 15),(R Z4842 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1896 u38 38),(R Z5803 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6672,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3639,(R Z7576 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5146,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2141,Z5883,Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z6826,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3817,Z7775,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4362,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1370,(R Z5299 u84 84),Z1370,Z1370⟩,⟨Z2384,(R Z6164 u118 118),Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R Z7079 u85 85),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4686,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 Z1650 88),Z5699,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2597 49),Z6535,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7340,Z3456,Z3456⟩⟩,⟨⟨(R Z696 u30 30),(R Z4873 u38 38),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1955,(R Z5819 u106 106),Z1955,Z1955⟩,⟨(R u127 Z2852 127),(R Z6704 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3691,(R Z7630 u118 118),Z3691,Z3691⟩⟩,⟨⟨(R Z965 u84 84),(R Z5172 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2159,Z6007,Z2159,Z2159⟩,⟨Z3087,Z6880,Z3087,Z3087⟩,⟨Z3875,Z7841,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4486 u106 106),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1401,(R Z5473 u38 38),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7116 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4757,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u100 Z1751 100),(R Z5733 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2647,Z6568,Z2647,Z2647⟩,⟨Z3524,(R Z7386 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z737 15),Z4892,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2025 u104 104),Z5835,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),Z6738,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3727,(R Z7665 u118 118),Z3727,Z3727⟩⟩,⟨⟨Z1129,Z5192,Z1129,Z1129⟩,⟨Z2241,(R Z6032 u70 70),Z2241,Z2241⟩,⟨(R Z3118 u108 108),(R Z6919 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1274,(R (R Z5259 u38 38) u84 84),Z1274,Z1274⟩,⟨Z2329,(R Z6100 u70 70),Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z6981 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4607 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1499 u85 85),(R Z5621 u38 38),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2526 113),(R Z6347 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),(R Z7164 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4804 u38 38),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5790 u38 38),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u49 Z2706 49),Z6620,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R Z7452 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z761 15),(R Z5095 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2122,Z5856,Z2122,Z2122⟩,⟨Z2992,Z6808,Z2992,Z2992⟩,⟨Z3774,(R Z7757 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4242 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5285 u84 84) u106 106),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2360,Z6139,Z2360,Z2360⟩,⟨(R u94 Z3213 94),Z7056,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z364,(R Z4658 u106 106),Z364,Z364⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5660,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6455,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z647 79),(R Z4852 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1905,(R Z5807 u38 38),Z1905,Z1905⟩,⟨(R u63 Z2814 63),(R Z6680 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3645,Z7596,Z3645,Z3645⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5159 u38 38),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2145,Z5959,Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R Z6843 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3847,Z7793,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4434 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1381,(R Z5303 u84 84),Z1381,Z1381⟩,⟨Z2394,Z6244,Z2394,Z2394⟩,⟨(R u127 Z3250 127),Z7098,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5719 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6548,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z7357 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u94 Z707 94),Z4877,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5823,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u40 Z2862 40),(R Z6711 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3697,(R Z7647 u108 108),Z3697,Z3697⟩⟩,⟨⟨(R u18 Z972 18),(R Z5176 u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2193,Z6015,Z2193,Z2193⟩,⟨Z3093,(R Z6885 u70 70),Z3093,Z3093⟩,⟨Z3880,(R (R Z7846 u108 108) u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4502,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u26 Z1409 26),(R Z5481 u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2454,Z6291,Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z7133,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4763,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1783,(R Z5737 u106 106),Z1783,Z1783⟩,⟨(R Z2668 u36 36),(R Z6583 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3540,(R (R Z7390 u108 108) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z743 79),Z4897,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z2038 40),(R Z5840 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2955 113),Z6745,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3735,Z7675,Z3735,Z3735⟩⟩,⟨⟨(R u88 Z1162 88),(R Z5216 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2254,(R Z6062 u70 70),Z2254,Z2254⟩,⟨(R Z3122 u108 108),(R Z6931 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4178,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1283 u90 90),(R Z5263 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,(R Z6111 u85 85),Z2342,Z2342⟩,⟨Z3175,(R Z7000 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z320 15),Z4628,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5630,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2530 113),Z6412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7168 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4829 u38 38),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5794 u38 38),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u113 Z2738 113),(R Z6655 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R Z7487 u85 85),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z768 15),Z5134,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2131 u106 106),Z5863,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6816 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3794,(R (R Z7761 u108 108) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4322,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1345,(R Z5290 u84 84),Z1345,Z1345⟩,⟨(R Z2369 u38 38),(R Z6151 u108 108),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3222 94),(R Z7063 u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z406,(R Z4666 u106 106),Z406,Z406⟩,⟨(R (R Z1627 u24 24) u30 30),Z5683,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),(R Z6474 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z7330 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),Z4856,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1912,(R Z5811 u38 38),Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R Z6688 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3661,(R Z7610 u118 118),Z3661,Z3661⟩⟩,⟨⟨Z924,(R Z5163 u38 38),Z924,Z924⟩,⟨Z2149,(R Z5972 u85 85),Z2149,Z2149⟩,⟨(R u127 Z3061 127),Z6855,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3860,Z7807,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4448,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,(R Z5308 u84 84),Z1390,Z1390⟩,⟨Z2398,Z6260,Z2398,Z2398⟩,⟨(R u127 Z3254 127),Z7106,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z455,Z4714,Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5724 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6556,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,Z7367,Z3496,Z3496⟩⟩,⟨⟨(R Z719 u70 70),(R Z4883 u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u40 Z1978 40),Z5827,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u88 Z2903 88),(R Z6719 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3710,Z7651,Z3710,Z3710⟩⟩,⟨⟨(R u18 Z984 18),Z5181,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2210,Z6020,Z2210,Z2210⟩,⟨Z3097,(R Z6892 u70 70),Z3097,Z3097⟩,⟨Z3885,(R Z7851 u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4526 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u76 Z1430 76),(R Z5491 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6304 u85 85),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3271 63),Z7139,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4769 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1789 u36 36),Z5742,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),Z6591,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3566,(R Z7395 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z747 79),Z4902,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5844 u106 106),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z2965,Z6767,Z2965,Z2965⟩,⟨Z3746,(R Z7679 u108 108),Z3746,Z3746⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5236 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6079 u70 70),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3126 63),(R Z6967 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32944 ok32944)
