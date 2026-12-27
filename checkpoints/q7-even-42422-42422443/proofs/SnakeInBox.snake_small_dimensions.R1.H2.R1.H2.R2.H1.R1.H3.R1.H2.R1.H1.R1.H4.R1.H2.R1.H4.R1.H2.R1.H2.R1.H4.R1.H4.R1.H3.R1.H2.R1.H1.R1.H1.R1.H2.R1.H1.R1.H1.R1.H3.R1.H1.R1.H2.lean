import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 945847186716229670) (lf 57349)) (node (lf 8486285992611741450374) (lf 864770297587728400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276495052932) (lf 837769591349788726) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 74770012012552) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3408255) (lf 7305757431078695960632) (lf 1812045835)) (node (lf 1433647) (lf 954855485616750616) (lf 1433647) (lf 1433647)) (node (lf 1513271052884099148) (lf 119860995244116) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 112434676557187076642734132) (lf 81366276538380) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013756563) (lf 13087653934) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 85767007666204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211594469526) (lf 105014769303564) (lf 118211594469526) (lf 118211594469526)) (node (lf 114852565098911132447113276) (lf 107759387836428) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914654638229) (lf 1117009268907638868) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 954858784151732270) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 909832139498405930) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 990873289130475540) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3293523) (lf 7305739408983605051434) (lf 1597579)) (node (lf 57727649128485) (lf 837748700628860944) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033081294923) (lf 9298239977124063477814) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 9002677715489687502856) (lf 7584211023) (lf 7584211023))) (node (node (lf 5167620109) (lf 927848735286345744) (lf 909830486070214716) (lf 5167620109)) (node (lf 35737416622097) (lf 12214255640) (lf 35737416622097) (lf 35737416622097)) (node (lf 120410819158163) (lf 981897974504865868) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 107756703219724) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 119859854393396) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813337) (lf 131951865233436) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139091) (lf 747678908379611156) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 747678904554389524) (lf 1007711) (lf 1007711))) (node (node (lf 778255) (lf 79168327057424) (lf 778255) (lf 778255)) (node (lf 139101174472891) (lf 116559910174766) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258149) (lf 127550328922160) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 93465736462372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 1044936275599491120) (lf 13221568645)) (node (lf 1044936279962468488) (lf 138548129792016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336231399437) (lf 131954281152576) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722499121) (lf 6936723444023752441864) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9346855575561) (lf 1597464) (lf 945866979670638666) (lf 9346855575561)) (node (lf 63225878470707) (lf 14362001432) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158341) (lf 8043744299713359953998) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121032761) (lf 1098971775351734284) (lf 8121032761) (lf 8121032761))) (node (node (lf 1677910025) (lf 1080971125838446656) (lf 1677910025) (lf 1677910025)) (node (lf 66524279021593) (lf 7084333443002902364200) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 105014500835364) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 765693307761541140) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346525) (lf 7084252365015470014480) (lf 4362346525) (lf 4362346525)) (node (lf 1564847) (lf 12214255668) (lf 1564847) (lf 1564847)) (node (lf 108203214782563847118569510) (lf 945863680263340100) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391797) (lf 945853783786012708) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3277173) (lf 1098993765584617520) (lf 1122313)) (node (lf 7315267627) (lf 9298140877041540218896) (lf 7315267627) (lf 7315267627)) (node (lf 114912858300615) (lf 9150666030031676768320) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662515) (lf 74774038839304) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155233928) (lf 107212853313564) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987412501) (lf 1135039055815114776) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 74773166325768) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599019) (lf 882806686598234124) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 16644595832) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 11274911784) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 115455096930340) (lf 778331) (lf 778331)) (node (lf 3391755) (lf 6936804515414115024916) (lf 3391755) (lf 3391755))) (node (node (lf 1466531) (lf 9150341744470226436112) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 16107044916) (lf 614467) (lf 614467)) (node (lf 13282196226605860028456) (lf 111063493083210) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506497) (lf 111057922768932) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3408207) (lf 6936804525309719674918) (lf 286739)) (node (lf 26940786663461) (lf 954842291477315600) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736550504854511682) (lf 9150449851752004452406) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 909801896485683208) (lf 16846250155) (lf 16846250155))) (node (node (lf 80396297311661228071944203) (lf 878287698908119056) (lf 7453367412465659838520) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 864786790262095896) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595473) (lf 119861129461846) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104933028069) (lf 891794094777597964) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 981891932828155950) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 7822239228152575868956) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885333) (lf 107764957872140) (lf 8120885333) (lf 8120885333)) (node (lf 139105067049149) (lf 1098987168514752524) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990879889489084564) (lf 1117010368419266646) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570860061) (lf 8855256906177794457646) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 93465736896554) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 765703198936973348) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3277145) (lf 891806191956049962) (lf 1089541)) (node (lf 31339370061833) (lf 7822284257551779889168) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 116560715481146) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 801715503818375176) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 981891930814890000) (lf 8117477227315245695044) (lf 5301723147)) (node (lf 3288670225) (lf 1116992771199516696) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056162730178) (lf 1080980466318344268) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 115454224138252) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 878307492667850806) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023607) (lf 963856087936237596) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139035) (lf 801722103908155412) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056439) (lf 909808493555646484) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 9663873040) (lf 1319055) (lf 1319055)) (node (lf 138551351550138) (lf 136351119769646) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852564549) (lf 134153237332016) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 107756703318052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 891820483057057840) (lf 2617319431)) (node (lf 32438747488267) (lf 1116971880478769168) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928820162629) (lf 954868679756578880) (lf 59928820162629) (lf 59928820162629)) (node (lf 111225898279995991730552880) (lf 7231889363602151653384) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 26939175837705) (lf 116561319460888) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 16912449560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852499029) (lf 9150666041026793046100) (lf 7852499029) (lf 7852499029)) (node (lf 136905775456441) (lf 107756703318028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214797321) (lf 1335372) (lf 2214797321) (lf 2214797321)) (node (lf 136902151184553) (lf 11274715176) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718491165) (lf 6375735332) (lf 68725718491165) (lf 68725718491165)) (node (lf 3219847) (lf 882786895388868628) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 7822122127965194256400) (lf 10805813393) (lf 10805813393)) (node (lf 96718788228421268288241712) (lf 12482723892) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638257831) (lf 107764958199876) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 945857082320945188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 1099005860212703280) (lf 9739988966106397196292)) (node (lf 7315365931) (lf 756690501989793816) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717255) (lf 14227767372) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 7231952413996934955016) (lf 16846315699) (lf 16846315699))) (node (node (lf 114359947894920) (lf 1134996726765027356) (lf 114359947894920) (lf 114359947894920)) (node (lf 64325255864341) (lf 92369446043676) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 882810539452432392) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 1044936275599491084) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 116561319460940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 119858042454056) (lf 102816351084699) (lf 102816351084699)) (node (lf 1802448) (lf 127550328922148) (lf 1802448) (lf 1802448)) (node (lf 3408145) (lf 846758101054357524) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 6862972500923845558288) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 117653516156980) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 1044950569250971730) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195205) (lf 1098992666072973348) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1098969576329019430) (lf 1204357)) (node (lf 31339370061863) (lf 7084369458605781860368) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217821735768159698950) (lf 136351656640566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722712141) (lf 1098953083653816328) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624369291) (lf 878297594512916496) (lf 1044936275868319800) (lf 13624369291)) (node (lf 855780147877691534) (lf 100059182432280) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020456222141603906) (lf 131956025983066) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513108) (lf 81371108376588) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46732801187861) (lf 1135014320159031342) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 7822284264148849655836) (lf 135801968418967) (lf 135801968418967)) (node (lf 189124053745748) (lf 111057050353676) (lf 189124053745748) (lf 189124053745748)) (node (lf 139104999932092) (lf 111057922768908) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 270363) (lf 1135026965952036954) (lf 270363) (lf 270363)) (node (lf 4362575901) (lf 105564793733166) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 105015708942384) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 882796790993436708) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 1044928579286925354) (lf 4630585349)) (node (lf 89464347826477860678582280) (lf 9298023783451228373008) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 981897982089117834) (lf 1116994970222952506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 891787497707962376) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 1135014318145765392) (lf 8117513256112264724548) (lf 9731956871)) (node (lf 7583703057) (lf 12885426200) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056095482002) (lf 1080981565829988428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 134148203511820) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 981891933365026870) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542169) (lf 8855364982673246896156) (lf 35737953542169) (lf 35737953542169)) (node (lf 990912328639266970) (lf 909808494965243924) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023615) (lf 81371108507668) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 981863889643962384) (lf 1564827) (lf 1564827)) (node (lf 138551351550108) (lf 8855392014166615818286) (lf 138551351550108) (lf 138551351550108)) (node (lf 15638241477) (lf 945860937054306354) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 115454224236580) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 1044942872669356080) (lf 10134560903)) (node (lf 129205167022219) (lf 9298086833846011674640) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928820162573) (lf 7822347334334842257472) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175186128) (lf 828737101985349640) (lf 16175186128) (lf 16175186128))) (node (node (lf 82208726765350394861289480) (lf 131954482479128) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1089971177395601554) (lf 131948912148504) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852433429) (lf 9298239996915272777818) (lf 7852433429) (lf 7852433429)) (node (lf 136905708437688) (lf 115454224236556) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3959660571) (lf 14227767331) (lf 3959660571) (lf 3959660571)) (node (lf 136352328261800) (lf 7822239234749645635624) (lf 136352328261800) (lf 136352328261800)) (node (lf 16980353243) (lf 107764957872164) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 990873288056373268) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 9297861653864642740240) (lf 1319057) (lf 1319057)) (node (lf 106115557171361) (lf 954868679756480564) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 990900776048754758) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 1044938474622779428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454789) (lf 3375485) (lf 7453313365971596410930) (lf 92918464454789)) (node (lf 7315267621) (lf 954848888546885656) (lf 7315267621) (lf 7315267621)) (node (lf 1071971074416656526) (lf 16643981388) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 66528306159669) (lf 846751503984590856) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5570453523) (lf 1080971124227833896) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 7084333436405832597532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 1044940126038065160) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298289549712696230074) (lf 909830483788398604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85835946946058649289785356) (lf 138551552344140) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 954855485617045544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 134148203995172) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 882786898073387028) (lf 3522833) (lf 3522833))) (node (node (lf 88859811120682653817520134) (lf 7600842263873569800208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953868503918561476612) (lf 1080977167783411764) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1117024664621465828) (lf 127556167499880) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3342661) (lf 127550597431332) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 1098971775351783466) (lf 1204359)) (node (lf 57728185999399) (lf 8855256889685120040976) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035941177349128326) (lf 7822347328837284118582) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8389533805) (lf 6936642379230459625480) (lf 8389533805) (lf 8389533805))) (node (node (lf 42333143932939) (lf 878307490117713936) (lf 7748515319844572790844) (lf 42333143932939)) (node (lf 3288719401) (lf 116553870114840) (lf 3288719401) (lf 3288719401)) (node (lf 102158438020456222074355730) (lf 138554572243056) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980628) (lf 3221520396) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83418980840616371454885892) (lf 13086851124) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 113260167282716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104575551798932480008470554) (lf 12818677772) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 1098993765584617484) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 1135043458626453624) (lf 221207) (lf 221207)) (node (lf 8389107765) (lf 8855301942174068244526) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 114355585286192) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 828755793682972708) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 97863783039024) (lf 2483200005)) (node (lf 128105521160329) (lf 117657408552976) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162635) (lf 113262583201856) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855513644349823500462) (lf 74774038741000) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 107214597963800) (lf 1044942872938086468) (lf 11745222791)) (node (lf 91882494649641645491159056) (lf 1116998268757737496) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 7852433491) (lf 1117024657037197388) (lf 7852433491) (lf 7852433491)) (node (lf 8658034805) (lf 93461709930508) (lf 8658034805) (lf 8658034805))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119897) (lf 8855419025868775440412) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 990873288258060308) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 6936723450620822208532) (lf 8658067569) (lf 8658067569))) (node (node (lf 855771900466610318) (lf 6198808649475800924176) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 516143) (lf 9150666020136072118318) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 1098983324385181746) (lf 7986815079) (lf 7986815079)) (node (lf 3162419) (lf 134148203610148) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 936859778536783920) (lf 13355835527)) (node (lf 1053944578863022218) (lf 9298113855443775946768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468941) (lf 9150539929242110165056) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 936823494652854280) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849055752) (lf 89620667072540) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339638579221) (lf 1080980466318344216) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330785989) (lf 74773166129160) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615707) (lf 134148203610124) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 14631067738) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 7822284270745919422504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 111063492804644) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 6936777493816350752788) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 92368640737296) (lf 352291) (lf 352291)) (node (lf 106115624272032) (lf 622644) (lf 106115624272032) (lf 106115624272032)) (node (lf 66528037642281) (lf 108858899685446) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 1044942872669356068) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92368171745412) (lf 3506557) (lf 7748515314347014651954) (lf 92368171745412)) (node (lf 4093943821) (lf 92362466721816) (lf 4093943821) (lf 4093943821)) (node (lf 62127843434573) (lf 119860592590926) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727329169461) (lf 891787500258377736) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 107214061076526) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 5839151127) (lf 105013292728332) (lf 5839151127) (lf 5839151127)) (node (lf 114852675792889672658419804) (lf 909834881834975244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 1135020368882270286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 9298239969427482083368) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 860285396771553322) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 909808495837659156) (lf 3178773) (lf 3178773))) (node (node (lf 127005338443943) (lf 8855220860888101011472) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377182341) (lf 1135023662652096564) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664621465768) (lf 134148204101727) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3293511) (lf 828753594659766310) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 1044926379994775590) (lf 155653)) (node (lf 8486322021408760414342) (lf 9664102416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276495052932) (lf 105565330604086) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 828737101985054728) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3506559) (lf 7748479288848530505784) (lf 2885787659)) (node (lf 25841409253391) (lf 1080956277062172696) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513254010252525584) (lf 131955623329876) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 139104933028083) (lf 765693303332175884) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 107214061273134) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 954848888547082268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135254360342678) (lf 12818186252) (lf 135254360342678) (lf 135254360342678)) (node (lf 114852675792886373586534460) (lf 1098986069003108364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719763613) (lf 1135023667417153620) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 963865983540690990) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 945849386612178986) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 1044916484659019796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3342675) (lf 7748461266753439596586) (lf 1335443)) (node (lf 31338833158153) (lf 7822257235954015617040) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829174317131) (lf 7822284280641524072506) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584210991) (lf 747672307484622856) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 954852740864573456) (lf 1098981670956924988) (lf 1171471)) (node (lf 62126769446959) (lf 100060658843672) (lf 62126769446959) (lf 62126769446959)) (node (lf 133604958691475) (lf 1080977167783411788) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130803) (lf 108856349065228) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 131954482479156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 136349911810076) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 860280997248581652) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 81367081975828) (lf 974943) (lf 974943))) (node (node (lf 86441664369572614215221262) (lf 819734300642705424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139100906021021) (lf 117659421818926) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 7248273456) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 97859890708516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3506535) (lf 101162317971504) (lf 13221666949)) (node (lf 127555698237576) (lf 954842291477512208) (lf 127555698237576) (lf 127555698237576)) (node (lf 59929625469003) (lf 136352327729216) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129454063665) (lf 7231871349203642138632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854093) (lf 10939367448) (lf 990902975944425546) (lf 26939175854093)) (node (lf 63225610002451) (lf 14630469656) (lf 63225610002451) (lf 63225610002451)) (node (lf 46734814781461) (lf 9298122896727891165262) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943288) (lf 97859890708492) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31337759285257) (lf 1116999922857476160) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 95668786282536) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718556749) (lf 105014769303588) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 801722100888240148) (lf 3162371) (lf 3162371))) (node (node (lf 2214797329) (lf 85771570872336) (lf 2214797329) (lf 2214797329)) (node (lf 1581121) (lf 954863182198259764) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 990899676537126980) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 97863783039012) (lf 3424565) (lf 3424565)))) (node (node (node (lf 22541129293831) (lf 3309941) (lf 120953527566384) (lf 22541129293831)) (node (lf 4093992997) (lf 9150666003643397701648) (lf 4093992997) (lf 4093992997)) (node (lf 131405666967755) (lf 9298239982621621616704) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880275) (lf 1098953083654111240) (lf 16577880275) (lf 16577880275))) (node (node (lf 114358941237384) (lf 954870333855924252) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538930286629) (lf 1135043453861691416) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470319253) (lf 860280996443275272) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599003) (lf 891813885987192844) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 113260972589096) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 120959097602084) (lf 778327) (lf 778327)) (node (lf 3440907) (lf 7231970434992514236436) (lf 3440907) (lf 3440907))) (node (node (lf 3557105701) (lf 9297915697060171284496) (lf 3557105701) (lf 3557105701)) (node (lf 680003) (lf 16643981364) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 111057922941002) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522881) (lf 1098989367538040868) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 981863889644191760) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027664488512300269574) (lf 12214435894) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 990866690986311688) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 756694357259911184) (lf 8560172056890246201400) (lf 11476787339)) (node (lf 131403384971431) (lf 11677319192) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948497) (lf 131955757547606) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 945837291111350284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004497941) (lf 1080959579020197934) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 8855256896282189807644) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167513) (lf 107758515421196) (lf 5839167513) (lf 5839167513)) (node (lf 139104664395965) (lf 936859778536783884) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282853224602) (lf 1135024766928781398) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362575925) (lf 9150404811357684154414) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 1098983323848310826) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 91262686642212) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3391835) (lf 9002902914162754109482) (lf 872488965)) (node (lf 57728186064937) (lf 7896071233846752313360) (lf 57728186064937) (lf 57728186064937)) (node (lf 99740291233316286277107722) (lf 136351925076026) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 828737101985251336) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 1080953530431176720) (lf 909834884116725828) (lf 5301723143)) (node (lf 7583703081) (lf 12482723864) (lf 7583703081) (lf 7583703081)) (node (lf 8043744303020015894674) (lf 1117009263874179148) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 120952453365772) (lf 16577880279) (lf 16577880279))) (node (node (lf 116558702747780) (lf 13087719478) (lf 116558702747780) (lf 116558702747780)) (node (lf 31339772715033) (lf 1080949679992700956) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 882810540257738772) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 936830091722522644) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 79169937670160) (lf 1564833) (lf 1564833)) (node (lf 1135012671898730652) (lf 138550143057966) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 134148203995184) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 108856349163556) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 909834881834975280) (lf 4764803079)) (node (lf 102816082649227) (lf 1134986279256686608) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388872717) (lf 963875879145537600) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074449) (lf 7305676339897124077576) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361882121) (lf 117658683621400) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 113254932774936) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820693) (lf 9298239993616737894484) (lf 6241820693) (lf 6241820693)) (node (lf 136905641238713) (lf 108856349163532) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825410057) (lf 622659) (lf 3825410057) (lf 3825410057)) (node (lf 105565532897448) (lf 1080956277062271016) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839492372788973043788) (lf 105015306240036) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3260675) (lf 891794094777827348) (lf 3260675) (lf 3260675))) (node (node (lf 12953329821) (lf 8043483056850111528976) (lf 12953329821) (lf 12953329821)) (node (lf 96718788228421268288241696) (lf 954865381221548084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 107759388057668) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 1044936275599491108) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061023700435124228) (lf 3449251) (lf 134148204101680) (lf 9740061023700435124228)) (node (lf 7315218445) (lf 864776894657298456) (lf 7315218445) (lf 7315218445)) (node (lf 131405532717199) (lf 14362001484) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 8855193845887406506012) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 891817738707189768) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250203) (lf 101162317971468) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 117660831105100) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 131952670539816) (lf 138001260109979) (lf 138001260109979)) (node (lf 1802400) (lf 12818677796) (lf 1802400) (lf 1802400)) (node (lf 3440913) (lf 9002857866071852417044) (lf 3440913) (lf 3440913))) (node (node (lf 56628540137479) (lf 7084333429808762830864) (lf 56628540137479) (lf 56628540137479)) (node (lf 1728707) (lf 131948912148532) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 115455969452114) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 115455969345572) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 828755793683021866) (lf 1335429)) (node (lf 26940786663433) (lf 100065222246416) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023109831) (lf 963870381587398710) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194667) (lf 666607514057605128) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624500363) (lf 107212047810576) (lf 1098979471933669432) (lf 13624500363)) (node (lf 1071961176664260774) (lf 105557411659800) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102157552558725185994768402) (lf 136354072559706) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 1098959680723648524) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980732527781374738436) (lf 102265520603188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 8855301932278463594524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 189121772027928) (lf 115455096930316) (lf 189121772027928) (lf 189121772027928)) (node (lf 139104597278908) (lf 1098989367538040844) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 270359) (lf 1117024662070427760) (lf 270359) (lf 270359)) (node (lf 8389140541) (lf 864786791067549742) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 107764957872176) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 1044926379994693668) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 1098971775352274986) (lf 1409392645)) (node (lf 101716168335497) (lf 9664299024) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053955576127045770) (lf 8855392020763685584954) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 909801896485879816) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 107212852920344) (lf 945863681135755332) (lf 11745239183)) (node (lf 62126769446953) (lf 105558217064472) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1117010363385823308) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 91262686642188) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023605) (lf 8043735265026314502172) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126020867820241050) (lf 945860935041040404) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1958079) (lf 1098959680723779604) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 1080943082922508304) (lf 1237135) (lf 1237135)) (node (lf 532543) (lf 9150539919346505515054) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 1044940128856637490) (lf 16443547845) (lf 16443547845)) (node (lf 3408175) (lf 120952453464100) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3408241) (lf 107759387836464) (lf 11208302727)) (node (lf 837765199679471754) (lf 8043735258429244735504) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625468997) (lf 9150512907644345892928) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175136976) (lf 846751500763267080) (lf 16175136976) (lf 16175136976))) (node (node (lf 82209907429028706310520840) (lf 136352529055768) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1089973376418857106) (lf 138546787221528) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 9298276037806919712880) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905708339384) (lf 120952453464076) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6107144219) (lf 14228414548) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 8855256902879259574312) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 107758515421220) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 1044916484390125588) (lf 3326211) (lf 3326211))) (node (node (lf 1581217) (lf 6420223621556246741008) (lf 1581217) (lf 1581217)) (node (lf 869299194305118368) (lf 1080969471201902644) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 1044943978019749958) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 103361341259812) (lf 3440955) (lf 3440955)))) (node (node (node (lf 756683911430455428) (lf 3391869) (lf 7748461271151486107698) (lf 756683911430455428)) (node (lf 4094042125) (lf 1080949679992307736) (lf 4094042125) (lf 4094042125)) (node (lf 1071971074416623758) (lf 16912449612) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727597867093) (lf 7453367386077380771848) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82814444134824463330082835) (lf 1134999476013858856) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653250196) (lf 105012488142856) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072701) (lf 945859281344233484) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 954876383787122766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 1080956277062467624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 105014500917286) (lf 942181) (lf 942181)) (node (lf 3424531) (lf 9002893894868871446548) (lf 3424531) (lf 3424531))) (node (node (lf 88859811120685952352403462) (lf 7822203192758487072784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512599404548) (lf 963886874261880884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9150666052579048063144) (lf 127550597431391) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162439) (lf 134148204101668) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 6936777505910978658346) (lf 1335431)) (node (lf 57727112241161) (lf 9150404794865009737744) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 8855392018564662329398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194637) (lf 7231790284410349322248) (lf 7584194637) (lf 7584194637))) (node (node (lf 1946296333) (lf 10939924496) (lf 882808888305942588) (lf 1946296333)) (node (lf 4362477615) (lf 131948911951896) (lf 4362477615) (lf 4362477615)) (node (lf 120410953392339) (lf 138555109113976) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982748884) (lf 97859890610188) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 83418980840616371656237060) (lf 113262784528436) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653868811560468630) (lf 116558702215196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 7248535564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 120953527566348) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 702640708586242064) (lf 221199) (lf 221199)) (node (lf 68723570810909) (lf 9150449847353957941294) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 115455096930352) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 846770192460890148) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 1098976173398310960) (lf 4630683653)) (node (lf 101166412513416) (lf 119856431841296) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535388921869) (lf 116561118134336) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 1098953083654012936) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 102259078152216) (lf 1098986069003436100) (lf 13892968591)) (node (lf 1466419) (lf 622616) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 1135039055815114828) (lf 5704933397) (lf 5704933397)) (node (lf 8121131113) (lf 828755793682972684) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 9150666010240467468316) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398294557) (lf 1044940126843371540) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 7231871355800711905300) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 6420169578360718196752) (lf 1318945) (lf 1318945)) (node (lf 1581247) (lf 9298239972726016966702) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 105015709368376) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 891810587452260388) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 111057922768944) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 8855401004873196158992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 9298113881832055013440) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 945830694041813000) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 837759151358033948) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 1117009263874179096) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206611) (lf 860268901815189512) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615675) (lf 828760191729549324) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 14631329882) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 8855301938875533361192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 111057050353700) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 7305712375291212873748) (lf 3260681) (lf 3260681))) (node (node (lf 417827) (lf 7822176171160722800656) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 13825065012) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 1098987173548294214) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408193) (lf 107759387836452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368641532038) (lf 3539325) (lf 9002902918560800620594) (lf 92368641532038)) (node (lf 7315365925) (lf 864783491727163416) (lf 7315365925) (lf 7315365925)) (node (lf 44535523155985) (lf 136353267253326) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434676557187077582389332) (lf 909801898767892488) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 9150368772665060474908) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 81370235961356) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419772) (lf 936856480001851404) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 963886881576763476) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362575931) (lf 819750793317351470) (lf 4362575931) (lf 4362575931)) (node (lf 106994141370981130044981282) (lf 860288695306485802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 8117513229723985657876) (lf 3195157) (lf 3195157))) (node (node (lf 100617059360903) (lf 9150368766067990708240) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358554259650) (lf 1080981565829988404) (lf 125358554259650) (lf 125358554259650)) (node (lf 1117024664621449384) (lf 666607512983797768) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3342663) (lf 846767993437683750) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 91266713255974) (lf 286725)) (node (lf 8486322024707295297670) (lf 79169937899536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 864791189114060854) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 882780298318807048) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3539327) (lf 846777892263657528) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 95661001654296) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948559) (lf 136353669906516) (lf 16174948559) (lf 16174948559)) (node (lf 136905641320661) (lf 81367081844748) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161436819) (lf 927848737299611694) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 1080949679992504348) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254360244374) (lf 6375735308) (lf 135254360244374) (lf 135254360244374)) (node (lf 139105067245789) (lf 909835981346619404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730837) (lf 981902379597906006) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094124061) (lf 1080959575597154350) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 1044940128319766570) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 9003056024455457079316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3178841) (lf 828755797172748330) (lf 1597587)) (node (lf 57728185999397) (lf 8855274904083629555728) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291233317385855918146) (lf 9150449853951027707962) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 765686706262540296) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 954870333050617872) (lf 7674755369545411149892) (lf 3154255887)) (node (lf 62125695688721) (lf 954863182198259736) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361377491) (lf 1135020364117164108) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 111055640756236) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747794) (lf 138549404860468) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953558569) (lf 138548935098396) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 81370236190740) (lf 138003542139083) (lf 138003542139083)) (node (lf 909407) (lf 882786895388770324) (lf 909407) (lf 909407))) (node (node (lf 1319067) (lf 837748699420622864) (lf 1319067) (lf 1319067)) (node (lf 139101174472861) (lf 119858445107246) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 12818677808) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 101158828245028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 107762072748165) (lf 3539303) (lf 1098979471933243440) (lf 107762072748165)) (node (lf 1400875) (lf 981863889644388368) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 138551351017536) (lf 51132458688525) (lf 51132458688525)) (node (lf 111225898279995991999184944) (lf 8560036922513145774088) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 26939175854089) (lf 13086851096) (lf 1098989367538319434) (lf 26939175854089)) (node (lf 63225878437907) (lf 16107044888) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158293) (lf 9150666037728258162766) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 101158828245004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677893641) (lf 1135012670153392192) (lf 1677893641) (lf 1677893641)) (node (lf 136902151184567) (lf 8855220874082240544808) (lf 136902151184567) (lf 136902151184567)) (node (lf 51132995575837) (lf 93464864047140) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 828743699055116308) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 702640711807500304) (lf 4362346521) (lf 4362346521)) (node (lf 35738222010417) (lf 1080963973643681844) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577798375) (lf 1044942878508122180) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 846777889042399268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 1098999263142838320) (lf 22541666230281)) (node (lf 2885984269) (lf 9298239956233342550032) (lf 2885984269) (lf 2885984269)) (node (lf 114912858300559) (lf 9298276011418640646208) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 801715507710803976) (lf 16577880243) (lf 16577880243))) (node (node (lf 114359947894926) (lf 963877533110681628) (lf 114359947894926) (lf 114359947894926)) (node (lf 31339638464533) (lf 6420223628153316507676) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 105012487651336) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980598971) (lf 909828284765110284) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 113262784528460) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 116559507521576) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 120952655151140) (lf 778319) (lf 778319)) (node (lf 3490059) (lf 7305757411287486660628) (lf 3490059) (lf 3490059))) (node (node (lf 88255274414891845003001860) (lf 783705503489703952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 16912449588) (lf 1614019) (lf 1614019)) (node (lf 132506789404841) (lf 990907373118521426) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 1044949469739221028) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 8560136018197622521894) (lf 1106053)) (node (lf 22542605918217) (lf 1080943082922737680) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 116560447045686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764498567338) (lf 1044909887320064008) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624270987) (lf 878294295977984016) (lf 882806689282687032) (lf 13624270987)) (node (lf 131403384971407) (lf 1080959575597105176) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422773392) (lf 136353804124246) (lf 131955422773392) (lf 131955422773392)) (node (lf 136905641205973) (lf 990873288056143884) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190542357) (lf 1080971124630487086) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 7822257242551085383708) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120885273) (lf 108864469516300) (lf 8120885273) (lf 8120885273)) (node (lf 139105000128732) (lf 945866977925742604) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 990895282651873428) (lf 1080983770423492698) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738221977629) (lf 102266258800686) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 1098971775352168490) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 828753594659684388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 936842188229836842) (lf 1409359877)) (node (lf 57727649128457) (lf 8855301925681393827856) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 954865381221695546) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 846751500763168776) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 1080971122617221136) (lf 9002920942854914785348) (lf 5301985295)) (node (lf 4362477585) (lf 954865381221548056) (lf 4362477585) (lf 4362477585)) (node (lf 8929188018558074372242) (lf 1135023662652096588) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 127550328438796) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 1116978477548535836) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855771) (lf 891817739512496148) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 945837291111481364) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 927820693310210064) (lf 1269911) (lf 1269911)) (node (lf 1135012671898730652) (lf 1080959575597350958) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6778560549) (lf 860288695843356722) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 111055640854564) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 936856480001851440) (lf 4765048839)) (node (lf 129205167055019) (lf 7822347307946563190800) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625501773) (lf 1080969471202000960) (lf 59929625501773) (lf 59929625501773)) (node (lf 132507124957392) (lf 765686710691774472) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 44533509398541) (lf 117660831105048) (lf 44533509398541) (lf 44533509398541)) (node (lf 837769598262853778) (lf 116553870311448) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7852433477) (lf 8855419057754612645974) (lf 7852433477) (lf 7852433477)) (node (lf 136905708437736) (lf 111055640854540) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 84626873552489231146975240) (lf 1597516) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136352328261814) (lf 100066832859176) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839352759550854397980) (lf 105015708942372) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3285391) (lf 909808493555744788) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 8855139796094808195088) (lf 1319069) (lf 1319069)) (node (lf 96718788228421268288176160) (lf 12885426228) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 909835982755938374) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 101162317971492) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 6936804531906789441586) (lf 9740061028098481635332)) (node (lf 4094042149) (lf 10469212184) (lf 4094042149) (lf 4094042149)) (node (lf 1071971074416656582) (lf 14630469708) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9224480056519836713138) (lf 828737105475076104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 107213658423336) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299813) (lf 9297915703657241051164) (lf 64325524299813) (lf 64325524299813)) (node (lf 990909030104334484) (lf 945830694914506760) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250171) (lf 882808885621522444) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 119859854393420) (lf 33537050976269) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 136350717116456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14765654176) (lf 7248535588) (lf 14765654176) (lf 14765654176)) (node (lf 3457297) (lf 7748515297854340235284) (lf 3457297) (lf 3457297))) (node (node (lf 88858040197222780681601030) (lf 95667175669776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 138546787221556) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 1098993770618060882) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 1098993765584617508) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 846770192460939306) (lf 1597573)) (node (lf 57727649128487) (lf 819734302119346192) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035945575865442498) (lf 1080963973643862070) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389501035) (lf 6272559592575707807752) (lf 8389501035) (lf 8389501035))) (node (node (lf 909820593553129611) (lf 878301992559493136) (lf 7305793462074738245692) (lf 909820593553129611)) (node (lf 1071961176664260750) (lf 426008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 138553095848026) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863572) (lf 91262015537164) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 83418980840616371656237074) (lf 105564055535668) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653869361651925158) (lf 9150449837458353291292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 120952655151116) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 114356457701388) (lf 1056891) (lf 1056891))) (node (node (lf 270351) (lf 1135039060579942512) (lf 270351) (lf 270351)) (node (lf 68723839311901) (lf 7822284274044454305838) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 107758515421232) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 91266713174052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 882803388063301680) (lf 2483134469)) (node (lf 128105521160359) (lf 113259361976336) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053962173196812426) (lf 9150539925943575281722) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 990866690986508296) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 107213658325016) (lf 9002956971651933814852) (lf 13892722831)) (node (lf 62125695639569) (lf 954868679756480536) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820755) (lf 1135024762163740748) (lf 6241820755) (lf 6241820755)) (node (lf 9150697582724241866934) (lf 1044926379994693644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 1116999922186387510) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 8855392004271011168284) (lf 31339638497305) (lf 31339638497305)) (node (lf 1126020867820175514) (lf 945837291984273428) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 137455464202430) (lf 747678905225494548) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 1564823) (lf 1116971880478343184) (lf 1564823) (lf 1564823)) (node (lf 516155) (lf 8855401021365870575662) (lf 516155) (lf 516155)) (node (lf 134155989721284) (lf 105015306715186) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440943) (lf 127550328537124) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 3441009) (lf 1098986069003108400) (lf 13355786375)) (node (lf 1053944579064422562) (lf 8855391997673941401616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458639373) (lf 8043735284817523802176) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 882780298319101960) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072140) (lf 138549404860440) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8929061901273685835922) (lf 954876376337989656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 107764958093380) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905574121656) (lf 127550328537100) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 6107389979) (lf 14228676692) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 105564391079976) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766869) (lf 108864469516324) (lf 139103053766869) (lf 139103053766869)) (node (lf 3350935) (lf 81371108605972) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 756683905725431824) (lf 303139) (lf 303139)) (node (lf 869299194305118368) (lf 1116998268757737524) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908841) (lf 1044943972181205062) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 909834881834975268) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 9002857882564526833714) (lf 79174032212100)) (node (lf 7315365937) (lf 1116978477548142616) (lf 7315365937) (lf 7315365937)) (node (lf 1071970524325265550) (lf 116562057658446) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727597867061) (lf 7748515291257270468616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 1135014319756378152) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 783712102170083356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 74774039224328) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 103361341259788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 963883583041880142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 8855392010868080934952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 105014501408806) (lf 876647) (lf 876647)) (node (lf 3490067) (lf 891794097328144404) (lf 3490067) (lf 3490067))) (node (node (lf 100617059377319) (lf 7895990169053459496976) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565910645915652) (lf 981901273039798324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 1099005865245966440) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211591) (lf 6936741474914936373286) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 801734199408476202) (lf 1597575)) (node (lf 31339370061861) (lf 9297978747454954586128) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486466157489704943750) (lf 9150539923744552026166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501005) (lf 7748299118475156291592) (lf 8389501005) (lf 8389501005))) (node (node (lf 42333143965709) (lf 13087408144) (lf 7453376421863937851452) (lf 42333143965709)) (node (lf 3288719377) (lf 136347495333912) (lf 3288719377) (lf 3288719377)) (node (lf 133605092925651) (lf 954876376337989708) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023543) (lf 101158828146700) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 116561319460916) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 105013292859412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 127550597431308) (lf 1007735) (lf 1007735))) (node (node (lf 778267) (lf 756683904919994384) (lf 778267) (lf 778267)) (node (lf 8389107741) (lf 11677564974) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 120952655151152) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 891806189405683748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 846777889042399280) (lf 4630814725)) (node (lf 127555698237606) (lf 131951059927056) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132458688581) (lf 117660629778496) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722695761) (lf 747672308155727880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 107214866432024) (lf 909835983628353606) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 13825064984) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995625029) (lf 1135043453861691468) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 846770192460890124) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 13087801408) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 9298239962830412316700) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605901) (lf 1044916484390510612) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 7305676346494193844244) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830105) (lf 702640710196887568) (lf 2214830105) (lf 2214830105)) (node (lf 1564859) (lf 9298276001523035996206) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 103361341546556) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 909824986230177828) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 114356457701424) (lf 13355901063)) (node (lf 3288686629) (lf 8855419019271705673744) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929465358) (lf 8855401031261475225664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 990866690986606600) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817673) (lf 864780749122306076) (lf 114909770817673) (lf 114909770817673)) (node (lf 29140480991253) (lf 1080983764853276696) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785941) (lf 666607518017028104) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 97863783038988) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 16107724912) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 9150449844055423057960) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353181) (lf 114355585286180) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 7748434233061047418900) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 7895963147455695224848) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 14227767348) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 990902975072010314) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440961) (lf 108858899480612) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92368641532036) (lf 3359103) (lf 9002956961756329164850) (lf 92368641532036)) (node (lf 7315169293) (lf 11274616856) (lf 7315169293) (lf 7315169293)) (node (lf 62127843434513) (lf 138552290541646) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434528969722038816768052) (lf 1044909887589253128) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 864776894657495068) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 12818087948) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 945863679390810124) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 981901280086278228) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026781) (lf 864786790262145070) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 945837292856688660) (lf 3277077) (lf 3277077))) (node (node (lf 6715398561535624495238) (lf 9297942718657935556624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 116561454579844) (lf 1080983764853276724) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925227) (lf 74769206706184) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 882796790993518630) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 1098969576328527910) (lf 155655)) (node (lf 1384489) (lf 927820693310439440) (lf 1384489) (lf 1384489)) (node (lf 56630151012359) (lf 7822284278442500816950) (lf 56630151012359) (lf 56630151012359)) (node (lf 16846250187) (lf 891787497707765768) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 107212047581200) (lf 9002857885863061717048) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 819750793317302296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448465) (lf 138552693194836) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 846758097832804364) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 963877534318641198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 100066027552796) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 105015306240012) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245757) (lf 108858899480588) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 846764701413228692) (lf 1080981571400237142) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8389107771) (lf 100067235512366) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 105014769844266) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1098959680724369428) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 9002857878166480322602) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 105562780467216) (lf 57727112224777) (lf 57727112224777)) (node (lf 99739700883462732043010058) (lf 12482871354) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 74770012209160) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 963877532305375248) (lf 7748542345840383574084) (lf 5301739535)) (node (lf 4362477609) (lf 1080963973643681816) (lf 4362477609) (lf 4362477609)) (node (lf 133605361344659) (lf 981901273039798348) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 114354578292748) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558232961156) (lf 138551552344116) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953558553) (lf 954848888547278876) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 860285395295158292) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 891794094777729044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 864770297587499024) (lf 1319063) (lf 1319063)) (node (lf 105565801365660) (lf 131953073193006) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693605) (lf 7248535600) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 103358119936036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3178857) (lf 103361341259824) (lf 1105927)) (node (lf 3959808043) (lf 1080943082922934288) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710733) (lf 927847081589702720) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991998988336) (lf 747672312182259720) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 18143082815497) (lf 113262784528408) (lf 1098993765584830546) (lf 18143082815497)) (node (lf 92487031301390908245950482) (lf 16643981336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820741) (lf 9298239990318203011150) (lf 6241820741) (lf 6241820741)) (node (lf 136905775554745) (lf 103358119936012) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3825410069) (lf 622627) (lf 3825410069) (lf 3825410069)) (node (lf 136901614297257) (lf 819747494782468136) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718556701) (lf 12818186276) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 846758097833033748) (lf 3195139) (lf 3195139))) (node (node (lf 4362346513) (lf 7600761199080276983824) (lf 4362346513) (lf 4362346513)) (node (lf 96716463925156082222497824) (lf 1116992771199516724) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257863) (lf 1044942872669577284) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 882806686598234148) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 127550597431344) (lf 79790579942186610048679940)) (node (lf 7315218469) (lf 9298275985030361579536) (lf 7315218469) (lf 7315218469)) (node (lf 131405666967751) (lf 13825065036) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 9002812823478508863496) (lf 16846315731) (lf 16846315731))) (node (node (lf 936836693155233928) (lf 981891931620196380) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864357) (lf 7084306414808068325404) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 860285394489851912) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 945857082320945164) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 116559171977292) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393243) (lf 117659019165736) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832771233) (lf 127556167467044) (lf 14832771233) (lf 14832771233)) (node (lf 3375377) (lf 7748479269057321205780) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 6715398548333900709904) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 116553870311476) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 1044950575089516626) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 114356457701412) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1044926380263669798) (lf 1138821)) (node (lf 57727112241189) (lf 1134986279256490000) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 131953610063926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 74774038544392) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476885643) (lf 783715955024183312) (lf 909828287046959160) (lf 11476885643)) (node (lf 131403384938639) (lf 1116988373152940056) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 1044916484389896204) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801155093) (lf 1116999921649516590) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 105563585773596) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120868889) (lf 111063492804620) (lf 8120868889) (lf 8120868889)) (node (lf 139105000128700) (lf 990902974870536204) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 990895282853224596) (lf 1135026963804553306) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723839311925) (lf 8855274920576303972398) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 105015306240048) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 846767993437601828) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 9002956957358282653738) (lf 2483101701)) (node (lf 57728185999369) (lf 9150449830861283524624) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173398212802) (lf 963872580610654266) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 882780298319003656) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 1116999919636250640) (lf 936856481880997956) (lf 9731956875)) (node (lf 7583834161) (lf 1080966172666970136) (lf 7583834161) (lf 7583834161)) (node (lf 8929206032956583854226) (lf 981902372551442508) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 7248052236) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 963877534855512118) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542185) (lf 7822347314543632957468) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126020867820241098) (lf 891794096455729172) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2023663) (lf 1044916484390027284) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 954842291477086224) (lf 1269903) (lf 1269903)) (node (lf 138551150198940) (lf 1116988373153185838) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443580645) (lf 891817741525762098) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 114354578391076) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 990899676335603760) (lf 9597689991)) (node (lf 129204361715851) (lf 9150512881256066826256) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132727140365) (lf 1116998268757835840) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175186152) (lf 801715503818473480) (lf 16175186152) (lf 16175186152))) (node (node (lf 44533509398537) (lf 119859854393368) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376620322978) (lf 117653516156952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5704818709) (lf 9150666044325327929434) (lf 5704818709) (lf 5704818709)) (node (lf 1121531563521933496) (lf 114354578391052) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 13826023502) (lf 1269787) (lf 1269787)) (node (lf 136351858475176) (lf 819747496258879528) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832853205) (lf 105015977410596) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 945837291111579668) (lf 3293443) (lf 3293443))) (node (node (lf 12953329809) (lf 9150287701274697891856) (lf 12953329809) (lf 12953329809)) (node (lf 96718788228421268019740704) (lf 105558217064500) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 945864779774967878) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 891816085010481188) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 7305739413381651562546) (lf 92918464454791)) (node (lf 3288637453) (lf 85767007469592) (lf 3288637453) (lf 3288637453)) (node (lf 936862535504150670) (lf 16107044940) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007157) (lf 8560136001704948105224) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 963877533915988008) (lf 3422773267) (lf 3422773267)) (node (lf 64325524299797) (lf 783712100559470620) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269653364884) (lf 990866691188293640) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846119099) (lf 891816085010481164) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 131954482479180) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 138549740404776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1704096) (lf 134153237332004) (lf 1704096) (lf 1704096)) (node (lf 3490065) (lf 8117450179329202356244) (lf 3490065) (lf 3490065))) (node (node (lf 88859811084653856798556166) (lf 783705505100316688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565911115702338) (lf 954876376337989684) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803241) (lf 120953527591004) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293509) (lf 120953527566372) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 93465736511530) (lf 1138823)) (node (lf 31338833174537) (lf 7822239221555506102288) (lf 31338833174537) (lf 31338833174537)) (node (lf 963883583311200390) (lf 1116992771199696950) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930637) (lf 6567707497755597504520) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140957195) (lf 864780748316999696) (lf 7453367414664683094076) (lf 1140957195)) (node (lf 1071961176664227982) (lf 5100699672) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 136355548954736) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498644) (lf 93461307228172) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840614172431630340) (lf 1597492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 10469605404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 127556167467020) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 115455969345548) (lf 1056887) (lf 1056887))) (node (node (lf 778273) (lf 1135043456478969976) (lf 778273) (lf 778273)) (node (lf 4094074909) (lf 7896071250339426730030) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 111057050353712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 93461709930532) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 1044932977064558640) (lf 4630618117)) (node (lf 128104447402121) (lf 116557896908816) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 12885524544) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040714415) (lf 1044909887320260616) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 100060054863896) (lf 990899677409542212) (lf 11745222795)) (node (lf 62126769446929) (lf 1080969471201902616) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933445) (lf 1080983764853276748) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 91266713174028) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1135007172595253302) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 9150539909450900865052) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020317460381850) (lf 990896931314827284) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067577) (lf 6567788569145960087572) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 1134986279256260624) (lf 1564815) (lf 1564815)) (node (lf 516151) (lf 9150566940944269787182) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 97863783407666) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7248150564) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 108858899480624) (lf 11208351879)) (node (lf 1053937981793255562) (lf 9150539902853831098384) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551661581) (lf 8855392024062220468288) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 909801896485978120) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849072136) (lf 138551552344088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339638579237) (lf 1080977167783411736) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 105012487356424) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 7248150540) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 14362894422) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665770) (lf 864783492532666408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733455517) (lf 108858027065380) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178761) (lf 1098959680723877908) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 106115624304800) (lf 1135012667535654964) (lf 106115624304800) (lf 106115624304800)) (node (lf 66527500754985) (lf 108864469827654) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 945863679390810148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756683911430455428) (lf 3441021) (lf 7305793456577180106802) (lf 756683911430455428)) (node (lf 7315267597) (lf 783718697226534936) (lf 7315267597) (lf 7315267597)) (node (lf 1712209) (lf 117661569302606) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 882780301003620360) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 95668450787374) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151175) (lf 1098983321566609416) (lf 5839151175) (lf 5839151175)) (node (lf 68727329366077) (lf 1098981670956531724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663780156267462668) (lf 1080977173353726030) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 9150666016837537234984) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 105014769352746) (lf 942183) (lf 942183)) (node (lf 3522835) (lf 9002902902068126203924) (lf 3522835) (lf 3522835))) (node (node (lf 96218610196615) (lf 8043564121643404345360) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 1080980466318344244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117020816129425576) (lf 134153237332076) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260743) (lf 801731996492890150) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 6936804527508742930474) (lf 1204363)) (node (lf 26940786647049) (lf 102264245534736) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 666607518889443336) (lf 1957999) (lf 1957999))) (node (node (lf 5167521805) (lf 107212048007184) (lf 7748542341442337062972) (lf 5167521805)) (node (lf 7583703087) (lf 864791188308672536) (lf 7583703087) (lf 7583703087)) (node (lf 133605361361107) (lf 963883575726948428) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 103358119837708) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 117660831105076) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 119857237147676) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 81370236092436) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 134148204101644) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 783705503086870544) (lf 778263) (lf 778263)) (node (lf 106115557187741) (lf 113261375242286) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258181) (lf 127556167467056) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 945849385739436068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 882806686598234160) (lf 10000343173)) (node (lf 127554691580040) (lf 136349106503696) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551710789) (lf 119859653066816) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722695729) (lf 6789149491433807593480) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 107215269134360) (lf 936859780415881290) (lf 1187857)) (node (lf 63225610018867) (lf 14227767320) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045651) (lf 8855392031758801862734) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131065) (lf 93465736462348) (lf 8121131065) (lf 8121131065))) (node (node (lf 963870385950048390) (lf 1080969474624847936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023577) (lf 783718697629237288) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398229021) (lf 81371108990996) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034753) (lf 7748398204264028389396) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 6715317483540607893520) (lf 2214830097) (lf 2214830097)) (node (lf 1564855) (lf 864791188308672564) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 909834883244310596) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 936846584397053988) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 115455969345584) (lf 13356032135)) (node (lf 3288686605) (lf 9150566924451595370512) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644900102929432590) (lf 9150566950839874437184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 1044909887320358920) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 13087506460) (lf 87970662170760) (lf 87970662170760)) (node (lf 64324987412517) (lf 1117024657037197336) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 105012487553032) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599027) (lf 1098976173398310924) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 16643981347) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 9298023796645367906344) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135028616763703452) (lf 115461539381284) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326217) (lf 801722104780570644) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 8855193839290336739344) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 14630469684) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 1044946171204460618) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473729) (lf 1098987168514752548) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 3383707) (lf 1098976173398786098) (lf 1138699)) (node (lf 7315365901) (lf 92364077334552) (lf 7315365901) (lf 7315365901)) (node (lf 62127843418129) (lf 117661971955796) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676543674628493180980) (lf 1098953083654602760) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 10469408796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135254360342726) (lf 6375637004) (lf 135254360342726) (lf 135254360342726)) (node (lf 114852675792889672121417788) (lf 990899676335603724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730843) (lf 1080980471888609364) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124085) (lf 11677368366) (lf 4094124085) (lf 4094124085)) (node (lf 1925349) (lf 891817740988891178) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 9002956945263654748180) (lf 3293461) (lf 3293461))) (node (node (lf 8486322024707362447522) (lf 819734300642934800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125357547602052) (lf 1135039055815114804) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 765686706262343688) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 891803990382477350) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p25417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7748b0516983be45a28aec3bd22b9459e1f59166a32f073c89e512d8cd644b287ec3dd21f944860e69120a20f015488350fb83c243ea892c3b5224944561ef911487ff0f941ff50ef878243ba149c3c10525094e0ef825284af077c12b425583be09521fec3e507f9100e1f2840287f70f941fd443187d210c2217c3e9085d30260f08c08862b0efc18a4319877e0c6218dc3bf063512a61f584a886eb0ef41ba436f877a0dba1b6c3bd06d9080e0ee820283ff07740ff420583ba081212cc1df04b1434e04590d2859b078416642d183c20b42258c3eb096112ae1f584aa83fb07740fe441b87ce106a189c3bf06250c5e1df8316a1ab0ef486a42d583c20b52167c1e1059d0b4e0f082d284b7077c12d441d87ce107220cc3e7083110561f38414882f0f9c20b443387d210ca21ac3e9086912be1f584ae87a70eec1e9517d87ce45f28a6c1df22990e960e583a4a23b078488e5103877e440a876c1dd21d9207e021881e8f0721ac3c147938f26068a8cac03b07e9464e8a283f4a323162434947af90d61eba3e4c86b0f91463e02b81b8a30b461433e518d8c5a193a8c5c15b030d462633e918787ea46163f78862a307072c1eb51818efe218a8bfc5d10b921b3a8bec05f0ba610728bdc0b9016e009a1fac3dd07e945e62ac856aa2ef0aa41558a2ca2b312e426884cd1ed92d368bb915914fa0c9c5a65159867645628bbcab118060cac5aa4f3b89a2133479d517583820df40a88172a2e7059405781b88f1f1f943c751718dca0dba200c041080145be2e485f6a2db18a4313859690d321ac43450b58b9217ca789c43f08ae3c4a7b9cf73097642d28b5c3eb07ca13c28b4c3e90c16165a1b8c3bd06e1459e07d84aea2cb005400e8072a2c7457c8b0c0530405457e2e885cd0e690b1e0ed82c684ff09d413f8e98895b0fac07d84aca2bb1b941b8515b87d612b28accaa1064a2ac28abc5bb0096177c0369155909a1d7641a875ca2a707742e481fea2a30294143514f8af607c43aa884086e70ef41b9514d8c16024c12c4f0f8e6e19d437e429787820a5a77fc59f0bbd2f5631a86310b2d0fc61ee83f0978f28cc04d8b16977f2efc5e38c6b013e28e25e3c50d164602846384bbf9576027c4d44a9d953a2efc77f843f1e352efe54e8bbf087a3c025dfc443153b3c4478784531df12a4654f8a91153a2efc19f8bc6953b0c9c1968bd495232a7c54e8a9106522a4a8a5c7290da542de2228441216d452601b91478b4a0fda3f7c8350fdd1dfe41a877ea28b1fc43c0c7d70f011bc62c385890de13c2e2e98f0aa28704440b95141890e02d423843d58776074c1ea513f83a60f5a429c87310ea214a89ec0b301c90e961d283d6a2771cec1e55139839e0f5a89bc3dd089216941f951358dbe1cd2852c1d1214944ce36487348f730514268811681d321b43dc40e381d206a4071513183a615ba070c0b501c13e4610f82131f2144be7d4820d1ff944b608284b086030edc18050d78eb21fa285fc03107e542be86c802702ae06e23d8c87f0f611e1e43a87868dbf1b8436f8596a14b02cc073420183ba0802785c1dd21ad0f661dd834507b13bee78590af1df64292785cf0b088210fc78a4f0ba17e115c785512b87760f620cdc19b01a944a60a9851c9df7111c21f8efaa1cf02ec87351278dce127c29951258dba05541ac5123877a1bb43138734a243156c2b543ff80860ffa88fc1d307b14476335810505a1063e05981cf01bd06360c681a5031d446e17084d701d6046288cc33b0656301288bc5a103c944562df804d081d444e03591118f3a1d664378758a21f18b4328510d82d6157a885c6e50e6944263a287e6a20f160c2be841889ab1bd426a867ea20b0d8c0dc46f78dee19fa881c6b3027a0c5a3fec7fd10da1f9a880c017001e01d287fc021001e0ffa87ec5a90076135c1fb50fb8cd21bbc16950f9898a03b408c50f78d6604f428150f58f3e1df6428877c8d8b1b1439a50f38c561942878c1a9034e0a5c3978318a1df18b414b412b8dc614ca092c12b0022049203ec07d04e209bc707407d9bfa09dc71c407b80fa003403d50e987d243a2876c5c9046a0c2c02d8202a1d703dc09050e98c16024c21950df8b2e18e432e873481ef03dc07a81b88f4b177c86f87a4a1cf18dc238429587820a52846c63708e91eb60f0908c8eab1d543d647f9906a1fe23f9c86d0ff91d163a287f2800b001400085bd03dd43963f990df90da211a40fc3e521bd1d363a6881e909316ec20647498e9221223fac7490fe9438e35d8ed88f4f21bc3d350df8b66437a870c3e50b620ffa86fc4eb08010a461e08290900b0f941ff47518ea2201286ec86d0f49436e2de85de8edb21643b650d9826e04ec0134139827204d401343d787760f5a86bc05f040543561cf81cb07ad0f361d983cc981303e41684aa980de01c4013469b8136034234ac69b0b021a5254fcaa918120ce41918a9e98132aa4604832115712aa6199831f06622aa275ccebf1d7209f480b4ebf84e209bc12e8ebe9f2f3a647db826b1f2d434e0ee828904a543467f98fb904ee3ac2867c27d04e23b62847c37f1845423607c866105a14226846908f08ae4222846c4470882423284bc457212d4336182834ca197015c02d81b89ef712dc2638f7aa1930f7426783f084d309a413a827b1f2d) (q (ReplayFast.packedGroup 6 0x8ac10e8ff0a48b3edc1129066a487490c9228fcb043e4102922c22d044e3e92921ce511cd6088471552418d3e0cb4361523f865a04bc34f8302a47b48f413e82771f6948f676a82711d5948ee91d8ec504e23a7291dc27d04ee3e9291cceeb04de3f3291bcff120ce09bc78e523581423b5a861c6190e05141e09e8506a1532a7443590a908ae430a081c10301fe06e2919c04100f13fbe13b8feea463126c27f4ad38c362b4a917c2350bed48360e2838f0e760cc41e5511f877e0d0c88f51db8e761b6429e91daa2870ef40ad81b88d433e9c7638265202904ce09986a08f07060407b4775a41a0fca2fdc15b22b917e6154809b1d3114ee0a9853b228505660df8739013a05620cdc5f90afa17ea0a6c1bf0ede1e340cd40c58936140a061c151076a06fc0628171018603243ba8783029903163c487850f061dcc062814ca45b01240f8522b891a486631b9218a453182412c5227821606f40b946ff8db21bfa912c2a50c8d488e16f8e62a44300fc03a521f8522092c09c42cb859645ea90ec2bd2249486e15e83588f9b04f428247278f9a1c9a0fdc29703ee07ec1a7521981760a5a350c6a1060105960b28534a42f0064090480f8eee203a90ac3432255484e3c78174a36b054436d91b502e948463c786fca41f1d243cc5129817644a2906c5df24171d243f4424183ce17541205209839a15b2903c03f216e009a03bc03f00ed146e02083fc89f31f5c0a986d9034613e428d520581f2049a901c57f0b1e1a5a8dbc25704a6182c8db451d8fae1472900c3cd02ea47fe3c687e0a3fb029c06a4771a3a20fd20acc6170ee1055e0ab8159155147ee0ab8159004d20264158808a3f31cec1c991d6a3ef1b9438851f5900e11728f9c247202947c62209052a3df1aac39a51ed884247ae312845c8ccb199439a51e98c4a0a128f3c5df23cb1d243ce51e380aa01d23b8c0a50c461dc28f0c3950e760f328efc0a5054203528eec72b06e5476e1e686ff23b3210c3ed51d7838e0ab404f91c086b7091c1ad51bd8e8246f28eac291052e18c412c51d383a615aa8e8c7a30fe1473e3d88766a39b15442b551cb8dba108428e445f815a117a8e4c4770ad11e4e0a98792a38f1bbc29b51c583ea2a428bbc62122ed470e2c082d0a3830f348ce80d4a37f188c15191bda34246ee42e8646a373106427f813ea34f185c39c854902a61b6421086ff234e14728dbc1670a691e4e3c38792a36b1bfc3c7c78f10f51e2e0ba878b01a946ce02982008337066c0ba51b18b9208028d7c1cd0aba15b28d6c1cd0add46ae0ae8534a353188422e51a78fae21e28d2c1670dde14d28d1c10d02e546860e0919f8e820f328cec76f0fc1466e0598294a31315748a35177814e1172324c8450c91458e2248ec890bb1f8c42e515183a215aa8a4c1d10add451e0e6856a80ef42dc03b513b900e1d9a897c62d052944a631b8294850f1894143511b8b620fea3c5c76d0f15445e3a687eca1e3210c41f50c984363ed285fc3bb223d404e821901304d63b1285bc04f00a206e241ec1a310791dc606a86470ee221727c8c5a923113dce315864c910b1b6442448839f5216a47dc4881816e0a4243fc62d052521f6082866b05a521d60ee916290e745647b9486f9f2244ba3dcc02d0f7113562d184d48d3706fc34d486d854e45da435c447216d219622b914884ff09ec13f48618772454242cc3b32275215e1ee914690a30f7485f48498ac244a241bc1ab21e120d61ef8848905f075488b44298076446a1e7c3b3079d0a161dc828488130f7c204440f87be103a181c3b7060507c60eb81f083df075c0f741ed83ae07b20f9c1d703e50a1e1dc828687c30f8421442ff876e0bfa1abc3b506ad07960ea81e48593076c16443cb87660f2a1e4c3b307910f1e1d983c687e70f741f947e5807643221f7c3dd07dd0fde1ee83f6892b0f8c24a440b87be102a206c3df081910461ef841089230f8c248449987c61262249c3e3092514662b085188a3b158428e445d8aca11723bbc7e50eed1d8e3f287628fc71f943f147cd8fca1f323b8c7e50ee1068e41b81a281e720dc0794089906e02223c6c8370f19203641b880c8faf20dc417476f906e1dba005c7d700151e8e3eb87a28ebf1f5c3af47bd8fae1ef23a7c8350e9d205e41a8816904320d4410484590b2215a405c85910151d9643587648f8721ac3e1475390ea1d4a421c87510e520ae43a882a8fa321d43e847c190ea1f0241dc87f10751dce43f8772900f21fc40347cf90fe1f3a3e2c87f0f892106428886090672144419482990a220a240ac8651029200643288008f6f21943db482790de209a409c86f10251e5e43687968e8721b43a1481990da2062393c8850e4d20fe4408726907b220c393483b90fa1c9a2e0c8450b8120e642185c08af720f42bd4799907615ea3cbc8390af51e56420857a8f2320fc2bd41a38f2e068a3bbc79903451dd63ca81a28ee71e440d140f38eea03ca3b2c77301e51d8e3bb80f281131d9404447618ec602223a9c7610111002e3a9800a8e9f1d3c005474b8e96002a3a3c74700151d0e3a1800aa333010c273840286ab0ed41aa4359876a0d621adc3b506b5146e2b0851a88bf159422f442787c2109a215c3e1085510961f08424892f0f8c24b4f7b899e3dea8b8c3bd22e110061f28400a2c3) (ReplayFast.packedGroup 6 0x1b0494942c58c1a30ac162826719c50b161df83c100a608142c382c48c1b1cb41de8733077e0f0416285870c1a081400b825298031e843f783f2858b0ef41e0827104ce09546bb42c38e660f041dd8d511ad6193c6a3863f0586356421f8c4d05362eb2161cc2b04c2350a043d2af077a0efc1e08c11040e089c0fe81ff1aa235546b58047002e161c2db803104b6350c0438d590866116c41a87450fce339442840878c020f740ed83bd077e10fc04383f30fce1e5c3a182c505863002608d2af182235546eb827d1a1930466088d511ad600c42dd804b19ae21342ef8ce507e61f9c3f887450ebe103c286806c99cb115c67e4cd7806216ec02587f90eba1fbc207806d0a160fd2608cc111967372413e8d08982332cc6088850996700bc2dd804b077e0eec3f887e90ebe1e8c3a4806b105e17742ef82d705621adc1a68d9098233044659845704ce3402659cd8704ca3462608cc11185637842208d1898570ef41e0860b0126096a608c457087e30440498d0e98230ef41e0825292bf14342ef48b7a56a1252124c02f05be20ba04ccd41013216642d885b307820efc2be81ff040a014c1de857f002e160400c82d5008e00341fe83bd0782096c10392af049233dc6798ceb19e2337c6718ce70c020f7c2dd86bb03aa195c160d20f0bbd09269578cb30e6206d428284b3077a0f0412d820719ae092416086bb1ade362c12e8da8909747942ee42c19ace37c41338d8484931cc436684b3077a0f0412d83bf191a257c5d48c2b182213dc1608d671bce36146d9802f09c2092469d8145116d0b061ef83bd0782096c2dd85df108e1d1441a845b0866212c6dc8df71b160b043008796909716ec2ef884b108233946af8d591ad6352c27084d9088633e469b4ce58b76177c42787a3077e0eec0179157105e052c16f8dac99af374c6aa8daf1bb600bc32b82df0d7619f4943882e99671cc436681b50a0a33946598dd319ae376a659c1ab18d632cc273856a99cb1cc43668cf719e2335e35d8c7081330264402804119ca335a609c5a1044a0b946c04099813235049588c129b5b0d346d652b1a55e0ef41df83c107fe20141fd800d002200a425981fd040a081c2c485c905aa32cc6e98d2d1aaa36bc699c1450e9d32ce0d584f71576051469984d90ad530be2c38432982735041df83c118261724102800d1009304e04c87311a824abc0da8505159e0ef41df83c1182605240a58c2f0806003400882050b120b52617c7311a824abc0da8505159e0ef41df92b119661b3434282ce98270efc04c87311a824abc0da850518260ef46178acf029205140a592b90806010c95b52b98e62350495781b50a0a2b3c1df8c13077a30bc9588cb30d9a207c95bcbe9057a349a958c3bf0e62350495781b50a0a304c1dd8c4b03561cfc91f87c50fb245e489083cb196a0e5459440999a820fec04c880499f316741708cf8a3cf103c2bb84949beb1d343fb4db18b4236068f3882e9aff16ac16f81e499cb337c1378ce49177159405681a2916f03ac0ed83bd077e01b43ab875b0e861df445b88bb057a045a6bcc7f50e8d35d61298d789a4709546bc4d17828a01b23a7c0eb05ba35d204cd2af077a0efc1e0800d001e00440148043008207f410282070b0e16242db85c904b60b543a780991afe09946aa4d078f421dfc0a2811681330ef41e0825b013234741328d2281330ef41e0825b0132337c1328ce299f3195c950409987be0ef41df82d50782096c0258099086a3604222808519f2075402583df077a0efc16a92b30e8a1d0c20780ed01d613d42588db099f31cc46b38d6309ca1b3467c409989661cc495886cd1a0e02646b38cf999f235ba683c7310d9a36cc6dc8cf9828a1aec563409983aa0b740758099105e07942d58df481331e6c3d087430efe026408c474f877a0f0412d8d1719f234346838cd719fa1d3c16e804b086620bc22d879b0e8a20d295ac8210f414ace3ab809f00d536066c082651ab11d3e68b8cf91a1a341c6878cd719fa34041ef81db05ba03ac0258087105e1d3c3d052b18e5a06c426f84e50a654abe1df83c1255b174c02f8204a55700e417281431ae94aa62c3801704094a9e2d883fea54b16c48cc52a38b761022950c6bb09a219f294fc3bd077e041433582d4a53b16c4942529b945e0a745cd5181822e460433e4d738cc20b3a6a0cd731a814a6600f8126a1eb16bc34b4d75822e43d44174d739ae609c46ba52978b76012c20752958072045c87a81e4a52716ec77f52918b8e106a947c65901e21252946c03f09c603ec093528b899e045a944cbc1152a0c9c5e6528790821e7a942c04110094a0e2d98400a503195c33e527f8cbe459a93ec3bf07760d2a93dc3bf0782014c0fe52258c46489293cc4850add20ee1da86db107549de3e287d8a4eb1d040e382b7238149ce0ef81dd052549c62f7864e8ccb19a4332526f8d3e0af419182fea4db02740df8174a4d71a1c3478bd4a4d3121c2b7526783a2122c2b751eb815a47aa932c72f0c9d498e01782230b560b9c930c06d222344440f2525fa1ae0fc292ec1670dde14ca92dc68b0da1496605780b1004d495e8ce83cea4ab1ac418d5253891a15ba928c1cf249f0d24895524da1aa4752925c7d1107d49268338e7d043e3fc2923c2231f6946d62d683f487130e248da5245a48a))) (q (ReplayFast.packedGroup 6 0x108c25c8f86884709f425c8f32881b12e4749408380520044007800d1a46020c2eb840d1d223a041388e84881b16042bf85990afa0f8c3088f871e6219540ea82270f723dd40258c69256616ec3a28797081a108c22d84331ef11ee620d84f5116e1ee47af48b7844e195407888b704911ee613c82651ed23d043cac35d05a518462bf8d2d04fa3ccc79586111e4e1edc69b8f288c23195463484471e5210d4219851508b610343fb874d09ee1242300d0f705a10f8604285ff07c1175e70f8e1304fa37ea041c5810afe16642be80290022003c00680ed0106195430085d71c7237f437b8e2d0c22206442f8d330efb0b8471482d30e8f0d7430ac26b1c49184624b8515086a34dc71945d78caa03b41f181d505e2184470785d7092a125c27a8515083610d47038e090b7617fc28b857b1c1621043be867f21f21bcc88645d785e20754411874d10321e8c42f882f0cfe19f42eb86150af51846178861110461e0487c80a118d1184613e865501da125427a841b09ee39e2300c0ed0b0216642be86010c221d1c1788d068e8f195407685990e8e254417087b90f292546696857f1f7e254440d87f518d2111c7de843308c2116c7dd840d8b76012c2064951892e145421a8d371f791e564318d328e8f19547e182e10e8e218c950474781da1ee2308c57d0e8e1844103822f04361e547e688351f291e562c085990dee470c169821b045e1e5237bc2ef0dee05b4431877f21f11e5669d8305248518462be85990e8e195407685810afe0f8c5ee82ef05d20b441698d410ff6208c4278495092e13d428a841b086a350c2dd804b081a17744a88c6908421e543088fe09a873f3c7ee835d04d63e726a0c2f90eaa1de469d83051f9a3f14135835d1f3134ee7ca826b1f1e0d747c44d338caa4a823a3c2f117b9180630087469a0f089c0f287a10f731dfc3dc460187c619543008bdc906b0c1410147798b7a48b2300c2f105de0ba416882d31d5e3a7c74e82f9060a0d7474a8e9703ae16f410d80490c02453a3a3c74705c20bc474d47478e8e08b41138e988e8f19540768145022e1de43bd877d10321d643cf8495105e13d420d8ce31d45020e2c08599005200440418eb11c22089c3a38d331dbd1e9e2dd85de8e8f03b475882271e3e1d1c68381e48e8f0bac1698ef706ba099c760408381da1604014801107c620d47f98e7f03aa089c95590931a7641fc5ee82eb05a20b4c85182f9060a0d7480890330b7a012404181f10f4e1d1a69dc227005234ca41ac83504fa38ea41ac00f04fa20d269bc44718d120d669680ed0afe31a47f484471fc610d421987b70a2a116c7ef84f7009620d46fa84929a5b114463443e1888e0f82693c6171905348e6918d269a571e0408b4d279f063cbc13e8e8e9a472afc0a28e7d1c6e09f47064d1d88ae0fca283c6b30a0d1ede2bf857d08c2106400b84328f531edc3d44d19a22e0fda684c7a70f39340628f916699fb00f48da4cf3a3c21dcc3ec4ce983824802673c0f10cb2125a659c73f079d30462bf858f0d211bde26286550ded300628684948ee31dc4417442b8a2e10aa510c6430bb91d6e14e82ad17310f162dd85dc85ab13ac093409998020792043cd41077e0f0404c808722a608dc6798ce905aa1d6c1e2803d0062337a1e2c3bf078217241028019001a454c11b8c111ade28846a78d47078a337c0db81ab0776037c68c8a2694430efc3d68d4b19be0ef40db81ab0242061406f8d1919fa358c22a8a0514420af450a4c1199660b5c1628c10996716b41df83c122a6081c0f287a10fde0efc1e085c9040a00640068cb3024d336e601832d18850b566748cf305aa1d6e6a88d9304ba33c46be42d5877e0f048a982370b92081400c8047040e4abc3ad85ad007a0b5466d8d2d19ce07943d0875d19ef052c6714ce785ae0b1469342d5807a16b417281e50f421dfc3ae84cf028e045c07580ed05aa01b467342d5877a0efc94f82d50cc237b23adc3bf0782454c11b8207255e355466f8d1d0062050c671875b0efa33dc94582d9058a352a67bc0eb01da352c94f8d5e99d333cc1df83c10b9208140239153040e08dc9578cf719d216a46808d5519be3474018814309ae338c86b83f49a0334040a5814719b534062d4803d05ce07943d087ef0eba01b466d84d707e933a66a88ce91b2634ac2d582e7005e050c0f287a10eba019c0648d0899ef33cc1df83c10b9208148a98207046e33dc6a885ab19d200bc17381e50f421d746c980471a1203240a5806699ef0efc1e085c9040a0064023800d22a6081c11b8cf70b52340401883f51a1e1fc43d18d1905ce079268ccd47019233f2680c5a91a02337a687c03107ea435c0354d0d8b523406173860d807a183267bc4b3024d33ce1df83c122a608d46a68d9104ba35ec678c3bd077e0f0412a92a904a5021e04c808719e216842cf8d5099e337142d68d66810f02640438d4099d706140914ce58a3e12a2671c04b00d9335e2c78692996712cc1fa4c2b801a00640934c119b6a09c46c7472d99663542306c77103c9021e04383bd07820b146a58db50c1a161c1338d228c1b0ef41df83c1040a005c1338d74858b0ef41df83c105870b3c166858900320812043c0871ace37c41388d9e810f021c1618cb3255e00f41628cf31bae49ec11982071b760b5c417879d0e92) (q (ReplayFast.packedGroup 6 0x15643864f2b839e44aa324ce9b0166037c1a681a70392192418d4f298e5e1b3277bc57f0afa1ccc71980df119a02cc31c47278d3e1c9a76fc0311dbd3bb615682a916b53b7e0358ec1a1ae214274dc0b305213a3e6318c610cea2f4a73fc399188939f6157829f17352d765bb82af16b939e614586389ce33bc421f8eec9ccb39947ea84471d41399622b843f1d49392e22484511d4138d62208ef49c6706940d780de9a6742ec86284411e3d220631c88810865337e018804919be34cc03545e18e921aec2f04e3180aa1062002c5bd0bba211c42690dd0fde00141f9427583b20fca139ce3104ea09cc7574e319d3e09dc7e94e1f88ce441a5afc57f0afa387a573cb5f073a2b9a714c1c901bd387e14582011c33005c12b4e178516095228ec73b0a391dd62cf87749c2b1cac32841fb817207ea709c1c723811dc62cf8770980300dc600474f80721d3a708d23d246d383639c90c282b311fc0ac4e0b8e8246fa43ad27b10e937162668dc49a9716846a54751806e1d42703c59f232937ee1de910a91770ee445d4df7815a47b20aac155239537c60e391de9bc316b46f04d6f872235ba3bcc21b0ef10b1e2d982c69bdb07048f0486587ba21926f3c4e324fd378601e83f2819b03340678dfc9bb70ea41d8815b06e9375e2cf88509ba7490c10e822b1c6d372626783f49b8b16a41fa4dbb8a3e10d26dcd1d504a51f3635987cc9b6b170c2e287349b671a7c1804daf8aa6482220bc05d082d36b611c807a9b53172c20c4d9f8e661cbc09d85051b2701640dc4d91845208bc9234d8f824e06226c5c1c9016206e26c3c5bd03dd36166c282df05ba3dda6c2cf5b05e241ea6c0c66505a5233605a81b89197232c4668596966f07040e381c513352bf653a810f166d2ad657e8d8117a2042c55a4d81822204345494afd94d62bf40878b109afb0af417b4d7b8c5e165a6bbc72b08e135d630c87390c8d35be15791a09ad71cac386451d8a7a1b6437f91db10f2064428e4d6789ee4a3a6b1c05300e9357e33086928af30d7418b442b8a2e15e42154d598d161b326a8c7f90f4119f6262867c9a97089c0f2477b8d160ec23acc7590ef51dc601e87708493089c1244d4384664582699d0dd0ead184625e843d0c2134b602492609a570c141674a218b420884510460f8d76325a2edc60f0bb5348e9058efe999719dc6654cf9803e04823dec7bd0fd1337e2de8049043607ba600c44107e525463858698901f203c22e4863801e0962413c05300f1208628b8ce68f7b1d242ed47bb8cc21e5607c82d28f2319843ca477d8b664a123a8c44107ed1d2e2c784b08e8f34ac3f846f78cc20b4a324c35d074d185605691e88b6f4514089457b904e1fa22b8c497079d13be36e924b243913563a083c8892f19243ef446ba3b21bf2203c3eb2259100617881e487c7015420b43738dde059c1b942ef8ae20fd2164c1dd04790b1e26f840083b3482c2ee40e98d8208642ef408381d201040218e131a8622dc04182c705d238ac1778e2d1a9a337c008800f091e13bc0ec8e33086610d429385570a4a155416487471c710b2616683ab06120c1c1e881b908d61cd20ecc0410086384c16382e91c560bbc7168d4d01da19540148011001a0f8c0428407104620743a687bd100238e42d185ff07c20b240eb81d91c4638941828d2305990b2622d800b059215ea203c0410086384c16382ef1c5a03b432a80111a9616243be8e38858f01040218e1301da1954259800f001a38e416388210ea2125c24a851509ea10d471983e109ee116c69942c7808238e42d180431c2603b432a84b30052003c00683e310c6135471a81eb1c6e0b1c7198407092a352c27b85c71c61101e22385ff010a20743a6880107c2116c4a3874b0f220b262db84071a590b1e2a7843483d7167495040e984fa03a413c80830082003c6a889511ce103a601482c71a8616ac45b84b303d60bc404186550082003c006827d04ca185433e8e6510be218c07488190efe0b2424b849521f20d4c28a84f509ee05ac0508259086a392c5e3841b0b96450420b461589660bc432a86150f7639941648d5106a6096230ac77f1042300408b45fd809a07ba0f5c041008607aa163c0830082010c00780f101da385c13c82651c32254470a40838082010c04180ed058d020e020804301060b1e70981eb84fa387a041c8b71a8618542c386550966020c020802907c61bdc0ed82e11ab238cc0428d4b10461d3440c87810f7a002c42f8117058e051c67c8e2b1c6e07ac2d18e3883d7161c2fe857b0cfa07ac35b922f1c45356613e8d5e8def356437b8d5f84de01047304d5980821bdc71c442b810a11142154d4b896601040068d4b09291bde13580290b461bdc2c78041002209f47128e290f2a38b26aac7d106b1185630a80410c16354613e8d4f84ca393230ac0410c1618526a5c4f509ee352a6a6cd4d05be0b847094d4d9c2e0bc471446158c2a38e26a5c41b1c61350e0208e3b04fa39fa2bcc579092d35062e384189a770d748a64d33882e38c2696c4191c61348e1a9835d1c520b841644d0786ba0c14166495186ba096245bc08307f51ee635d85108c23145c65344238cf6185c2ed440d84ae161c10043f98c1610d2041c041008616cc1fc85b1010612ec206408181021d0a206c4230819175e0ae85368847) (ReplayFast.packedGroup 6 0x3c7c16f8edc9b5b16042bf82711d7e09bc12c8f1f003e0b7c1698edc845708ac5a54bc584da09c41378ef496bb0af480e49d590e21bea4dcc63f0d8515e61548a0c84570ac44ea40cd85560ac44dc40058e5e09cc00280cd04562f148958f2b034e275c5ae8579047a0c642f68b5a8af315fc2be872f00a60a2c70b857904092d6e50d82b116b52f16115800516ba2f142f685af21a21afc6d64ea1957630dc19f8c709d2f16fc02690d703dd2f164eb8bc5047936b662182af192d2d4e2bf857d227a3dd24efc5830b021cbc41b83190596442c18a47fb9882303c1938ac48eab0abc1588a288d7b0abc1588a2e8bbb057c554422b819a00148a0872f16a62d0431b828110da166439789d71c222d745af822b13be16f43fd8e1f1e4201346c390dd108e17742d986cf21a21af43aa45dd9c2217741578fe116ad1fee0598fe501ca20dc3fd4211845608447c94c1f97720a745314a1b9436307c4d083231345307e196833913fd286e50d8be3064226d24f0c9e105622dda5e2c28b23a92d7691d8fcc96b72d6c5f18bc5065a2a6a5adcb5b06720c8c5534b5b983e0c8456f49db85620aac4ed475b8eb60abc158829f13d52d4e2d791068ff72a0c5ad832716a51ea611482111c451d565ae82a705563182002c2730afe033400285b104721ea41e889d716be36b48cb8e1f01b6066c7908345174e277c4eb83d10e660a0493b907f1f9e003c008803f03720964926813f074213d402685bf222a1fec3a287550fce07bc75082ab19322c8430e91e893af3a5c7d047a9819a001411c920e800b09cc066857f0afa275c1038233000a02fc0378e1113be4a2c1e183d10686465c70f80db1e42013490487a9253f0a0424386388f53361c15cc7a9057148264ef804d1c2216f4139857f0afa1ccc14f92090c7e361c3d587f9253e18e412b845b003e023c20881b909ea04fa94fc7331f9e06e420784f509ee04fc0818feaa32f15fc2be91971eeb3dd4072528b819a275c11989df1c22001403782070b324a2c06689d70466277c94f8e1f1e42013470885bd040e1664157829f1b0e1eac86e87f9108e2ac44af840ea53f03344eb823313be3844002806f040e16647f2928b8b7a31048ea85dd053618dc4238da921ba3c84862c04d1b0d3c9e7ef8f2705c23eea002c0cd218a001293fc54f23a53a8693f82771d421f94740527f9fb61f9479850c58afe440486282572412477a8e1cbbb053a29927f3cfe72385001606689d7000a09ca93dca63055a3182725c87d063500167f282330b32392c1e88ea71c2200148ef4eeda4fe3f6a002c73305023f3c00290b7008201d2725cfe52385275e13980cd1c963bb44eb920e9fc33844904863f21d23abe7ed8eaf08823f824ebc9d71c3e036c5d39277001e00fc93d834f192e2b143e692878a1a322a93fc2771d4149ee9048b5f249a49ea4ebce1101b61cbc366868d174e1cac1a2887524ee003c01f924d24f62dac5f08c83164208544eb527b85563cbc5a48a7d02162ba2790cea304ee3f72776ce4b218a274a4efcf9504ee3a524ebc1111e41274e4ef82b1053e0aac4e9486d9dda21b415782b113ad392e1398e4b241e15fc2be91970c720f4405a80e4a4ef02cc1e888272185392e7f291311dd92dce52382a916e500160028e4b1fb6112c7574005a4ee09dc75080051d2949de7ed8f95000b085400252619eee18e28ead1d524970abc14f8b90968b186430d8c7296832d14157829f05562d025d3d21f16d60a645d3521f853e0aac5a1520fa41e487a066c0cd03a23bda923c16706e9470664c861d18dd2d168e08b5b05362d1291bc05f040148be71182151c6d487e5b582a71881483e15582af16a947a60508eae819b03349078a3c819b483c06691e91d4d3cbe797863f1e61483e907921ea45b18dc4f6521f85620abc8988a269dbf012476f520f853e0ac486289eca413384431f8fa19f42097c757520185560ac44ec4fe785620abc5134b7596ea0aa452a4e9784ee098474b4e3b9a9a38ea753cfe704ee3a9a7f1c73f038a3f8a7a0c72b1e8147b67e7834d05960ea2665c675199547a6246863723bd3f3e0d78fcf052147960b3815d075d277e8f289df053227e28f2c29d05522d128f0ca0d053a2e128efca3d053a2e9a165c2cb0366487a165c7330e5e06e4165831aa3ab310414d8ba6a3971f0c3c44a2d97a60a6c5c2475b8eb628b414d89f8a38728f41568c40a3830a9c14c8b98a37f28f41548b6a9ddb3bb443689de94c3298430d80a1236b10847884a5fa34e297a505d1a71415459e30d80a11d21454e15e8db2a1f318dc87c4f77890e3dda8a7c10f0cee3e1431f8f86a28b17b436951419e5601ea896c72f0da54436007801700f143b687681b880a3014c028831aa21704d416951078da2066a87ccda9082a005c05c8d9f23aa0d8c14850d78f561fe488a50c58c6e1232861c07920ff1ccc00b90b720fe3a6a7f2d0c30c823f92861cff10c863f9a852c44708b9428e39786cd0699424e233805f083141fe1b191d49fcb18fc7f250118096343a7f4c50d22293f8e91f927707953f4e3a2840e9eef07442bf857d214a3dda7e7c363011e47527e2c36304b13efe39982d1059e0d7c07e81b89f7b06140924f8987420b4a440c46321d2220277bcef71ef306cc06f4f7781ce3dd605a86389e83)))) (q (q (ReplayFast.packedGroup 6 0xa745a14eb78d3e3ada53bc2ab053e29da77bd0f10df53bae15582b1133938ee71d8aea96f32de41548a649dbb3bac76e8b049dd7042c0868bf69dbb043c59a4ebb9e6609bc74949d58f9605440d1483b8db620ec33a89d49d6f1b6c41d89d489df0edc2774e49853e0ac44f24e47868a1b3a71dc2a91399278615589e090f321e471d4e1f9c8e0a745c48e1f171d391e50c8a251c3f04bc8a94b7796ee0aa453145798af208aa6d6cdad1d3a097475d4dad84de097c7cc4d8f939a0a7457c4d85853e0ac44fd4d79853e0ac44f34d09853e0ac44f64afd82162bf2299c1a50a65303e55b82ad13652d7e64b8b538a1e320a54fc78702ed2a361a6823c93bf04dc257495f835a0c6a3fcc12f1b6514d629a852f02c2456a3d5cd851e4d1bfe1578bcc8c93154429a42b9847e07d41a6824283ef21648ec86fe81d7042c0bb40058b021ccc00282b91e4209c413780eb03ee01c432480b30f563cac0e7834307ae3efc54a8aa11dba0af416e8aab1d22435487547ab81d61d5e3d28ac48c933c84075857f0afa18e432481cf090e2d4a324c649053e0abc5444649956e0a6c54641f79e421d5c0c78005057209c412e80eb0eae07dc137826d1e421cbc54f823f0bda19223d2c2af156117f67e781b880cf444403341f78c6e090c11d85af03ce07dc14590331c8e36a48129263009640a21e2c5bb1b6104d601e83f681d73c840758637050217f409a800504de09c415c82070b3215f42088239046638c475b83c51e3910460598e2081d717f4002826f04e2075479082b90b0215fc2be87330c72116c05a875700de01c411c823323aa073c1a183d71f7e3adc78e8ebf16a63b742de825504ae387c86a816300fe007c7838121037204fc1ef804d1d2213d401c80eb1af210423abc57f0afa18e47bb8f208bfb3c847958135000a09bc12e8271057217f43ab823d051607d48128c41064e303a3abc57d0c6e3cac3ab8e310502081c2cc85af0b6208dc75b8eeb1e3e3e846844757848608ec2f6828b03ea40946078c410652325a2fecf211e56475209ac00504de09c415c82071e4216642be829f13be04d435b85ed16be18dc3ab82331c623adc78e8f070b7a1e942fe47578bda2a7c11f413593be0a7c002826f04ba09c479080bf0572081c2c085990afa1ccc09a81cf06860f5c6c78dad0c6e02cc7df875700de08cc7188fcf03723adc76e8f070bfa1eac86e87f90f36392416e895e9c931ccc0f2803912bf445474884f5109f03dc09f4757840e16642be823f1c92079c14590931c8e40c4814802f009616ec03587570ebe1d14427895f252d36b6002826f04e23c842bf857d0c72121c7f24d8f839e08e477b42cb97b2469c5ef413593be0014137827104da0ae4790902d218a47541a680b3047e01c4157826f04e209b42c285830e663f9477a8bcd01ba3f3c6d691ed03720b2c347870b026a363c1d350c59e420ae411990c5220d40b611c8235220e1cbc324c6491de9336e1b481b893bf0ae4397914513bd2a7e1458ebe93bf3c8479582af000a09bc12e82710572277c11e8b5f051607d466d902493bf3cac2d88a9f046e277c66d8eea93bf01c42c2872f063206b44ef8b5f8afe15f48448638953f3cac05f82070b3208ec0f391070c6e07dc14581f51c8e36a48128b5f153e40a481681e4a20f15fc2be9260a1f3150c381508983a249a2772c10103713b868448eeb1dc210fc77250c583ea0d32861c5bf082141fe21f8856a05b012c8894fa1807a00d47804f21800a0ae47d0857f205a18dc1388ebf04de1d6c5e2825504ae43541ae800f003e3b748f081211e4140b600282b91f4215fc2be863904e23afc137828b2059342678382e70bfa34240f2502da05a41fc2468f14a0ff41fc03e8239217e3f9a83fc0cf147940b675b857f0afa18e414082070b32384411f8e31078b3c1c86290dd108e0f1280ec13d06313e867d085af05622f146d68a029f430ac414f8bc504de3afc1388fe71c2248b410385810afe16642be87330c720a2c14690bf03a608fc75b8fcf068643e47df90b71e0e3b7403a90c51a123e827f2cf1d0c863c527f0c03d03c9393600c80749c8f39341458e469c9308fc145902d0c8640c25afc02f007a39222fec5bf0bf91fbe0d3856e857300143f7920f1fc209bc1388ebf16be3adc10481cf232e3bdc70f8f07009a16fc1e180bf0afe15f494f82b903dd3f8613782711d7e2d7c75b8209039e465c77b8e1f1e0e01342df80db07ae3cac2cc8733053e07bc86e879b1fc2487c93b8fcf1f4206e41a783071db93f865af81cf07ae3cac2c0857f0b320d147df8edd1f4201e48618e189f4300a401f81e51e430b747484e6783820e5442c4e2183a2037a6a6c103095d26e60a992130dfd21e66a68e2105ba399a0bbc177032205e23c4c6750e721e243c6886910f23c3c381871d1371361e43c86fe8fdf00143f7820904e23afc1378b5f1d6d1fbe4368f211f421fbc138826f04562bac541810b1d22337e09284e923a51fbe79085b30b5e274c140859904e23afc13782b11c223c045af8643007a3adc78a8cdf0b7a01f470f8f07009a361c3d590dd0ff21fbc423911507ea142477f4fa190da16042bf90d5045609c475f826f04b2003c00f82d31dba0b747489121024d3dd689086949e432f141158dad84e23afc1378dad06ba) (q (ReplayFast.packedGroup 6 0x1e4c89f81d322f20e8476e883d025e030c2878b3481870ce428780c290ef09c41378e90818729546198cbf0aca030a41ec50f18351e4e4319141107618b431886370c3e44fc1bb887723a614e42a7842f11160edc34f812f0f261cdc41e479394ca2cf46638cbb19a2029c0e185650f2603aa41ec675107a27345958b311672027c4dfc61d236920f60de89e71946291c65b8565014e20f2445cb0b1842305439b89dc90ef3b74665883e90c720ec31681d310c645e428789da90c738ec1cb89e30e6e19d44f38b72907f049434a8eba9077222c0e783d706ee21dc1d290d510c6450441d873d0c6e187c5e08be517922f6c1db869f0c321b6c2b28bd9107e210c5c6912117b920ee445887710c6450489090d5074a073c1eb83770e7a18dc30f8b450a1e303434f8c75190e30a42b2883a90c743540e783d71e5618c40c789d710c649da43bc877111626fc4e249d19f0609c479749cb8216043c58449c5938e073c1eb83a10e7a18dc30f850f23a631d46068c2918d214e42a883b70d3e055464048779116073c1eb8377222200141d788770c6e2f9457f891717b62f542878bdd17b2469c24f8bde90ef0014316888b137e073c88892150c6a18dc39789c50a1a474c790853910ee258c647849d17a921de0e783d706ee1cf415582810c3219d470689cb10ee1f2491f8e971fba09bc783449f8a9e127c92e49cb960e279c60549c5824a1a548a78c871636186433a810b1f0d26fe44581cf07ae42844df89c5138f15648e949c5a1420aac2878b64937f0aac5a483770e7a0aac5748b6f13ba2d82445c88b22821cf415886370c3e26fc86a91210a1e474c50b8a23149a290c29c8553076e1a7c50349bf911645044df83b70d3e44fc1bb862d111645045ad873d056218c431b861f0a1e474c29c8a0b13fe26f44e389c9138a27442b2854f0c3619d44e587030db243c2505c53903a645e41d08551149a290c5118a0782aa294a4ffc2b113fe281c5078a09140a153c50549ff8a720ac408589ff0a9e10bc3c48a5114c2292a3c4c10b037a1cf415886750f12279c0b98153148927fe52c81250d2a186433a8f86937f44fc1bb81d3056226fc8bc850f142d26fe15889ff0e7a287433a89be93bb19d44f3488d84b2275a445c2b1055618b4002888d11162f5485f834f05620aac287850d13b6374c4ee4837851620da494d23b247122fe45f832d125125064a182af1325225644a832d110d22ae4a088ab055a24fa4a0c2af0562225a2bcc57912820ab44564579855e0ac444c422b84560aac2bc40cd819a38ea4f0c9e116ed278e5bc82ab0562278a4edc9db16e914ee1c6853a9f13198434c8597004a3e22934c5c30be920ae0e0838d07951b762c4858f0c7105562b281550dba20aa787c49d22d91e3e0b9878f1e1d498e0d3850281870e040615261834a0f5a916c6870e19487e2a7856a9f0b18ec7c3863f242a3e12415c82b107d48562e185f0a1430d0c7954d7b8c6635ea84dc7dd0f860bda71ad0a11c6a426a909cf7d096e3dc2904c1d3249d47b62a79126a3d349ac7a04e938222027474951d983ea04f487b866b0635127624e91978a0613fc09d8418a2a70fac1f384fea28b07841f5866b0b2d45061a1921503ea20da89ed0f7069544460ef81dd1d35442e38586949ba7127487b42299ba608a4921510797220a7451350f997220ab44f650c586622f8a4efc50513be13fa849c08b04ad32f664d8c870cee2f925f6ccbd0cee2fb2404c8091bed3cde0f48f3695df2e842878ba88e1f043c0868aee800b1c3c9338004a05340a45d990318cf22f8a816c6791f0d40a633a8673170140961c9833f10b13f962a186790e0503ae05080ea9f7f1f2418042999f7e0a9c14c8b909f7f2d0c14d8b549f3319d45a44f7784ae022c06f4f219c62106402c80de9def08841048e44907b1b640a9883c96bb08b4109821f1f251c3e002862d16ba1c3c75fc29b13d91c3e3878b5d144d2e3639b867321f12e1e2878a2896bb001438782ad053a18b45c84a1f8d1e3d024cfc99f0536269a50ac29d16f9284e086817693e311dc329470f970e280c0028f211eee2e1c51f8b87135200147908b87223e1c3c4f890d5074a29045198581059e18b42bf82550c3a284c50f824716b927c60028b87227e18b42bf8ebf148244fc1bb87370cea28cc4f389c2937f26fc50a89e78142042c7cc470f970e001431689ef0c5627c42b28f210c3e279488f90bf227e279c1a48377076e27ec34f870f21aa0e944f48b8d13f91c3e0028f21170e18b44f7899f223e3bdc85f834913f61c3c4f24ef7800a18b44f389e50b0215fc13b825f014226ec86a825513d20b3c5ae4eb782163e825c3c29d000a18b45c38a8a971b1b6c39b86750c3a3bda5c3c29d1e4200145c3862d217e0d245d44b87853a00143168b7f053a0014790862b0c5a187c7df918321aa0e940e5837722560d0c5cf8b9d17562e1c5c685650c3a1cdc33a8eb69f7f0a74002862d0e1e2bd604f809b15e91c3e002862d1f7e2bcc002862d0afe0e5c085870f1d7f0e8412a89d79d7e275a387c72b1d0e1c4438784e902493efe579810b173a2eac7d0c3970e6e19d47ccc61d0a9205dc3c787029eef17ac39783490da53cce4f6829913b13c86002862d1e420aa414c89ec9e43001479089d89e4f04f418d4f218c5a) (ReplayFast.packedGroup 6 0xa7414d8897113245b45c3883f8d0e3d023c7c78f13f60ab45cd478f853a0a6c51742618186098451f829d17510986061826114060a745bf4261874a44fc06183a1071242fc1bb878f04c20a74002883c84c31c9c89f80c3074215e44e389ed074a2bd409282610a1e2bda130c10b1d060984748478f863a274c8f08d8f068606f40858e1f0f961f1c3c687d10f1e0a745128a19048e054415e83548f1f2e3c4fc8151013605c2393c389018600143c7829d0e4e20f48f047278f1e0a740028727107b18a4315872f0a1e143444e889b146e3c3c51c472787121e3c14e8a650cea1cdc89f8377018620f40b590d522421c9c2bc8a250d2a091c6c6483d8712299433a87370186363c4f38a468f1f030c1c4878f170a0014314862b0e5e23dc47c916d0a1e2e0424e850d170520ee4f682a916851e3e1c480c3000a1e3c314862b0e5e2bbc286890111fe3c3c5d1478fa27e0ddc5dd850f17621e3c8908d8e8f1f19d439b89e717591e2636c854102a61e3a393c29d0772187c8f089cd14ca274c19c81cb21aa44ac51283430db6387c3938a1889df0cb45bd43898712030c925438981860a7c5d4838901860a7c28791d30ab22e821c4c0c307120a7c3c48e7d177a073c1eb86190e720ddc5f184ef175e448457d854901d6487c3c68d87176d13be0618bbd176640a434a84ef0f4b43542bc89d68f13030c14f82af1722030c1c4829f227e0ddc28791d322622eac5d0855b0a9e121c5798ba5173a469c5cf470fa06609747f945798c0a0952277c1250e1e3e1a1c4c2b1053e18ec3ad8d850712143c8e9855913e50e2614f82b10c761d6c85f8e49063a44fc1bb89fd0a1e474c4f985390ab6153c3c489ba81870e24061862d1589030e1c480c30f490e26316838909de15e4888883b12ba47a241dc62d07122d7a2bcc62d0712030c93d84ef0c5a22ac2bc91e90c5a20ec156850f14a920ee316849e89df0e243168c97000a0e242779111107618b431a86370e5e25745ea849d250d20ee316838916a513be3168389018649ec27782ad14ca071481287e10f1a0e4c2878a55224227345238549014205d430e81531e36153c52e44ef8c5a030c1c484ef18c644845898c4d073a028430e83b11de913be3168389018649ec24fc50f18ad0e261c4849f03a245e4277449f8712030c3168579115647a424f438987124484277c0c3055e310c06182af0a1e30ea24fc0c3055e0ac45c386bc87130abc061862d0c6e00142779111107620f44a08c5318ca2c546278bd50c321ce40de839d014215248d3838918be127c612483d855e31141578b0f073a1cf45e689dd186d20ee15780c31886030c157883b0a1e316a41dc0c30c320abc00283b1156a049434a8f691f0a0e643398bd089df001431682b1055e030c39786bd10da15e44558a3113822f5430c839d14020ec419c90850a1a0d348ec8a2a8187030c89084ee818713bc31683a501861a5441d8adf15362b84665863f0c3a2b4241dc4ef074a1a54061883b17c62b8c56d86190cf218fa41dc4ef074a1a54061883b152a2afc33b863e90771864569463f9fe609bc78f44ef818618b4562863f138e030c563800509de18fc06181cf07ae0e84092883b14da2a540029141018644444608aa1157e2aec5558bd5057a19dc088861b1ebe19847c2483b824a0aac53c8a69150229fc33b81110c3615147c2910b1f0118fe277863f0186073c1eb9111159229b400283770c6e2af44608abb17aa469c56191e523d918fe06181250c7e29d45f18adb0222271231fc0c3152a049431f8abf022229b231fc695000a3e1433a8cbc89df030c31684ef15be29cc4d9913f03a642fc0df82a901360ddc18e8a8322822a9c54d863f07422abc41d917915b120ee0a88677022235f48e581708c7f18b427780c30c6e18c4570863f14e626cc04d8ad723a62b442a7861d15ba10bc8da463f95be2a6c570867514e62b64088883e89df030c31b861f05623bac4da89ad22821cf489f856513460ddc34f89a10c7e0e844d284ef136215448e9463f8c6e26b44cd89b70c3218fc8e989ab0a9e469c4d8463f936a26844db8675133626bc092869502223e1a061c0c30c7e18b464b479399a62f8c6648679107d18fe3c9912101861e4c002862d074a48548c18be30d2a20ec31f810f190918fe00283fb13a23e1431f883c907706148e947938c621e4c88881cf07ae20ec44687931076030c0e783d706ee18dc8e9854f18f62c8c64d8c71234e324a41dc793039e0f5c0618be322220aac316800515fa04944e2921507f627445b6863f22823dc44e7870b10763e124e7c3a117c618c431a8d6b1f021a5c7c4865f1ebe3df425e8c35057a30724e2c62d000a1a547c2921513a218fc1fd883d9ee220ee2668c848f270ac406189cf227e0ddc5f1810b0f26474c2ac8fbd139e459c5244793939e2f8c0858637149e299c30c879323a629242a78a5e8f27299c5f18a57024a1a5481640c39076030c8908792818720ec3168be1227e20ec31880c3222220f44e2888d874247a4010888c938b18b4590862d1117042c6378c9910c702847d0483d90761e4e3168b5e818720ec31680c3107a074c8bc8792907b030c41d862d0f26474c2a78b050c6e18c4217862d107628345f88bff17d62ff404d89be8f27143c5fb40c3907618b431b88632282))) (q (q (ReplayFast.packedGroup 6 0x2bc623e9274951341045448fa4937306fc1ce809b1371274602183fc88d70e3c39d846b2419064e303842e8323064c0c889d083331f743ec87c90f9e06641804aef8e56193a571c13d0f9a43dc5538e4a95c31ca43664adf8e521c1436646df8bd2178c36f411b8e8246ec1e441158082209a001c11b0006045256ec5c70be92b5e89581a921dd2b4e0168dc8854b167c6004159854a056252dc9d714b5297e3028a5e949316b452449c183862702324c6e30c911fe619687f888bf189422f4ad18c0a385a55ec0311b892abe0178d4a95571acc80e4aa78ba648da2fdc3a30bf513e62b084f8901f15944074a9da006082c7da446788ce36a2544c20f1ff129fe821903f08ae3b12530cefb14c2112422884391df115b60e8856c94eb1afc360906894d3004400c807894b73e5c52d8eb904ca3b5a532c5c30b6217d2518ca31099a133c7ab4a6194c210ec22590aa94c33c0421b8f108037004c00d807890e721cc8ac84cf096e3dfa04cc5ad007a0262340c5a90076135c8c3868081c3074424380e0949f02cc06f4a2b949e28aa42ec85d079d297e2e68e78940f16840258a0694bb29fc5ab8327169d296e7cb82671d7129669248a539cc2089c7db4a1d943a09ac13e8e2493e7467c42ec85d13e5294674c8f2302de3eca527cb5d1dee48ba525c2231c7928e62d5906a845f08bc51c8e371c4608647154a39947208941058e44947328e4735422f949608bc10b82231f25292e5258f8d04363f2a525c227041a402a524c5a50b3e3fc2523c5a10b4e16b485c4a45a0d6135c7aa4a39841e38fa441c8830b5616b482a4a31a0aa13447a44a2b9462397c5158e26946328c48648f8a9463089c1069002945f397c1128e26945b3eac8088fa88c233d347a88f490c223d3a515c227041e38f250fca1f1cde38b41078e40943f287c7e8821b1f1d287e1068227201927ee20a8da9113227ec2918d9e943b37fc1338dfc941b383c6a78e3894170a2c1c44a07805e444c0f249ff93fe42ec25c90b293ff12dc26690c68e67078439949fb9b52226400c84ae93f300ec26b8f908cd7012c0248ffe820b19ac08249f79d4e09c478a826f1d4d27d67d7827d1d9d24d66348abb0a1e31c2134cc9716a62b12131c6a104d2405c1318fb6892f1d0424b91a091f311e46fb44ab820612aa47bc2470c2922fe47b88f9190a142c64648998e5e172c8cb889886530ca449a43cf8e820f3a194c329067e22fa4f9c7410c8d27be1c883c693d71cac0af89a506e9279e1f5801507ca00944f2c12109d924d649a88d293bb180c231842e93a327446d949db9b6606660cc83588aab1554386486b953a42a4435845908aa42aa0f8c553228d013602681f093a7151c8d149d19aaa1f1a4e7c1a70ad51e261cd8788939b143461e4179821605e245cc559143e22e48b649c1838a06f44e04733934a009a02dc73300b6463c102494392862ac2082c105095d27162a8870c936b27144da8a2f0672269a4dac331066626d24e2cbe314020cfc4d049bb809a430a4dbcbdd0a1e2a524d8c6750cee2962151c9b1054627d24d8c9b1054a0a8462e49b1972e0adc5da42a394560a8c52d49ad90fa1eec276494386722f3245cc72b24590ca645f8329117124d64a183271269269639989a381fa3b924cfc0db229125068488ee908ae422a2eec1630bb9243618b82330635242e39f83ca91fb3cc41708fc291f71984168405b80b620f247cc50f0a1a31fa47bcabf1582142456348ab8c0a096a44dc5af242922662e58414912f069c7bc46398afa18e2447d0871ec20b84836486d867e0ccc54a482b8cc221b20bcc38d105647fc0bc488b8e661cac6da92150c7315fc31c483d8e661cac075483b8c0610ca2fec73305160a342fe47a5a40246fa3c9c7330af2424c882470f801a003c05e449f82020d7c166405980b210621ccc83b053a3cca1c4c60504ad098604781b881d7457c10240c381d6030c130829f15150986075883d158903ae3c980eb111a0982075c83d0e1e0a6c1c480c301d628b41cc9121093e31821cccc630732318439b8e8f1626279c62640eb81861e940754793907a0e245af40eb84c2073c1eb8377107a1c3c1c4888b19a62cec5f1810b0f2632e42a480eb243e1e142b78ccf100e11dc2438df71989222e41e838917c2222c590486da28a13c241fc397073a2f5a387c38904c2030c00287330e5e20f4485890d107e2be438791af0aba121c6b591210d2e16242c790de8e1f030c41e8389175a20fc57c8bb91776187443690d50af22e1433a8f750e1d21b630e8b99038a0e4c81287db10862e348908bb0907f0e24061883d04c220fc5dd886d111b07448bc486d907a0e240618bb90a1e2ec241fc389018620f45dc8bad01423adc5c2483da4ce098641e8261053a26a241ec0c304c22a2a393c99f053a0ab454442618186098441e8727107e0a7451f483f8186098441e872701862ea241ec0050eb61e3c87c829d10790986061800504c21d6c3c7886d111a0ab45be88fb11fa45b441f918915e120fe5c9809f02d60e5c085883f024a2e5474386771d2615143858e8c911b21b406182610f1e1d6c00289eb067e071439f888f112245b44f2838b07961f843c689ef111a46244dd488d8216028407581710a7214fc2a2814f13ee449c4f9486d818609843c7875b000a) (ReplayFast.packedGroup 6 0x21342128575144103ce2b284490c7a1202044c08907e9025e1788aae811315ec288406380c617542da40858a3e31b203fc5650ac20212031cb8100fe08c40f9806319ea338413e8cd880c71fa44098565012e112424184810196033c67f87e70fe62e0c2cc803109821604044806301320bc4689811919f502263f688290ac6022426b82f10132019428940898fce16643f688290fe2022421387b50ac61d142b2840b03aa1fcc5c18031098243741ee87250e4606740cf81a100ca0264133861305ce0b7c3b082850e8603cc3b187cb060207b426685110b8219c43cb40898ac61d142b2840b03aa1fcc5c185990062130486e83dd0e4a1c8c0ce819f03421f2421380650132099c30982e705be1d9418084cd0a22002c338875301121e5c3d98839050a07b208cc1191a21109e26685630a2509ee26b82f1000508c62cc82310062214489b8bac846333d4670803d226d07ce3f6883303e633d4677844909a603420f9c4cd0fda20cc2cc8097089203443f580cf1b39025e6b68bad167a033c6d3407f970201fc22485810b3215942b181f3008e015426683ef0fce1fb43a287f3103220cc2058b83172a03446e78dcd1ba2046404b41f380fe11242cc81f30fce13341f741f39736488404b411989ba340204bc07f0892159404b8d1f21fa1fa440984810c823522068c561172d025e03f8449167a2754320803d1bc21fc413d87ed106621043c090dd00c216643928561033a065c0d0827d01a21dac3b387690f5e1f243d8878704ce0a1430c80970132349426b86810a9619fc0ba85770cae046400187f9000e0d040f98230812f0bc4692407f80c2166439285650ac2065c0d0871b1ada00f42608bad167a37844ea87e70fe21fcc3c087451bd62e6403f8d3f0562191442d876f01a21a6c04b826504f210a42138d891b7a36dc69d8de280ff16142c185650ac200fc07d802700fe109c6f180931a3609946c44b998aca158c023805508163762260c4c117312ebe88b83f4973713345cd4bad8896346a5cdc0bf0b321fac22584491a352e661fa9117172b15842b1865509211fae2b284830fd60fba42bc5610ac6130432a8b9510ad2e5e37a854a972b445c2484b938ac6051425d851316f22e1e40c8824970b20a43fb4b838aca15842ff8424970336ac6b882711bf12dee2b2856325450216042842696f315842b180ed09252dde6378f7318cd2d76025840a96af139c4e84b3d8aca37843f5848293ab15945ab49bf805601aa4dcc3bf0d521cd24dbc69d0e5e0c0c0f3829691fb0ab459e48798916443a3d5c09307f102e602f80b88d7317a42f185968c7f432c10244a3813e02844de405980b246321daca9500ca280a05cc5d3083101de357850480b318b485f83bb227e074c8e9926714b62e042fc91331b6a49e487480b900b214e45ae863f24e601dc11c82350bd643bc0d983b5073e0e8412687ab0a9e128c26e8501177e1ae447e8c7118f6326c4df8c92894706cc29c84a309b2140435c887911fa31c45638c9b0c3a05145bb8f3091fb19d4564850d191d1eae88d8fbd09450ed685f862d077644fc0e991d314b62e042fc913300ee08d487780a3068608e41038db50e6a02e493c805916ba18fc14082590b1e1ad427a88fd1f7a446c5be83a5136e21e43d58e971e7630a455f8c85181a31d458d83b524de05040a4856513a926de4db8be291fb44842ac83ae8bf30d9491440778776074c85f862d227e474c9338a5b170249e405c805916ba18fc41a8259073e0e841b1836516f236d40d982890bee16c45be854f00ee2db47cc8b6e80ef296c874853900ee17e435ccbe317ca2f6457f8a0317be1ae430e89b88bf3078c47e8e65162e17e4519407780ee13745bd850103c62efc74a8dfd04263a625c0c0b7011e2de241ac5870afe17da05ccb8106ba0d8414982951b6a08d405c8834970319946c08d2b059e007c149830904b2182439a44a78cca0b3a251c1b3035e0114251855f123a45ec2cb84a7020d128e8b584f122f6128c2cb4b7d997a19cc5ee867519092dee5a48bd915fe2f7c54a8a0317b60194210809d1c11247648e8983133219dc493491d8ce6260433a891c96f343b48774b7785e20b7c30e8f5e96eb005c05b820321dd19ce33990308cc7199c331873496e732b45f3867519552d7685f862d03a60eec32e918d0d9616bc87a91790d252d5e6f087eb090118fe5ae863f16ad2d765ae8b5680b335042e3805900be43ba5aec27704e23ac25adc5c904052d5e8c68b570b5e2d4a5abd18d217e18b40e983bb16a61b2c32e869322f21a5a5a9d06b219e3ee240aca3316c2019455d47eb902a1faa32ec65d0cb61cd25a7c23522dd2d0e3728374967b071c59dc39307992ce608e811f22f50a1e05682868d4b1a943518596962b071c58a4ae38d662b8a598c5590ad12cae35386cc962b495c06b4b13856e0f3a585c4851ee52a7634186cc951315f42c0919713be12bc00c841884332a2454e822504323e2a08dc6210235173e2e78734961336d42f84a5594aa066a583d273004e45ec0298296960b082410e900a95fb495c06a4afb8cbe12a252ac23b0b9217c23aaca55055a1d5252aca551451298e1568a6295f32be41c5837b17952be68478bd094ab0abc52a47558eaa315a57bc6bd18c12bd657a8bcd07262f9257ac38b1cfd)) (q (ReplayFast.packedGroup 6 0x13dc83b440f8a4a064a1efc45b0a2a10ba004c4f70b760f7c35d84b90caa108c0048007081e1fdc3a287f51082211c3cc85db0cf51d0e3db8461100a00340078c2f0831108e32a85bb0b4613dc35d8495103620643a4885f08451c6e2d988048dcf118420c4427809613dc21384928db700441fe46c38b661a6234fc65f0d37147c25740d3a33a034a346c2b71411196e272910a8c9b147c6f34643856e11f44f94531814233a2250c4f31b7613c20cac65501da46020b0c161094214c206cc3af07ad034e069819501b118f639d81530a8233a2319c0a715e118be38e83588bc302e43e642e185c23ee21c1c57d0b121a620c8c3830321170605d85998cc635322bdc2530aeb022c13040d7856a07a4052862310c2473c06b420b84160834728454b94963fe2295c3450a3b1aa436944d38a4212a2260cb730ce62fb2252c8c51186009a239cab3180a0c845e744718bce17b42cb446f909e06e2234c1df14b5112625b84cd1e3110de210851c885b161c2bf85f28853161c2bf85f0884b1f345538aaa882717bc1a386d286af47ec0c342ffa2da193a17ac0f7007e049a151d213099e12ec85942a18afe43fa118c4f7252d06665418aeb02162d2a0c8c323057a1b6c39b867504621efc43882f50df606443e9826706ad064633a86db0e6e0af4191823110e21bf429c869f10ce1b0c3df82f50332064442c82f90d6e1f2417f87f9041e0a840f385d523a62a32150d1d314f5064619182bd032108c63e287cf13b507ce1d0915c83ab069c895419d8d4e13fa079c68d0d0a165a031c0f300c647240cbc4e5023103ce07985650ac231e423b913104620a842b480f300c619bc3908565033a065c38d854f03e60752150c4771b5e03cc2b28b18846315442b441d5988e329456581d5193907ce0f98bad1b9507ce22884491a1503ce0f980bf239214e42b084770ade44c48d681a901e6153c59882a081e711dc0f980f30d3631a20f9d1c90ac211dc0f9854f229228ea0f9c0f308ee452451b4179866205e2079c0f303e611dc6d780630cde1c840ce81970e36158c89885690aa230f458e8ac1191e07561ca81d483e715d4079c4d301e507562a3921113a506d62d7869081e703cc2b08477229243cc26041198b660fea079c4b308ee03cc23881f307f60464079847708e207cc0da8063089208c20dac47708e6104c238842d07d2018c0ea89490b2e10a432d81b50a0508c6238847309660fec66a82311b8213ec29587348463335432e84b3096a370c29287350d4e1a5a0f9c4b300c611dc2d985af0c9a04640f98dc70c7a15a428f8ac50af62d7a0f9c0630b6604642d78477089207cc31e85690a3e12dc6f441199b9612dc2638deb0a3e37ba079c4770546046407981d58a3e15a208cc06308ee0a8c32f872f22a618bc31982310b2d03ce03185b30b5e109408c80f31b7e371c31e81d481e703cc5c18ddf1ab618f44ea40f38fe61f9c3ff881301e637846b44119884a018c2d78de31be635b408c8da6884b018c2d9843685471cbc2cc850308d21702118c72f096611dc0098949080615bc0d3850508d22982031c4771702018c2a582a30ad215bc2a781a70352190c2f0823107f611c4237872f0c6618bc1f38503084a12944a485968bc3190c23b856f035606a40d3854b0ad2153c8a482a300c61d0c373896912ce17823a1c8a5114617862f084290e5e35ec2528502885310a439a84710d5610b42cb46e78c8611dc2a585690a9e1a6e23f90f31905190e2a584770ad2153c2b28c7508ee152c2b4854f00c615941fd8c67084b2e04031854b08ee15a421b851f084a190a2f0c5890b1a104c2f04481990e349c63442a38aca158c63b854b08ee15a42a7856318fe11dc2b781a90a9615a42a791ad229244c40318b810ac61a6c1fd864321ce11c431582a30dce10de21b84811b7d1b9e0ce81970ac6312c5948acf072a37b48ff89d28d3711dc2a585690aa2158c64742318462190a33fc54f0ad108c6259840300861324118851f09a212e469a4671899208c2321c4cd099212e46e1851f1b8119060078cf88c27129435591968bc335ec2368473085a06cc03b85968b8306b40d98d770a6d166628084ff03661cbc239454b8a9615d22bdc56f0d4e498a2a5c4770a9615ec3f785028af711dc8a4872f0ac2194426045758ac2158c644454b8a96134c23b91310ac215a48a491ad166214e4150c4c10aca15840ce871b18f230fc64a8c6d163e28ec3158395013a11c467487ab054244a45d2454b88ee46b42a5855f0ad1152e2b08477229213042b781ab07d615942b18c8918f225642a586a7165618ac36f87348a9715846408c930a1e2b0a260cc91098231b2269c477035215ba260c47f1475120e0b391c6890310e46e54437889610dc68844298dce1bac2cb44279bea102a212c4d10972466469a423189a234e20f6c26f1b4d07562b284391706120440987fe80c72e0403181ed0b6211dc0ea8d6d19fe18f422881f38aca2dda0eac59903e6346c31e823107fa010c0208cfb19b20bc411381d5155d08c668d85610ac612cc1188819172a344c26c8d15089a31ac24d8c6c846312cc2b188250f7107ce137827d1b4d07b603185b11ad237cc1388da083ab17843ce41a184fa354a031c063033f372c6a982711b2904662b285610c86120440888170fe6) (ReplayFast.packedGroup 6 0x54c91344838b26160c1f283eb0d2613c44968981119225f44c1891d0ff21b6439b86fd10861f1a211c8a912aa009400a88a508460c7448b8593003a160c2c5801522d619bc38586930d9621ec3da851509060d241018959115a230c45088ee915b164c2c1870b0d26007400a88b5114328ac4509164890724f42418985132224c409987c50fb2399c2ad88e68a2b245c211916b0cde1c2c2c985830d2621ec18e83770b22162c47088cb115a145449e834903c622d2470c917084645ac337870b0b26160c349887b0f6a0c741bb801d0b16145406c893d040a0d244ac88c311ca23bc4978907118b042c79b48c3918a042c46f47b5863a0ddc29c8345127a1ed4241c3e907d6120c2ab83aa8a2b14e428a87b490f745ac2c985830e161a4c337831d06ee14e401283e907d60b441698345090624f43dac55b0f6a23ac46b89910216054c17b91cb244d1ed63da86d911ce233c085909b1ccd1ed639d846b0dfa22cc43d87e31ccd108e48b85930b0616442c584231186232c2c9802505a60d741f388f10f6a238447a88ed04ca3b8c1728e8891db40841728f3c91c30fac27b88e111da0fac1728e8b04ca3cfa478c593004a0b4c1ae83eb11e2246c27b8f191fda0994817491b87ce3c247ef8265205523c61f388f111ea0b9c7718265204123d61f38f9d1d46097c7d548f187d613dc47082e711db3aa47cf826b1fd523861f58fc91dce099481148c3922e0f9c1f588ed11c222b427488f105ce230a478c3e707d641f427b907a91db108c2c985830b22162c46548e187ce0fac46288ad05ca230e83784f720e522b61f383eb1f8213dc7dd4423922e255c89088b11186108c45688c587ce0fac7ae84f71eb522b61f48147021622b2461c8b122d6164c385866f0a7200941f483eb05a6120c462810b11ce23ac36c846b11852316458916b0e1619bc4b1837711864834198909a918742fc49e48b1830a227a456cedb20e21104470442387ca0f9c1f5842320f122a6259802507ca00541f588a919d621ca454c4b30b26160c4a8443d807a16b421e8d19104122960c281208f6b13a43da48a38b5a3f8218ac6a9062912660ad836c87a7158c2b0849886530f4c19448a1a4a201e244fc025002a0482449d0fb0a5d222608584a48f6b009400a8cea88271aa420945bf804a00740108015094911b688483f4856b3b0403642198e521b42026c5bf00990846108821882eb0f9c1f4862b090a11b206cc0d9127a3cac3da80b3056a05d414b47b581660ad414b8015104e063a15ac01d002a063c03c81cf07ae296c2fe872f004a00748a09153027d05d6119818e81b302ec49e89671112036402c88df02ea246c491847d0f6a23b415a889310b6248c48d86211aea1574493489388fa029c40691a90aa6230c48c47b5911205d449181cb0b26160c1d2924f124e1a4c158861920d6156c48e4175911202ec2c985830aa6156c2ae869902ea260c4b4897f0c32027c449417587ca0fa40ba899512de19e430e8d3282eb05d41f283eb13fd1e16186820281b324f44b387b501b11dce2868be281b30164444809b0a7202ec44f914101b20ac476b81758c32248206cc09b02d60fa41f58977132a24cc1ce8175131a120c06c4175876e029c2b281bf02a605d43c28773025e234244fc8890136227c1588e991dae186447a81e3124d227e47888c512451ed649e8967111202ec02c85590aa20f941f483eb01361ed44c6897712de25fc21088a28f6b026c2ac8551037e14e415887b50c3625b44b28153014e11f406a87690f0e05d41cb89188f6b0f941f58f0111261ed44b4489387ca3c041f48f1107d61ed44be842112e5222602c80bb114200842c8889312e22222449d13f0042164444988b107422522449c01502d644fc1bb88ad0b2600942c186f30c32227c452889302521a64088902c81b3074c06c489f8a9e227c8d388a892e343544a44967a3a624f24acc0210b220e7c4a4c25914b5248630d8970918b0aa404d81e31d31230e2108920916f0e84930915c91473c3425b8ef8817718dc1f383e9017611d2438c6a722a5219e05d908c90c311044b4485f868a1aa418b81a707b121662be85890bc60bfa429ce651d5d213e008800f02fe05a23d7c1cf07b11d968f283670de108563d782770429122614f8ae481cb02d424480e4806b00d475280371fa900d601a803d1df11d8e304825684b718241b2825a84231d8c10887648f5f213c10487ae909f3ad41108e948f3b1e741eb484d8cbe1a6241cc30f19b5205e76e8a7302222a6a409c57f19ad20462fc8734849f093c318919a8fff0b94267860c8fdf04dc28147eb948e29247ed859b1fb11efe34186890b2d1ee61908b8a8d7b2bdc35e8a628f6f486487447b5896e3c5a1f7c25704a618241b841d987de16f40ec42158f6a08541108f948f6b3fc4104900e8f6713a47de47af842a3ab23cec1a9052d1e6601d83f28f2f02d405784328ed7167c2de82748ecb1d8c7c682151f951d8e1108b048c1b16b430646d38d4e1b4a3b0c0b3052d1be645b83fc8a071a9c281464581e62caa13fc6f910a61912001d193000509b61bb827f04da09ca13fc27f1f6e09e476b47538d663c9a34fd03b05ba3d5a33dd06b1db209ac80c40e98b7a03a22edc4db0d3d119630385250869023604684650861116e2a981248847))))) (q (q (q (ReplayFast.packedGroup 6 0x251414d83128047097c2ca81e10b0a077c49280231276091c80d8f9b057a0b7c49b90270a961a4a011c25f227e251414d81df202a0bec18e913f128a097c14d81e103be0db40ad88e903820f1c3f0839b131e15841b78937029e44fc4a288e90382249412f83b90046077400988d5024204bc08581a305063ce217dc25f227e251414d81e103be0bec123893b07360db41b7815b131e053c49b88e90ac20704492831f05fa1f841e342fba27e25140f081dd03be3fd480d901f05f624dc2a58997067e235217ec25f077207840ee81df063e41b4804901f05fa0a0c0d1454b83c207741a3831486df07840ee81df06de0db4394895e870b0e141bf839711b50e16489838511b114de5a183a68a631cec47e4519838a0cec1944387928a0e1c49c4021838e008212fc8ff2222077490c81df10fe0a440d4925284bb077c28c825d1d3e097c7cd425d84ba09bc75e451983be1a8228ac7870fb60f1a189c1dd1ff507560ea8312896b1ce430c86fa894b18bc180439b82ce0e6a24ac1cd0ab60622245c6a90695120e38187150e01108e1a4807a87d7188419443e98b7a168410785de87cb00ec1f243e7841e1d3a1f2c5b707e90f6e00586e90dda1ae21cdc1e103be1bbc1ba43719d9a412c22b905a86531d042b842b58416152a0edca1d141905d61d9815319e50566354831882ab026c742412d80620ad2094c1530a7e0e4429841239a663c4c85684471e05036687287a6817736b480940ab866a0d045f1401589161942005c3e707d6005428081a7001615aa054cfbf0fa500967bd8f6f097642c2010c6210c8500560059147001600941f2801507d6279401088e50b22162c2c185931196002c01283e5002a0fac4bd8123021a3dec7b78035896a3db2010c00b0042279c09440218016451a00ecb870929002e0058021025225342a784b324ce05d44ad8329129e2274210809d0039008609484b30ab2153c4a6895b12c625741948617004210844a780bb211224040ac889c803b0f9c1f483eb1e0a13dc786400b929a02a44ab88710b26160c1f283eb0016007401a88b311a2235c2ad861711921a444ff403590e20ca42c9858307ca0fac259850f0d2226641cd8992803b46242ac88b30906238a005c9570152007415d8155090612944ab801d057602a40aa848307ce0fac28081a70ade04b43da88710a7202ac0ed81bd08ee0edc1ed83e507d2108401a800b105a20c440587e323d603641968737120103664cc890f1326469c1ca80d882ab05ac1f391530e5e0fa41f58501036611d40d687290a6e1ed41db869d10e214e401283e5002a234c46788c711a21cf43108155117a0dc41bb91a711ae156438588c9024621ca054c3e712ae454c39783e907d614040d98475035a1ca429b87b5076e069c09688710a0e007429c84230ade499c23b85150a32233c4638887037e02a228cc95707ce0fac28081a70a2a15bc23b9267003a108c3da83b7025a21c42838539037a02ac05481da894b15644aa41db87ce0fac28081ad07d2454c394853712b502a61f283e9084200d405440ab87ce454c39783e907d614040d98475129d02a60a9856107b6002c416883110161f8c3bb91eb014e224445788950e6d002e0a981db1092146438f80f1251e203c41180a90156002a211c515065312944aa401d865200744ab439b8c2e27fa00ec01d0735035e03280d687371294094c129118100861f383e907d60082094c50b12a9008686084f72179007600e80210a1225542ac812912c60e6c48b4129803a008421181290a1a16fa094c6fd0f8a11043eb40218652255a00ec32908460fa40108989003a25ec2ac854f12d6262c4c2812910c225d421091a71de2261c04e9267114d218605d908902ea241c4538159130d04a61cd891e803b05ac2c98025003a160c2c8858b002a12cc094886101b224f448383d506920d14465812311de080c48f892f05a22312094c4b3004a0f9400a889f114204a47b14861871a247a224c4491dfa12e478140218042108c1c888a48043108c012801d0042005437e87c50fae1104430888509d2246444483e707d622a2430c16b0fae228443086fc91533d9427b8f669143009400a83eb0966227c25b81291ecd227e1f283eb0976133c84c488587ca0fac278816b113d1f5e1f283e707d6426427b90948f8b0f9c1f58eef09ee3bca27cc3b309f21f846f646fd87ce0fa41f5909d09ee427a194c32910e22582194c42322a60f9c1f58501034e0fa40d687290a6e009400a86fd065212942af8127030d12962ad88de8653454c1f383eb0a02069c34e850710e20ca409687b506021f143ec87cb035a0fa4394853703661cbc3eb83e707d211d4012801d00420054252896d12ca06f40a987371176240a37ec5590df91f5e8a983e707d614040d3856f08ee1a742838871065204b43da83010f8a1f643e5880d0fae06cc1f4872f08ea06b439485370a72221446788d710f6231a442c3e707d211d41f58537037a1cdc44288a11cce229689f893c914325e46fb8990910b2444482890910f7108444247b587ce0fac283892a86530c74194473781b20e4448546fd92aa1456460848390e2143c4b044238a720f941f383e907d60ddc45489170846141c8a9850110e21ca40d688b10a6e120c38584f1125a2604464897d0ff21f2c3c6918911c6) (q (ReplayFast.packedGroup 6 0x1e0c1198fcf00ea00fc13b8817074a12543394817916a205c0858b210562270a3c1c59706920abc1398e1100fa1e0c35d83ab102e051413b87b323a5205e4d482b115891d5e0858ac48ce71a5433983aa8dff205c09282768d0b0a0412f86350c6203cc794463d8c0e1cd22cbcfe7055f1044157914124a2030c3b081f91a863caa157c597047a07d4157892884e309c47764597882221dc31e828104be09cc11987610e5e18d431887570392165c12586ff0751165e140825f04661d8439580b300de01c41e084a50b2e040c07b868504ed1d5e140825f04661d8431886350e5e09cc1d886ff80161b3231ec28104be09cc74d919b03f207d46a1872b000a161431e86610d06376a342c7570502097c11987610dfe1cbc0028585021e19b434288a690ef1044061876103f207d46a18a9112510b2e57f8be517c20b2c5ed427790ee3a0413b8f3091731b1c39a48ad803e04fa3c1ca3f0562325a339c6730f06295c1588cc88f071e0c1588ccb17ed1e0e4d88a088ce719cc3c18a670562334a3c1c6770ce62ffc1588a0e83031e0c0c0817b11591bfe37f8be0916b2f841588a02902f228c15887fb9dba205c55f42af916a0abc3fd48b5979a0c8660183211561164e0d685930af5162e252858b012922ce050809f1385224615686bd136a0ce4448484da1d229823c2c5d10f091e3e459927115211c9e3c78727136a0cfc4268a1491671fec15682af056228441908a00855b0ab41578c0e855b269c1588ab6854f0a9c156483f8032177a3dfc7bf107e2c3a3dfc39307222c921f2c4cf028a2b4c1f287f1000e1efa458c327186d22be573839107262bb2456c13f03710a9e15382a9144d22a626b82f10c190ab65aa82ad13b109d62dd8274914f320c1578c3a84eb167c13a4273978a09ca452d107055a3afa426c33106724a6a34fc94318850b8634f82e089bf16cc26f884c9147228c45289a10222266a452c10d021e26f2451c9af1412042c4e448a18392056c0c4489f85ca0ba47dc44ef97c613bc542489d93ee27d482e48959d563fbc7d94891855a0ac45e9488981fa04fa34fc2f10d3d0d7e1af8168910f24a444344018b5600e42004887a476410a442cb850a2121ee353919690e33c8c742827d1ea91f4607987d090c31994168452d8a5a06c242cc6e302d10f6e1de83db0e6921260b1815f004d20c626f8118905b17bc8c6482b8392450a411c24b02c6477414a452386ba21f227dc4fb0a42148c39a805d08cd203e230917c9017089c306480989b62bea3f1c59d21b51f5e2d4919486170f6488688750bf20f5a130c3bb061a0c2c13088108fa71aa47234515968a4702114c31d1b2208a4517425d83820e3428a825c8fa316dc36847cb80ba10623e3c0371f2117ce2c085f28f8b00bc6d847c1805e083469647bf8ebe173a3dac4e71f791e4e00f82588eef003490b442b8fe62064215474780761d1c3f2475989ee1ccc6fa928e866b1d6419a832f15611d6653e833116a9048601f81208e6f17242fa411380da1d6408940038076000a399c4f7222904d645185ad23a204d238fc5a9230a04d238cc68b0e19144e02585128b8318dc1e085c0823711e408d47038e76152404e81788e032a9c3e6451389ee05140768513104a1d1440c91e6822f045c09b850086b70a1438f835a8dfb116482946fb9d323b0c16f8ed88dbf121487946b98c2e2172355ce272446393a352c10b1d091a867ab8f4305be3c8a269c80909a51a762d7869880bb01746c94667813a0532305c5cd0311024e049860b04ad191605382ad038e027c8eb84210c87035438c91f50ecd078631082af03c107de39d861d072607da08bc4ff0f9a1aac16840018002001c08b463d8e5e1b3a062c54f0ad6069c06240fb808603ec2708126809b435c026462f8b9208dc2fa45cf805a345a2e5c5cb0b9d002e00587be8c27002c42c45fd80161912238c00b08e103ce00580f285ff002c17f435780160d5a2efc00b160d17760058b388b9b002c8fd45bf80161b7a2dbc00b0d49165e00587328b2b002c45c4593801617720abc00b02ad16460058d7a8b17002c92c458580162f522c1c00b240d15c6005916c8aab002c89a454b801642ba09cc00b027114ee00590d8894b002c55440278016009a1aac00b0b2d0bce3ee87d90f921f3c25242658f961f1c3c687c10fa205c4179826506a912f66c28c1e87570eac86844b18cce1484258427184de09c478043ab84de09c478f42e185c23e8a095c12b07550fc601b83f0836306c439a43138b020c4a21ec4bd0879134e29e887a893b0e5431e420b8412082a24cc5890c250ee63718554873b17f417e42fb8d560bea1cdc66709a50e1e0e38b12870b1a8c54e437f80c636621bdc0631ab90dbe005828104be45ea1b6c5cb13f50c4e2c4882a82f307140bc42fd8c0a1e4a17dc58909390a0e1138a0680b7173402d425d838214ea10bc3271fc507a615a8f8b1f4a085c7134023804609720f0c61b13e5008e0f48023074a0a0c0f081df004645c417d838b12250bee1bd828383c2077c011917112720dfc48a41e983c2077c0119171070a0972011c25d004644fc0f081df07260e741c3849911b9008e89f81e103be2514011837b072224ec24c88e88047097c89f89450536077c01188f3050607a449b836f23e624ea141c25f227e) (ReplayFast.packedGroup 6 0x1ce00a8005054d00560398015000a01d41a48fe680eb42fc00a814880e701d400a800500e601f485f9131046a48aa03ec0c300ea0054002846900e609cc35e82ad0a1e1d540c08887047208d403e8297028a06a413b91790bba0ec20c0c005112105260028fe680eb0054002875b241242fc0e984bd0686229c43b80750dfe45e40a44075800a1d6c03a82728293001445384bd01861d6c1dd8073116a0a6c1544075874a0e7c0c888b4802b01cc0a48239002a08dc87789290bca06a456b887f04e63f3c2f785eb0ad6030c24c83c1000a11a41398075007e09dc0a38ac70d7e0eac32e870b06aa1a4412684950759052600a83c100e617bc0618273029208d443f90ef016e17e439a80590bd611a40c082af049a07561d381aba3120ea20c0c073029217bc00a805906990526039801500b217bc0618005047624a40fa878e802b01cc00280150472275c49488a500e608e411b85ef000a09cc880825306ba07540c04015802a01cc2f7918922421a545be83aa802b01f403985ef035600540028273028a052413b88a5024a474c1e8854f22f21ac414e8ba9174a2bcc5d5878916fd06ae03985ef000a24a485f87268303001450d829d09de060419c87b883030c2c5474015800a26a414e8a8a800b11c400a81ab00e612240598181000a0a5c2e4916113ae108c139448980e6275c2388181002a09cc5a0867507763cac0029132835706ac0c78181002a483a0d5c1ab08e2060400a807304e62d040e78f2b01be1b2405789d707122042238c18100e600540cd4423a21a17e44dc4299811e09620c0c879053201cc00a82730846192c0c083bb1e5644cc33a89d68847038c328910d0712275a14cc01500e620d414c81cf13ae095c8498862800b00149344181853200560c0925100e6005485f842900e6060492880c30846073c11c8f7714b5108e0c782370ec10dd62d7870716110bf61ba86e90ce50a6e2d7865d0d2509c62e4863e8303005414d807305fa0f040598423046e08e4037929d24321d84138872f000a030c31a86310b0a1b440c0865f10f5108e20882fd802a47520c0c929053609cc36887d10d0619841d88315030209dc0a384cf157d0ac6145823a85571d8410ac72f0da1066637486ed08e103961de87352246205a00ac0730bde030c00a407385620394039807a81d744142bd407381ca0ac4039827314d2443400d89d704ae094c2c383bd06c646cc10a80eb16821e0c0e7839f0b060662075c2b101ca443403989d70712193a072c0e501d60ac403982ab24e2275c8808388855722f4075429f86ce14a442740e581d622f407580e5070a275c93881df000a15c2072c07301d60ac40378273082649441d881c901ca275c93881df0e5e00143148f2905fa0e242b8801f0cbe46e2075c2ab056201cc14f875b08460eec295914b047a014c075429f855601cc92891d48537097c14f829a864745fc36786a904090aae15580731a121222185c323150d0aae158807313ae38440ef81d105560eec2c991d30dde0c2c30783aa861701cc13987b3221609dc24a830b0eae1f4a377c073053e2ea414f8e1100e609cc35d87d315160eac3d9910b04ee1254085830a8ceb182433a448980e6477a14dc25f053624fa1ecc6ef248d06661ec8277021612240cc415f82be06e407e837485630ac4039883707320ac403982430692229241bc837117b030c32748ad802e22b242fc10b0f111ac65208a03138628fc4d486b1146519d61b282548c4f31145e6867518850ac61588897106e0724039827313ae0bf432742b1906e01cc13982b10c9e225c4eb82fd039e0a620d5c1ab036e037a158c83704e6193c0619251074e20dc327862700e6275c70c883700e609cc11f824305620d0c18683470762030c6fd42b1907a193a0c8c1910562289414e8b8e85630ac414f89e8906f01cc5d382ab106e217a43bcd7910ed217e039885f1a12477a45ad1c305620a7c4fe485f80e62e9c155807310bd229e72491e090ef286414e8b8890bf073c06f8e33047e07ec52d48378686090a3e9cb7f053e2f823c1ca77150517f686581fc87b32cfc14f8b4a86172bcc14f8b20855701cc8ea422b8afe20120fdccf10352424c2c3863e80e701cc02c88b480e707ec4618073114e01ec8cd8e9b039e3cac061863507b2350a0e5c2af0e6903363948361062d015e02b820280e707ec46188b504e60c2c0e580c3093201cc05988c1052d01ce061864f04e62784039800f007e09dc066839f074a08ac12c89e310260aa633a83aa819b0aa445e80cc855321dc15482ab13650c2e46188b503f609cc185839f00f644340598259249a161c8b04499802e1e0a185c27303f622d4461828104be0f0403d8a69221a02cc0e787d3061648647e78db9052e42dc0dc83a1049a001431a813f0b0a17f48a884990abd1f4e45a81fb069e42fa0e5c85f0fa60f6441b835d03961c1c1d748c3916a063c0fd918d0f4920de1ec8345106e26e2130c3d104c123060e98261217d22f6085822a916b4634453c1fb241d21de4ce82b11505218e88680de907f457c1014117a23a045a40bc6e906a91e0e006883e8d5f47bc35783548d63042c43146ad8b1e09620fdd18d03f519ce37683548b2f315c56c8327183510662e58418855f1ac4356835483f7165c85f8597055e09cc1a480c303f6))) (q (ReplayFast.packedGroup 6 0x11941088f2b07b30cd453f4211a4fa1cb42318738826f1f1403d80dd0ad60404196868b026e0f646398bd916c219bc53484b300f6136c1f188fb04210f8e29c8abb0f5e30dc235854f0db231b21ecc7c500f6121c1f14137865a04043e286a707b20dc42298783026d0f661968a6902021f1403d80dd01b60f64795912d064a109455591030dee1af48cd43d982020cb43e2807b01ba12bc1ec819c895f040493e86a70f8a01ec06e805508ce096c87b83d989b615aa12dcf0b06960f5c12d8a5a865b040453486b7065a12bc1b883d8895f13c427984a10a3e1d2a1ecc5f306270c4c1afc71f05a50cb6595810084231fac019869107ee1f9c40c81e30df90406108851b00f608440809151221609ca080c67b0f8a066c0808a31042201ec37785e90bca0d3a108c2110efa19ec3e2807b0336084406e848722f2204c21983710dfe145483341018dda2f643c7905081fb040407e83d9059d084633d819b095e0104413835f069e17a41088be30dda29e45a3832d20810d7e3e284af246629a433d819b00f603741df90b70f1210ec2f48351227e474c2ad854f06bd1e263768e10895f19ec0cd84af0f1117a62f48fa51e8a0bc48224789869e13c4380911d08762f8a376cbe3169217645f044af8f8a19ec0cd807b095e17961b887830f1112be5ec86ff0bc9083e34886ed07e61f9c3f4874510321d24257820f0eea4a4c2de8ffe841f083c7d58f8b0dfa445432f84f522b5130e8b088750afa162456f8698895f1a4426384cf096e130c7a58f231ea23d3c949820f095e148443a46698cd22f9a393c63d0869130e2c4865f22c2130c1f487268dfb3eac7d88d671f45114e2298ec90dfa413a229c87708a6115476b4877a0c6115c7694863a1d20dc2430c32514fe19a41954325864a221a38fca5b06ba09ca1b8c71f06e1217e26384cf1ea1181e3018607226610b2427cabf17ba042c58d4839866a221a41bd03f099e3d12415c8170d31208e79488610875205e36e865c8c7b180c31e46ef97ce1bbc2f24811a1d2296a3e9ca3118d10cde19b83508d431aa43664033806600ec01b8e848be710ec2f945e9913e3c8c1738f568bcb1a847da43358bca0cd42f48bcc8f8b452403d47bd8712296a3dcc6890aa91e9630486051171083e1078f3505ba3fda396d27d11711a867a982f120d110ee15a86a088731cb421c843b1dad10e622884391d991cb67679059088e417221dc43b20b5164e2c9872c8f1f3b5422b90668f131f3484488bf0862153c279478388c230bc7184757835211d20e5c3bf03951d566a891148e3f1c7c8f88ed68e3f10fc38f4739907610cc21886eb11711c7e2238ec88d03161c2bf85f48cd31ac426786ae84b71cd43b0825a8567320c5b282b3187501f644186af07561ac487e87ed10824a0403e8fa28be728c438f8a310d5e0eac35889f90aee1abc358803b0d5e0eac35886691f221a0432b861920710fae0e283ea826f141427f81370bb5160e0498a5a865f16242f9432b865e160c603832b157d130e79a8ffd09864002393cfa91f62130c7914325864a297238fcfb520a241a481b86570e3d1c0653a90410d764112019cec900663d2237fcb6118e2176463746ef99562dc42ec8ca88ddb3d4c7da82dd206d19a62cf87bd07e90eae1d58b528c8b089c3e2435788f619120f0c47903c107de29e81f682eb07040ba428980460d5a0fdc28903f504a600281288627163c18944958cd21252374c0b710451afe23e91768a83147c26c857f086a007c2c084ae882f079c20b44f98a8213e213fc73904fd05d62b08174898b0eec4084195898a0652004c59d00111af61df88388d633ea4829827d1d911abe00288708d27401482b873320bd1a467a48fa905ba40d233dd26700f519ce82a8fa905e23d22307c60f17b10c9688c83248c1f31cc6388b17157631b40de885e8bd30cec54a444b88963b5c8b18ece8897112c826845720b9112e228844b20a502ae05585e5866a2d222f0c33918b10cce199833115b517361988ac68b934a2418f833115410cbe1978a80864b2acc1928aa28b27369422b8d028b070cec1928aa48a6f39a422b8e6c8a573d342238e848a5314a4704843f1c1d14a622b84411cf513be19f90c4897b037406d81b889331abc39a42e18b7e44ca15ac10905c108764d282cc8427082c7d28e2b04263e32105c2b50416087c10e8e3e892b0d841674091812210c2245d0cb040112261d8882b07510f2639f83c888e314dc1d8443783ce07fc20bc08722bd105620b8aa724aa1052211c8a107510d063808752827306b404a8138867b0efc09c80270372040418d433789161b32197cb59064e2d42114c229248502ae055833d065e0cdc55c433d97c60d0419e8a9282c702542e6816307590f661de81b8878321bc72a4067805e019a1ccc0f7020613c2185c5ad041a3b7a156c60904a90a9e1538e7085533ca4327422b8456095a129c0051a06369413e8d4680f301e488690b706c6094a153c447212d064e1ec8192854317843a9429d84aa0a84129427796ea0952131c00504c509ce002826d1f4e3b1c13e904683231a9c09f41818b3e166c82941498c3a10da061c0050cf501f6761827d207101d62d38a3880e717a42f186c90aaa0f6c1d44015811e3f12002c01500e600143d2407380e6016400a80050731) (q (ReplayFast.packedGroup 6 0xcae446823f112e38cc1d881cf06860cac0dc4027815e009a2aec2730b9a499c413855d24a2063c1d0842904ab095452d455d904e173418e8e3306ee07442ae83a70dca1c342ac911b000a20da2aec55d0311209e2e6889724ce209c0e79251031e10a42e48a5a904f173444b8e3306ee0c749338489076206a405a81890ab6446c0028826906f499c8bc80e1104f28c408d4789800a046a3a9c39116351d2e33a839d0e690c1e6208b211922127464c4035860e00d2306c753027a00d601a81b88ba3499c5e68bd9152a2f845ed81c503c117362e68343039e08fc06f832b83f6296a08bc11711110b2e21d82ca85071e241958a2d0c1a0a0c824400980123ec22e6c4110e9638cc11f81d10b9a1744366474b847e00143a58be31c221aec1d548238c7a1e5a2f2c5150bc91f4e5fb8bf90c2e2f9a3e2cbe517c2185c5ec478b86ba1b62047c08f0f4a09622e5c69d0e0a1b1220dc5cb0835046e6418c3b0a6a046c634441d8ea6495420e45298a521e2a08dc11b18e91ede31c92688f5f18848de453598d2186c64143698dc614d201ac08f06d21ab401a46eb87160e5c58740698062497c0344527a48a410c84882211f9902462938090854f0a9c71a412ba4ba04aa297d25d229a0964375852e8f530eec719818f0bf90efe5b18b6b15d20efc5b0478fa0a618347db43c1800a218c52d4209878221bc71782091c851e2e73b8e73088e38123c4cfb50c1a414208bc7cd022d1e0e0fa92188e97433421d466b8cd6343a195c32b1ca90a4e897805705251d1e002843a8e5b2cdc53546ff882e0812358c4b71e59184e41785a1109501b63ae800700d9181656a8ad908fa26ba2c6c0050d61144e25d8512841f1cec107458b89d2442a0fdc1af03f513e62c68612851b18141464163802e058a0d6c0710b15047e0df878a823b070427c4095835a06cc04a4027823e04740134289839a0a2227ec4fd03711bf604f89bc8ddf1edc049428d851a424a376c58505290b6e16d888e8db3268c16646bda1c63b5235ac23900351a863bb92208d3f004472642f585ea061a253c2330035105611a873685871d4c20a428f9f72401c1068e62843b0b0c253828f04391a6e2878be68d1b0514536467ba4321d842464669847e0d1c956463f97ee1a345e8462f97a2308c1c08b108c330c341a645cd847e0d1c31f4309847e0d420d8c307061217340d881b8872b310464c8395164117ce2c8848c8bcb31bc61b8b171c162e722efd1510919035e5bf8a9517c2280c5e08b490386035a29dc00f2531025604a853a8b9b06e41b5803480432cd458889c900422cba254cb0317ce14fc5fa4065957e2d940328a3689331ca4397849888d712a436e846a81fb03f4168433583fe105c37281e7010e07fc0fe85fd082e005c00c885885d330ec6348a37190e0cd463a42db8b9a0ba416d8f588b9b3dac16c90748b93424c075459381f2360229bc8b3178d0c8694485c9064114b64588c0a89e71a7c43685cd17c513c629b8e02827306cc09c44c38dca0e9a257c23b07d512865b68a7d0a1a2d9a235c663095106d632e81b488cb065c8a84169803205a2212c08d012210c400b846e810738040418e5a87d742fc41c43e587ca028404f89c887cb2c9c04d8a4287c7186464343d996ca29f42878b6c877f2dbc8d38b6886bf105c2454335814e47e2109c7011955082e139871f074d07a60f4821304161ea218ccdb506a90abe1578318865b08644dc432b8c1a389a192c7350b961ad20b4c01702d2432a18ac0070e8d0c4e7308e2704fa3802034c03100d1096e56285d9158d084630286090d89083e0028b3a83c707141e7418383c60f9209dc4e507f501de21281fd154e07fc09d807682eb16c456e403593460b4a012cf7b004a132c01a404d89ee0132098c13102e905fe088810f14dd04de0c1817f0371049e21d86ec820317a43808be281e715f48c840dd81ee049a03cca7d0a162d9a00dc005221a006a028c63d085d006e00d803f14d2049c89081208037006c0808051253a1df436a40518f8a006c08092850b6629a4020929d00f6037493e8f290bbe01441a583d700f2296a028c01b250a0404919858114d21aa41af8050803704dc00d807b01e63cac43040f3826e03cc00d803302021adc03d87c50d960d2c3f583bb14d223ec24391510e72130c1b88211041e19a2108c13706960eec07981010d8e1f1403d80dd00aa119c12d413780f604043d7801b026e0f646348335106d04de1df80f302021f1409b837108a60c4c39c41378f8a01ec00d81010d5204dc6348abb0a1631aa09bc3bf01ba036c3e6813d21ee015423381370979072e6dd858f0d3503ce0e5801b00f628c40798f2b0656221a079c1cb14d2006c080807b0f8a0d2c1dd848722a21f4c1b88465107644cc07941cb803628c40e585e917b9072e518807b02021ebc00d87c508ee19ec18e81cb0baa1a041088c6906e2114c189c46508c626e2108c43306e232a464e8acd07d631220e5c6a1020104de296859881e728c44118bdc80fb469443e401b820219ec00d81370d0201f434580f30cf616bc934862f020201ec3658f2b0d02072c1b8845308ca164c36241cb94d2006c19281cb062a43ec38f86f080fb19ec09b868114d212cc08086b709420dc4189843b00f904de196810100f61f1409b837108a6) (ReplayFast.packedGroup 6 0x17f227dc25309f51a6e12990ca8ccb094c3e5405d84a60172237c25308dd12ae12984aa8cbb094c32e466384a636d2081c2530205155612991728a97094c89943d784a615521dbc2530a950e9612986c4870f094c875432b84a61cd20dcc25303710c068ad826584a61b7433141bd81362c8205fc1c7056e188405380bf070d02f61298c2b017a03720aac2530cc9028e55d8155074a1a9405181bd162d028e18e83430692073c05183a504ca143c8bc8b2684cb0c741a18349039e028c132832b0d35099618e83430692073c05183d70742143c3e391791859028e129812f076e0f5c1d08377074a00145f18b2d186206f40858151057a099418087230e3a271c1ac81250faa3d0c0d180a30db11f1e08582bd04ca1fe2352c3490686305c0e7850f22f230320aac3a502aa26ac537809b138e0014092817f1d0905561a48c710d4a281400281d3231245e458081250f8e0552352c50f03a646248bc8005164e0f9409286a48f3b499c31b8a5f056203dc11e4265857a0e040a88264851b2a5c18f8aa2816f094c31690ef0f3a02dc14647d781b646b20bfc16b0f8e2b340bf8a968f8f042c0868be68f83094c41540e19cc2038472c8c6908a23802070c0e11cc2321c30e8c6881c3462458d87c11cba15446408c691c02027451b80e11c4231d404684211cad1f066348e0108b239823dcd267190503ae129839d052e03aa3d4c207003628aa3d3c55113b91e4e0028f468eb34a5c671850d0f4d1bae3758bcd07222bfa3a5d11b1dc11cc6365889a8b43169c2d090668e5b16b47db44ff8f3e210427f406d85e201b2376c5a70f811ab635689c10e591b9e94e823a8d9b3b5c065905c8bb719842ed4113805a051408940cf80921aec4df91550cd1032606480cf1e2919a610d87e2873712cc1cd88728c03070465941d98b3e0762035c04b00d5150626687c6854f0a9c7084373848a0dca216c4c50761072e2a084d90806003c00881ca80db00e4200929500da1e821dec2e504464a520dbc7ef0c01022e0db808a85ab010c16a41df83be10b20afc3bd02bd109639884248b131d8c8db457d868e006a0fec2030b1207742be86ed03f9058e00781628c07180c44042c58cd2090a10ec2c504391b0e0e8921e8d731b8c4e246b1875613061e084c08d5b06f40df81c1134d1aae071834a8cfb0b8c04c4677991631ac30b8c8e8cd701048f14665a2660faa309c0051ead17b62de86128bcb2f641988aba8bc341b480490830eb2420214cc005112a3b4c13e9062816b02cc05a41878532061a2edc4e50d85022e045828c8af731cc61b838f17b113f627e873481fb199407e44ff8caa19f226bc0051d8d0ba651b8c6918ea11ec1744499893213fa20ec4d70fad0c5611a841c83cb16ac01782e70446079211bc237003501a618a8068800705142678002867f432c5ad40d3856e034c1c34333957e0cfc19985e0867f2f8c19f8bd0885b161445542cf8e0a0b3a17fc6890d060bfa20ec5b10e6d10362b18561195d005600a8188877f08f400d428d8bf20a3439a43bb8036358c11e41018daa04020d8cbd9013e280a07ec1b101f90e6612183ea86330c6426786b086333f5c25d8f24859f197418c407388d201ca043c1e7010e07743dc419193720642141c11906e1039e31084790d7102fe42e87e10ede203485280d4804f009c8e940b58036039a013c0270776073c89c818521d602d47de837724ce153c2ac83be804f00fc0c781cf0776225c01380bf068a0f5c3d4828314561b243a58a5a85070e64092803f112e073c1eb8377004e0eec71988cd039e499c8bc91d30a9e0efa05fca5b004e0e640e7803f01be0eec7198897119a063c021800f001a499c05f90930af610342168a2b0fd600142c6871f024a0d3c2598cdf083a19ac3558282804f0eec01f818f001e494401382cf10261742167c1cf077644e41d082ce875b0eec9288695004d0e6601f81cf07764354167c3ef14b50b3652d871f0f260b32133c2cd059e007c35641b58d8a06d2128ce831d22099c7404147800a0dc209ac4d7026903de2ed801b0472452424385e70bda296c0ef929d01b642fc0e8807124ce0f0412982730b1a221c2ef80f722421f442ac877b07320eb412884a481ef09cc12981470d5e03dc6754147899e051c56645dba4ce066c11c929d217e42241e0855d9d42221a299c5c70dcd14a608185da818b153c24d80c50ad61ca429944e798de28cc23e8c6688533a6470082271da91096865878487df225c06f80b30af50b0e5229052854f14a4113885284172a9c16140e384e61574153855d004e038c928812507620e9c3728f412265038e071855d004e0d1c10581c9149e1094890853b228e1b340be86a318120fbc131442584161574153c185228d01ae03591550f4d082e01383470aba049423b925124ce07440708b2b149e45e42ef83b10f7e139c2a78425054e1792013c0271c66225c10581cf037202bc0c784288417009c1058e29015e19da105c34d0aba009c44b823504161904214d2670851082e3b0872f04160c6a33bd26703a2293c214c4290ba3095c52d402784e615740138fbd23a6038411f855d024a38a47de837713a20d34186882310d617446348c710cee0eaa013c02704e517362ac87128657073c8bc4027912e38cc2ae823f03ba0cac6c580271c51)))) (q (q (ReplayFast.packedGroup 6 0x154c0ae81cd03110ad62b285610a9e2c7c63c8c6d090e027451d419f833e093415a82db010a16cc89083fa860712640ce8c1085b70a8c04285b3250a15842b1819707f6201441884b300220b6c1818cdd1a7234d418f8d290cc21bdc1688333a4ba43dc644431f8aca15840788ce7084e207469788010e8634c4222807e860705bc6778b931bc90b6e2b08563163a031458f42b5833e207c04242718cb203c41e9426f8b3e0fd2135c59f175e2de20f6c26d1c0d021604282a283c3118429980910ace0172068c1e10ffa41fa042c26f170207b4068803708ae215c042833c834315846364085970207b40d080d1006e168c22b83f70fda20cc16d827d1aca2e040f681a101a2168c22b8271049e158404240d183da03440cf83030666123c15a81a103da2e042b186f508b209f41358d450f561ae418f430381a207b4181833384fa356a181c19f01a206840f68b810e860d541818333018a0d3a199c5632236146c37c8de9066633b21a7c6b903da15942b1834f193e1874661434f8ac6121433b43038aca15842b18303081a3304242861b19990c0e3d58743060609ac6c143038a02069c2b58b57069e15942b0827d01da355c213830319c24a746b443558fee1d344198b9505b60ad613e82b4863f32b424d8cb481a306845c081ed033e15941f088030e9a2e5422380d104fa358426c8c6881a3111c2b283e1100620cc068827d1ac906865c084b3063e0684266867113a2370a0d0c1ed170213341aa8b5703410d56268834f84fa347a19ec0051b350cee2b2856313750cce94b8dce863f13245c043038ac61aec4428b7a83db07b46b642db88b2034215acd5b1aca072c6b0421784da085a155c5650ac2158c64f8ca109363272151c0051a0909be1bd826f06fd09c6220807f0ffa1d42136d10916f5093e0028d96849b00141bf4241881e106210bc5a51a3907e62b2856316b9078621f8b8283573f1c22b8fcc830f03dc52782708247048c22384570972429a0b1c1c715f905265f38bf917ea2fbc5e880050291046e2a588348207145415140b58ab6462434a40b380ba350201ac41f2349002e0058b65006a002c5d080b306762afa059c0b30f7202d40e28abe816b1d049338005079e1f7c4228c750c4214d463484790c8d02ce24381d10169002e01a825f1742040c002800a810f0eb4308400b830e058c33780b30786499c6418abf03c61f743ed87c91086046c606812f136e002c1a686cb17ba0e2c11f81e703f20c0c38e84b5190e0e143448585010d002e0b18187023630349338c83157e078c3ee88690f921d04337800b190a48fc12092408017058c059926719062afc0f187dd0f92046c606812f136e002c9338c830ec207e4821808707c5002e64186350c62002c1f190428237499c1e1878317ba0e2c08d418782c60f0c93381870f0609b408d418782c606ac13684a72432061a0d5d28301ee058c1039267208240fc2cf81ab069e3e940f3803d1906303455f83f509aa04bc10b87e90fba1d243e48eff0b720c0a0d5c38b17b9058e18e810103ea0d3a081cba1006a097c8a4810309820f0c9338477090e06ac12681630b2e001430d824f038a0c9c0f08c18849f29c43d78ad482030404552831f1531058e18e8162849b2b341988be6835713042438005030f0f0c933811a82c707d415583328207058c08183c30355058e08181c9016600fc0b18761052218c40c34163839202cc01f8103098207d436c824d01c6058a126c1c902ae0bd20b1c2db17b9040e0e480b3020600fc8c54103816638a40e480b3007e0e8c1e18103049e092c45081632252154c2174103839202cc01f85fb067a129c07b81f503f2079c26084a50e72040c1db919b0bf209342da8355000a19b42f486a3056917ee03883fc876f282c4f5433d839202cc1e1876105221cbc12585fb01ee01bc038833d076e428c36788be8bf7038c11d44c187862be43a983770dd213041c5839317f113060e480b30bf638a439c84a4875b05fc593434f81661d843ce8290867b01bc038833c856b2a645f18217178504061938c0c81470cac3718050806b2e8461d81cf016600fc051803481bb1a6c36240a3839e02cc928801b01bd00fe06e803f01bd00d661d8abf0d5e028c34a80b3039e040485f83ad069e13041488005006a183415a877317e513069338305000a0ad43e981451cc10eae00285e88203146c07b8695000a040434a84a70756486426040a39e56063c00d84a70a36028c90c83c08bb3176428c44c38e26130c3864359a24a0d640a88b328f4b15d42fc46ab860a1252129c2530d5513f612984fc81bb094c06e457584a615d2167c253059d1266129849880e7094c039433f84a60cfa0dac2530369038e12980e28837094c20d403584a600d207ec25301f91836129860c8a53094c29443ef84a60fba3c5c2530f1511ae129846a8b97094c2e5408f84a6023a36cc2530db1122e129848a85eb094c17a459384a6164a2e4c2530b910d7e129835e864b094c192416984a605a2108c25304211c9e12987268e73094c4d1413784a604da303c2530c0d1cd612987a48c7b094c31e405184a60142391c253102d1b7612987388b33094c2cc42e184a60b8225ec25309790dd612983748537094c14d427184a609c220cc25308311b16129883e8d4b094c45c45fd84a6) (q (ReplayFast.packedGroup 6 0x7740bd80dd0d3610942fe82030de209dc1c192310bba11ba13bc20704e60f44002827102f6037419f8ae084e308740ee83af066a09b421d8777024a2d6c3c28d5884db1b1c06886830d121612128c7770c821b142fc81fc83ff07fc2fe8765086d02de05b887e821b09440868a6c84d744fc1e8925284c7020c1f5425f8e0a0caa123c151048e0d6a12cc0830ca503e607c8d06821b04340888a94847708ec25d84cf1ce90946086810f15fd08ee70d84b71c3908562ce822700d907ae35d803905e210046d8879f0aee21040f541f9810608fa01fc125039200fa0cdc4870e5603dc933819b0e6207e452d926714be08ea0cdd267090e03dc1288f2b042a066c445823b0562471405d4215842a094607b848724ce038c20887b6849f2a5c30d8a9a849b0dc4301844a847b067432f89de845f217c2658f4882831ca4353841a823b09dc12c407780ee08ba027c04f08e9020e00280830bde24d40a091310239050611e831d0bde020c89084770282474c2a785590c1d050636f92670d5a28cc55d8c7118ce2c5c61b850d0e7e180405383b318d62c543f080c5028231b40a98036847b17bc04190bf0ab9047604186df224217ac9338469166215a4328854f0ae20bec08e4217876209ca08ec005186e31cc5198c6b162e31b463380a70239020e36f83c10dbe085c00285eb040e4a7487083ff2236139426c800d001e12cc2a78d410862020c11e90571eaa144c82f423d8a56051411e85131f6241842d3806c847b3eac13e8eca842f00142f58569228e1214229929d07fe085c14c84590886204476642179dae418c7308f5502de1a32064c0c90d9904d62f4903f1f4a411409a8f4484030b9454a41df800a0c4a0edd0cd061100963838201004a1a244dc8a5b0cc20d743c8801f03bd009638591510e161c1c1008719223a19846b9868905a2004420187ad004a0d748c4869f03b628dc58d8abf013605141284201840235cc1d0835d069a2a4405d4201842e080434788be8403080438586610d2e1c7c4d64217a1ee1c7c43e4087804a021a100c66104020b4c008871a84030d7452d41f98b5e198c2fa41ed882e08020dac38b05ed068e234857083430a0412f8584833f1a9c1eb4053847a090c02986fe82db034413940e1a0723edc16e8f54806f00dc0d140d18e0e0caa042c243047e1a9430c407f8e1609ca031c06501c101761a48242806f018c02e816d0546067c01b85650ac2158c25b807f09261244003857308da102a03fc19f00ba05b403184b7054600dc2b2856310361d343fa87ed05de1022031c05d02da0214126807f00c6159c0d081b5033e34d426781ed01a237a202ec24d00fe018c2b384610122103c02e416d810a093403f80630ace06840da82a3033e00dc697816d1b9e133c1358dd48343147c046852882db067c0da8d2f099e0214068c5af049a018c151856101a20ad464040d180c601fc04285630a9e154428f8953060631fa031c0d10546067c0da80631a7211540d040d1836a018c068819f054605b469e8d3f10ca1f9c3a282171a5e07e419d8cdd046e348210bc1b500c60a8c0cf8d3908aa01fc1268461049d05b6151819f036a018c69c845501a201fc12685650ac6085c6348d2f018a118463b40638546067c0b68457049a093c242848700c5093e06881b5033e0fb42b28c9d055613b2031c2a3033e05b422b80d100fe0934246846100c6093c63440638546067c0b6845723a630dc00281b50ac61034658815d00c62ca2127c561018a31b20b6c0d1033e15841aa8def04c605b210bc19f0b3e0a8c01b826d07e503460da8217033d01fe0da819f01a201fc10bc4cf098e34e203fc2a301a20b6c127807f0fe61f9c1f8819e82db153441987ed0fc9034610b85510a9e14e40da819f054605b4220807f000a1fcc3f382a501a2133c69240d18546067c2208005049a00dc042866f0e4a1c842b280d1193a32b413f8485195105b610b85510a9e09340cf82a30aca05b46f18457193a12142404217833e0a8c10b8271049a0a8c2b08ca7056b156c15a42178546067c2b0816d088231b20b6c1b5033e133c69840638546018c392816f02da374410b849684c706d41518d3f02de37ba0dac1b5010a158413184e905b631b42b180c518d50b6e0cf82a3088211546ee4263836a067c151826304e3110422b8de284c71584636845b04e106d613181b504e3451c0924263836a0d54126808509c6098c2b2856104e211840628ca084e3273c28042638ac631aa0dac24d010a13a4326826308c6118413882a3033e115c0428c69096e06846e785250aa2085c0da8de884e30214126826308c6197432684e9063e0b6c1384263810a193419e833321d206742c58262867b0934048840f0ace017602e841884e30a8c0cf80371bd636dc6f98271096e445c13743338aca158c63b431f849a02143d687bb06660c7c042864d0aca158c19e90f718ed0cf6042864d0ac2158c230850708b6322218fc24d010a1eb43dd85610ac60cf492e834f063e322219ec0850f5a1eec199833c86ab067c151845708aa37ba199c0850ac2158c27484e306650d3e2b285610ac643dc660433d867a003c902433d8cc21eb425686b3027a0cf42308504867b18f4219431f88c2141a16dc69d21ea1e9c2e542178546067c01b82168483118402a824082bb) (ReplayFast.packedGroup 6 0x1447b40db8b3e036a093c4730a5a0a32042c08506a1046e041848c819b1ca40668593062d009e01390be822f054490d4027822e006c52d8005039e499c13988971c66063c1f787a5073a17241ae81f306be046c3d48e11004e049c39a843b1691049e4098126822f45241a18a5b039e045c2ea803f047e07ec06f4117822e1ad470841178692038c89c8e1124ce066c1ba829a822b05147aa405589fe1002027c055009d040e0b0889281d70514268821481d309bc35d8d2281b703a4905826e812b043442740878dfa2c5a038c0051d8901be7db82df207100fe01f806f0a364224092814080df006c01f806f012a153c44692090c1e040c04a854f00de44fc01f888d003601c409b8377010e0d0c0e892672112452406d83c101d600141654103812a153c446806f227e006c904803f0cb642241e0860e812b474c037c1d122f2085c01fd189010e074400d806f00e242243eb8095007e146c0ae828906ee045c08a848902060d1c09e8695095621cc0a441038a3600fc844808724ce0d3409c83830d8e38c411e88090206052618e92670f1104e6043834d0a3600fc84481d1003601bc07b8b2b111212ac3a388730291045e8c492090d2a1ac204ac55b22a1021e04a908921d2006c0b48071010e051c89083fc810f021c85f80f724ce045c750851d0641045e00285152085035e0029046812b05a48448087217e006c07b82c903a201bc0388157235a036c25e816d0752448401f851b01ae057408b81ad027202540af914b0d2a2a441cd8ee118d1045e120817500a20c4408b41758752064c6ed416d85ea156c0c54169810e42fc10b408794b6006c0389189026e03dc84490e9111a146c04386d5000a0dc4518821282830f0458b817f0d5d021e446851b003601c407b82c900de42fc8c48273074e212484490e90c9204dc0e892670e160efc2b6800510d6297c06d8599010d04de0e8899f070d04ae4518ab5056e1fea083c1c7014e190c7094105902610ba072c5870afe023a009c663011d004600880e504c5004607290bf01ca16c494280130e6e07a40084013820e16c41fd80e5100a004c94285e70fa2163c09b812b020a07448a88e33030e065c19641058b62201400980e5020e0fec2f387d10b1e04dc095800d091a05a410c86d1020a26e40a0916910ce08120b4c5b1100a004c072810707f6179c3e8858f026e1a2c1d28199075209ca09bc5b1100a004c0cd85f282570394373411d813a49d2008c0e50b620fec0839121096620140098011001e29940ba86810e6e16dc368925b032e20c42b585df115e06940d381a9055e11d447d8b4d086a04ac2f0411588460632083c10701cb09cc2d880e5011e198c402800f026d03962d8880500261b2408a84f900e6192c072829d14b5045608a85b107f604741a4813fa242085a08ec5b1082a20140078a650d0219ec2e841158b622014009800d022a171c2339291033e023a08ac5b1022a1b2c04785c30b8a05b208ac5b107f620140078013023a045404785c50656173409bc5f914b504562a5811507721b8421a411d8b623d041fd411585c222348bc87570919041e2d8928514a9041624686d122521aa437f40fd803608cc75982071d964a7476a8e990efa3b640f586bb1d0a0fa442380fb0e8a1ccc76840eb8e720b442c0928481bb30e423d8a2681b307b43d440d78392182a05bd1890249007600e8510811f17dc04185f080e718b48c68469011e152c2f1808300e60a4c30486c907b60472039c62d231a023c1a2807304e5023e131918c81171f3487b84fb020a0d042e082a08113136428d404180820eea02cc207022a1ea202bc0051e89011606c8230805319e43094015840e09cc00d80151456011436480290116296a014c029002a09cc103801b1456015c325913080af081c00d8a2b008a1b2405b805680530054103801b145609cc02280050d960a3c89880290412133404486cb07a2006c52d878b0336018c890826b24320162044c273002a0a5c103801b1456015e0aa867514b500a60148207003600548708a2a805344c423b8015040e006c5158273008a1b2c36483d1000a1adc006800f002200a402b82910112299495380fd0876037c06b40898d6e00141398015008a081c00d8a2b0d921b2c898800d001e0044014805707a215ac1478209110613340478155053e06e409f84f50111023e365888305220f442b586b7011213d409f81b9026e127c02cc4770336035c29b86fa80af081c00d8a2b051e0f4407584c5027e299427a8209110613340444015840e09cc02283d1011e015c00a801b000a016408387c501b9041e2b59189116e1c248e681690d89037635b8a531dae40e492486cb062a41ac82986570a81023e0ff91890669011610383ea802b081c1f5820704e600141e88015073e015c04781af04a2011421d408f840e09cc1e8833f01ba2b8402287b30ad5015e24a849f01b90116103827307a200541d081ff0036015c06e869b0e560d941018295070615ac1b081b309b61394083804506dd015e36386cb07420e7c1e8836702ce0cac342855f0ad5005613983d1040e001410e827102f610ec103918904e60f4400a81af00ae037437883830aae062200ac0150d36023c52d4015a3121b1410181fd0b0e1bc41c18557002905ee103800504e60f4413891891e16))) (q (q (ReplayFast.packedGroup 6 0x104c005cac5014200540058c8317c2043c0568c410662142c0c48057191614ec36986a703e231bc393874a815b42fc00ac0a1063a005462080ad23122b1464c81c503e231bc0fb8c90815b2c8413980a1002a310418e800b190611a40028be107620e9c12e8c910aa21ae40b391a5004a09b40498470802b0d141a48014814309a4005c00b192202842ad91891932001463785150a7a418a050c00b1922001459080ad19321564637853f01423b4a005c54f001632643718719158a03140678c8a80174484562927f1882001459080bd038a1cec37983c3072a0f343f0800b147a055c63740bd838a1cec00286f307860e541e687e10f1a2c8405e80df01ba320a06fc5471425037600280bd07861bcc18384770cfd033e2868c96817b11dc5908c6f013a452451e400b8016227205dc0051f4d02ce8d28589055a0592001c5ad0306000a029c09101062bbc02940b18b660582057c09d023502b60568079147902b60b586f3000a06f428a8ed6815707041be83cc8123020c8c6408f9872001406e8df72276046a046c53b0179022e05280a7173d01562d5805480f3002c8a440778436033a028cfb720d6419c0f58f54804f2aec0858b16803305d4924400b88ee009c005819f000a00645ce848718ce1894028926718de30dc28a9189162e35bc3ec87b10c2a09142f280ba80a3499c6378c37157607142f2885c80330064028803f000a01dc0728e210f2e0dc2028c0770032002c0138487007e090c055894109e2023c113805080ef002c01f80110486004400c800b033e07440138487007e11dc93380ab00a201dc45f917900f22b1412d8ac90c2e424203cc00500f2310c64b8c7b0332326a03cc0050a1a31dc5d18c3d191618942ec4051815600140e8926716d62d545b18a7d07b20714073917916dd00660058887007e38840588897004e067c002800b0b060dc400884650646090c0ac8b4c801711dc2438027033e002c01f80e3003201e40029151032e074402883710116480c34a91cd085d022e8bc854f0209014623b8487004e067c005803f01c6006403c800522a2065c0e883470d8e0dc4028863d086622b42aa4079800a081c18e9267157631ac4a3894b173a319c61b8c6f038a078c2868623015a21743ee87e118e20ca42cd87c9101a0d1c22e845f18162f642ff85bb02660afc1604019803200fc00580e30046009c243834d03b60a8200cc03f0016038c0cf81d1090e499c363856b00320cac03c84db1132067203cc6390e460db40c687c08033038c93381d10ad61b1c0118adf026a136c2908a890f81002e0cf81d1004e121c0c9800b0032066c2a5834b15c61f34105836b016500660c981d10ad6002c0138b2b227a136c045400b83a2064c2b5819f004e00fc00580790336008c2a586c90a4212c4203801901fe46c418d825280f3121c0e8800b24ce067c03c831d004e11dc002808d15762e7461b8c6f0c46071428a885c811b499c243819f03a215ac005808d04ca009c002809109b60cda048cce506e1023626c86db060101e68bc91cd08d5002e0e8856b004e01e40058197066d002e00586c3224222340cf8027090e02340028abb162e2e746338c3718d631cc63680ad0261023624381d1032615ac00586c3028e007e20780910862277404681b9002e007c0af407980161b0c0cf8027090e11dc93385d50d020044217800506e20462005c1d1063a009c243926700f20acc0058c6919062afc63a8c3b038a078c07387e1190e20348e688f9190101e60e8803f00f202bc06f4079833e009c243847724ce01e42ea80230d02004421981190892048c4ff4119800a499c55d81a916c101e60c98027090e046419b86dd00f200fc013819f066e07442b5847724ce05f418c823b054e089c10f8abb03532e7461b8c6f0c4614620becfbd024a46240be83830916287c153857a8233009c08c8336833f074401f8a4e833307140734193804e0d4208ac1151cc105ee1218b6c82bb1d147f4411b88f647f2014c10f005103ce008856e811f06ac74e40238d9616bc04785c3169e03940bd802301e6057408d921923ee095208dc6cb01ca05ec01185af011e170c079815d23a645442b4811b06a105ee36585af02f6023a0c8c6af028a077a0c7c2230cf906368e689de80f7063424081d3000a493c03d80651cc106366349189190600141f2861b1dad062e9368c68802b00545b54189824a1fec02b4187813a31a2054c151066207041c6812f057a0bcc1e587150e2e02a408b417fa34a46ac1d340639462018a09ac8970a05049e2868aba81ef217c117904e809f1ad402780050b864a7407b8237220209343de8637091a061a027d29d01ee013c0bf8a5a809f03dc85f823724321d6c52d8237243203dc03d8207220242fc94e86ef04ae1d8c027837101ca084491089b9024e04d20bfc48d02fe22720c3c4e71139022e045834a82ff2134273404f81260e2402741578a92199a043c0870946055a0a0c141231205fc2a18b6e82ff2d94890814195d205042a48b6e82832ba42a28b6515d214fc5b48169028105ee07985c50b8603420baca53045a088471c4015802a0d2a08bc381022d02fe23c80be82db08943ff41698d160ee20b0c0251abd057e0c8832a82bb16bc1674157813628120a4d23d1e39050625080c516d104e61da8b48826f) (ReplayFast.packedGroup 6 0xcc34186890342068c0028c83174202b403d808f18a206fc052847d0146035408f876702a2054c4038c2318aa1afc2a8803481471a2c019807b011e061c03c407b80f2019434586830d1206840d1800519062e840569189038246843f087d90f1a1ec403d809d0c2a091409280b50f2605cc8ba8025029e2d0c046407b80f2019434586830d12068c641800523421f843a080ad00b6061c0a6817901b901e6032868b00661a0c34481a3000a320c0569189012a2c445978021038e1d041e686330fc2203469b86be80cb1a2c34186890346320c056805b00664624032809516222cbc63480bf066229c2032c39700b71a2c5ee40538d1600cc8c486e50dc6016c58180a317962f440298c83017a1d0405587e10f1a12a41be81510315016e02d87cf0fb21b94383868b006646240298125019e01e464181050e821e4c06c83cc80b71b8c37287070dae1a2c0199189024a01e40828793020e040c1ac82d900a601ec092879301b240f41a3857d00ca016a03dc9cb1549014e344868b015e014a019c03300f501e60928078820f2ab40858b0c80a71cac3948b0b18d20fec029410586f20e345864103822e487459940ab960602ac5e540ff804612ba079c6bb0cd1033639580cc81cf050c1de40e58c6e20f2059c093016501f603e810280f32ad43178792808301e402040e380f204e206fc0790d4101ee03c807a810f01e404340dd80f2181206cc0790255019603c806481af01e41f240cf80f21ab2061c0790d3d008603c8020817b01e431f40bb80f2205205ac079114502be23485be815b11a42c840a780f226ba051c0791411028603c8a02813b01e4526409580f22722048c079142d023e03c8a28811b01e4511408b80f2281202ac2f100a9020e30d8c68807f00fc33540638b5e295202dc0051ca5014e12f80a310d500ce02d803307aa44ac01281a707d6020c121805324ca243202dc033004646343278a5b04e60e842bc4033812a098c0418273000a006c93383d123a615640798fbd00c5007e57780d8802b0244050808f003e00cc31d805b01160054563408b81062c2c019809d06ee023c046808b0e7e029c8eb8aba814f016c019808f0c76005202dc05b011d023600f9267147e26a4287808c811f027412c847700660f0c1d883a70dca499c29b801f09e60ddc05387e1101a020c585808f147e27b44e18a33146a1cfc09491eb1476107c2a8817e814f00141e483c7038e28fa04ec0330786029c375809d0175029e01983c3000a462457a8fa700660f0c57a809d89ae09f406b408f800a071c045816301aa1cfc3b68b230fbe27ba02dc09101062c2c00f8033078613cc93380052312290464d8c7d18e6022c39f809f08f6058a019d267015a00cc513805b03862ac202dc01f015a016c34a80331876020c5858c390c4e2f346229267144e001461b8543011e30fc05a8b0f0f7e027405380ae816b154c832408f815a00cc61b80911722020c5859267144e027c047405b815a00cc0488b9101062c2c61c801f1886311412c8477186e016c61f84d322422c3a02dc0c5139a2ac2019d13f06ee020c0e9911f217e193c8c69267000a474c29c80b50a6e3b5c02d8033164a187458b405b946618745204033800a020c76a86290c56194c23b820724ce18ec0df808b023e03540a7876900b619943c381f902ee1a7c09080fd021a0f0401940b5a3a6020c327918d003e435489080b50af22df40614033806602f40ec82751ffd02f60198ffd1f5217b433988fb0d2102b604180958c9e46242349267000a16540928537012a3a12053c76902222a7a050c08313e1007e2348083003e0bfc05040298ab2130a00fc2592412085c0e68083241204fc58581f1228e007c01480050506028604182a8805300a431d920924ce00145198c73186e2aec63380a50a620e4c00a86250fb214dc58b87b10f9e091c24e8285184e31b41d88372805320b493380291756462457989ed24122e440e38083000a2e7404e80a1173e11ec08d876d0fbe0e441ab83c7020e2e9418e841f0d7205a42a886d30d060da2050c083161500a6416920917221cec93389ed038e020c002865315de49c423b8b0b0c3e2e7c5bf80a7071e0f3470987e1101a11745458b9d083e071c39d8005071e0f343ed88430e06111c7f2844508420dc4579906317422e9426c85d6802b002c014882d002a020c0e2820f0fb21ec43f086f30786499c23480051616448417480a118162e746338327025e185445d8137048a053c6139121038a083c3ee87c30de62f64285810f0cf231ac0da86a716560aec0f88a8907060bf2050c00b24ce0f0c379808316164484174882d041e1f6c42187e10ede0e4c39d80050c3a476c7f28bdf015a11dc6d740298016020c0e2820f0fc21dbc93380050052028451f809f02362c2c63d40a18726071410787db0052187400583c30106210c3799267171a2c2c89082e8811b499c8908a36805331c4287912118d100560e2800b002a0d4c10787d90f620e4c37983c3000a0ea4014861d208d00a60418b0b0122319c09b8b9c802b002c1e1801501061bcc93380a10c3a309c638850d02b631ac09e8bd916160734890809103720ba434a870f011a00a2056c1b1140637c45bf40a1838a005410787db10860e4c0508539228d0286379800509062df42ad9062802b)) (q (ReplayFast.packedGroup 6 0x417c80284b719fa00ac3f387e904e640e440c87490f664a3c1f48453024d003e7db803d000639842668015200a003c821801b0d6a081c83385bd01d1003e0068015200a13347db803d0006003c7304015899a00347db80031cc2129c82180371a19003e06d801e8007018400a8399002a419c017906b0d76000400780431dae3edc2d08061003209cc52d80fb20be011482b80030e86416c5ab90630a2e005c81c80f9240a01f411f8b68800700bc835800104e6296c00a90671dae000c0648077006a4012017c00f0027207c000400f800600547db85a1005e018400c90670002414c6f0827314b61f9c3f887e90e8a1d7c3a4875920ae004c835800f200a00c41b183650072011c55382c50076162c8314047861a0d94125828b03ea13143528350807714e4000802b2072296c7db80b30b06379c82d843d20bd00e602f85d3040607ec102828b0d4a0ae41e8865d09fa0c92018cfb7005e00542d0800320a637843f8875f0fce1d14030801920ce1fa43a4875920ae003c802805f0ba60004009906b005640e452d8273229a075482d90d315a20984101805d0b16418c263843d18d2138c82f400fa0a63b5c001801500c200647db9067001e0c2a015c71f0f75004e7db800320a637843f48749002a018400c8a5b04e60264833800100de03cc00940038002000c40f906b002a3edc2d0802f00c200648338ed70062418c222844f20b622743a190570d7600aa018c00116ae000a015c09f00d5005600a802b000500560068031208600ac82985d500c200047db8223031e026400a904705ae0b9c82b903920d603fc3d686610b5e018c05c830f019a02b41d240318056414c018800100463edc8358de10fe21e8c01c903900de35fc10380e2807300341398a5b0e3e0754133879506860d14197403581f201bc045402ba54e000200bc4bf049203c4215879a800300ac01a90671f6e000401182c320d6414c00b8e611eaa000c76b8191083a1fc43c082f100d2026c13d40358002005c73080030002060400b90531eaa39843cc87f10f4600d483580971f6d00d600b85d514b23edc0008181002e414c7aa87990fe21e8c730802d105e03843308035000200ac00b8e611dae1c7c0078d2b200900d6000801720a600ac7308f551f6e05d4454906b007203843308003006a1c7c69540399eaa00048298fb7002e3984267880a806b00040c080170baa414c73090050f523b7a000c02b1eaa005c730802d1f6e00d483385a1003200e400082f105d6038483590470cc2009405885b30d32137c35b84b320be06dc8ab80ed20ae00ec08980470092401418286ab22fa0394352403b9f6e3d5400082f120d60bac82380e1004a176c831816f1dad000601c80171f6e00d400c90671eaa3984016882f0f421dfc3ae803b20d6173c00084cb032e418a01dcfb7002e39847aa803501d6419a01cc017022900d67aa80171cc205140068f550056008c83582f100ea16c400b8e610022105480280c900920834033402ba0863d5400b8e61028608047db40179eaa006c01a9067002e00fc82b85bb0072410c0158fb680733d5400d803520ce005c01f9057040e129c7db90050072012c070803b105e0f1428487548097129c8028f55003600d41038017007e415c02880c3058e23ec82f82f9009900ee7aa8fb70072129c802801b006a419c00b803f20ae081c0709039105e0f141f3815d0f35005e7aa801b006a081c82984cf002e014201ac239253a410c7db803520a500de0278526806b00340b6801e80674a7402c402b80721b04609401f809e419a00bcf550036081c00b90430ffe3eda00bc01b040e3d5401d83ed047208cc8338fb70f1e401413782eb01c21fa48238749004a0fa435b88130e3e0b341a181d48007414c7db80171eaa48d40014017802e41ac22987b304e5005e00690531f6e2af426687e70fe21fb43f4874510321e8c414874903ca410c76b844b06e2114c13c9047030a007c82f8655002e419c0f090570d26012c27b82350816124430383de803f137406b40178d7603cc118900520ae203c27a8510802b419c8298031002a41ac2d483f30fe21d7c3f38745009604b4202814519ee13347aa90431f6e1e3c03782ed208e296c29180f90d25005602580232086052c396812c802703e4802400f8b7a030406380cb005601240eb8da30302414c1ee877510a21dac096873d0fce43743bc81ef025e489442a885b0f9200dc3fc80ef0101003600b800f231a00540198a5b03be09cc00680bb003e050453e82990f6a0642007c033002238542d88013006616c4402800f002a004470a80730f7a0552019c00500660dc400a80bb03bd00ce52d8033221e024a019ca5b090a43a200bc015003500360068017045500a60148021806601fc01086890d160fec00280f680671a2c05b402180ca1a2c02980210d4a26e4080888680431a2c0198c3b0d1600cc8c480350a72033c3448683015a014c388802506ee06840d1800519062e84397805b0e820f343ec87b10042025404e80a7050e18540f382450ad606940d38b4306360234054809080431a2c01a85390d121a0c029871106ee068c64181a1174202940108c6908fe0472010c6890d0602b402980350a721c441bb868b0346320c0199189165e0084319845918d101963458033187500d603c80650d16) (ReplayFast.packedGroup 5 0x14000801300120014000800323120034003800f22f2474c0dd8bcd005213bc5f1850d19661f843c6800b0022186c5f4400b979a2cc423b9179037603140058aff01422f7c37580d302a605140b840078012001400080032312474c261802117c6003c2878006801f000c002801500010036001800c801301fc8c480050002000c2ac8087024a001c0048ed8801b4624043400989a23a12003c0830031000e00391890012000c00b80050002186c013400984e600140038109004a0384004827d05ba3b0a004c007000a1c2c08491890012294458b4007a3120014003801b024a000c274802109d6114c4438abb06720034007401b800e001402b801b1e460b5c1718f43004a1e4a00dc3ab000f1abc8c4800700060492006c31d000a000430d90bf1d4100260048452801700340054019801a320a00bc00d0ff50056006824e8027003428a4011801a2fea007c00d1971001e006800f2312001a007c00f01be077a007c00f0d8e09cc2c58061002215aa007c00d002601841398a5b0046003c1e8812507621dec1a8868701a21a3c11f80ad14bd004e1398a5b00463844015800501ea0b543d98641024a163422982990966138c6eb852f0fce20640098fb11f4620841fc8fac802714bc002800104fa3b0c768882107f23b32008c6c70e5e1ca401183d10109003e52d82730aea0e74068842c8013000400a800f002200240098e990d7a3b6400c8e010066022400b80551da1006676c80eb16ae3a1200bcb5710e1002613e8451113a111c00a800f0026005c7dc80091f5a1d0c7d5401783963eb200ac5b30276003a009c0111daa09f47da4011801a003c02792a5002216c444e84511c023a1421c802d028a072c76880ed09763a642d380e700e2008c76c801300da065437682070d6e42d4759400f801e004444e8451089a3b4a007c0151d32052476984431d9a003c40f85b31d0a09cc9428e010852132c0a2874f14b634ec761400f802a3b4c226889d08863b343a18ecb0292003c07e8e010d7a16ec74c864514b609cc69d86fa802b116414c401385e22d4a007c0410daa1c04114817a800f001428a8000800746242ac91d3098500060018e61001e414c000803f20ad00060018e61001e414c94e9067002641ac35d80010b76005425984e120be195427b801d0a22001c7e98824802b003c82980030a363982009c00f0026414a007c0031cc20004007906b002a12dc946905e802b00340018e61009e0054821800f20d63edc00090670a4e1dc416b802b20710056007906b07da3edc0018e610002008c94684a720ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25417 : (runProg 6 (evenMask 217) (s25417,get4 s25417 0) p25417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R Z7314 u88 88),(R u1 Z3 1)⟩,⟨Z966,(R Z4815 u90 90),Z966,Z966⟩,⟨(R Z1762 u100 100),(R Z5589 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z6717 u70 70) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3882,Z7634,(R u1 Z199 1)⟩,⟨Z1129,(R Z4930 u76 76),Z1129,Z1129⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5769 u36 36) u100 100),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2991,(R (R Z6884 u70 70) u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4332 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5106 u90 90) u102 102),Z1364,Z1364⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6042 u70 70),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3202,(R (R Z6999 u70 70) u118 118),Z3202,Z3202⟩⟩,⟨⟨Z709,Z4668,Z709,Z709⟩,⟨Z1506,(R Z5424 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2527 113),Z6318,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z7168 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,Z7425,(R u65 Z30 65)⟩,⟨Z983,(R Z4840 u102 102),Z983,Z983⟩,⟨Z1873,Z5651,Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z6747,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u22 Z267 22),Z4020,(R Z7710 u118 118),(R u22 Z267 22)⟩,⟨Z1190,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1190,Z1190⟩,⟨Z2116,(R Z5791 u102 102),Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4404 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1397,(R (R Z5154 u36 36) u100 100),Z1397,Z1397⟩,⟨Z2327,Z6107,Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R Z7037 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4737 u76 76) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1530,(R (R Z5466 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2545 49),(R Z6391 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R (R Z7200 u82 82) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R Z7509 u88 88),(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),(R (R Z4867 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1931,(R (R Z5714 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2875,Z6768,Z2875,Z2875⟩⟩,⟨⟨Z354,(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7806 u118 118),Z354⟩,⟨Z1248,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1248,Z1248⟩,⟨Z2144,Z5823,Z2144,Z2144⟩,⟨(R u44 Z3091 44),(R Z6945 u70 70),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z574 44),Z4544,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨Z2358,(R Z6170 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R Z7080 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4757,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2619,Z6547,Z2619,Z2619⟩,⟨Z3564,(R Z7221 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R Z7556 u88 88),Z141⟩,⟨(R u22 Z1080 22),Z4897,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2004,Z5750,Z2004,Z2004⟩,⟨(R u113 Z2947 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4156 u102 102),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1298,(R Z5055 u76 76),Z1298,Z1298⟩,⟨Z2171,(R Z5963 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3152 127),(R Z6972 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4584 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3363,Z7107,Z3363,Z3363⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4782,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2673 u36 36),(R Z6622 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3618,(R (R Z7270 u82 82) u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3682,Z7332,(R u1 Z15 1)⟩,⟨Z971,(R Z4819 u90 90),Z971,Z971⟩,⟨(R Z1786 u36 36),Z5606,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6723 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z218,Z3980,Z7644,Z218⟩,⟨Z1167,(R Z4955 u76 76),Z1167,Z1167⟩,⟨Z2066,(R (R Z5774 u36 36) u100 100),Z2066,Z2066⟩,⟨Z3002,(R Z6892 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨Z1371,Z5120,Z1371,Z1371⟩,⟨(R u44 Z2245 44),(R Z6062 u70 70),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3213,(R Z7008 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R Z719 u70 70),Z4688,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1510,Z5440,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z6343 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,(R Z7173 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z7459 u118 118),Z35⟩,⟨Z987,Z4852,Z987,Z987⟩,⟨Z1894,(R (R Z5665 u36 36) u100 100),Z1894,Z1894⟩,⟨(R u127 Z2837 127),(R Z6751 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4032,Z7744,(R u15 Z315 15)⟩,⟨(R u22 Z1194 22),(R Z4989 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2130,(R Z5799 u102 102),Z2130,Z2130⟩,⟨(R u127 Z3051 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4428,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1401,(R Z5159 u102 102),Z1401,Z1401⟩,⟨Z2331,Z6119,Z2331,Z2331⟩,⟨(R u127 Z3253 127),(R Z7045 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5471 u36 36) u100 100),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),(R Z6398 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3501,(R (R Z7205 u82 82) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7522 u88 88),(R u1 Z91 1)⟩,⟨Z1037,(R Z4874 u102 102),Z1037,Z1037⟩,⟨Z1936,(R Z5718 u102 102),Z1936,Z1936⟩,⟨Z2884,Z6783,Z2884,Z2884⟩⟩,⟨⟨Z365,(R Z4096 u76 76),Z365,Z365⟩,⟨Z1260,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1260,Z1260⟩,⟨(R u44 Z2148 44),Z5850,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3106,(R (R Z6949 u70 70) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1438,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1438,Z1438⟩,⟨Z2368,(R (R Z6179 u82 82) u88 88),Z2368,Z2368⟩,⟨Z3320,(R Z7085 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),Z4761,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1628,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1628,Z1628⟩,⟨(R u113 Z2624 113),(R Z6562 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,(R Z7232 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3860,(R Z7565 u88 88),(R Z163 u36 36)⟩,⟨(R u22 Z1085 22),(R Z4904 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2015,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z6819,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4186,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1304,(R (R Z5063 u36 36) u100 100),Z1304,Z1304⟩,⟨Z2181,Z5990,Z2181,Z2181⟩,⟨(R u127 Z3163 127),(R Z6979 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,(R Z4596 u102 102),Z669,Z669⟩,⟨Z1490,(R (R Z5272 u36 36) u100 100),Z1490,Z1490⟩,⟨(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),(R Z6223 u82 82),(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128)⟩,⟨Z3393,(R Z7126 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z922,Z4801,Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5553 u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,Z6663,Z2684,Z2684⟩,⟨Z3633,(R Z7277 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7397 u118 118),(R u65 Z21 65)⟩,⟨Z975,Z4827,Z975,Z975⟩,⟨Z1791,(R (R Z5615 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2756,(R Z6730 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z238 65),Z3992,(R Z7685 u118 118),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),(R (R Z4966 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2104,(R (R Z5780 u36 36) u100 100),Z2104,Z2104⟩,⟨Z3012,(R (R Z6899 u70 70) u118 118),Z3012,Z3012⟩⟩,⟨⟨Z478,Z4368,Z478,Z478⟩,⟨Z1383,Z5141,Z1383,Z1383⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6071 u70 70),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R (R Z3227 u118 118) u128 128),(R (R Z7014 u70 70) u118 118),(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z726 15),Z4708,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1514 22),(R (R Z5454 u36 36) u100 100),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2535 113),(R Z6354 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7178 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R Z7486 u118 118),(R u1 Z39 1)⟩,⟨Z995,Z4858,Z995,Z995⟩,⟨(R Z1919 u102 102),(R Z5678 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6755 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4048,Z7755,(R u79 Z331 79)⟩,⟨(R u22 Z1198 22),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2135,(R Z5804 u102 102),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4452,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1406,Z5169,Z1406,Z1406⟩,⟨(R Z2343 u111 111),Z6139,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3259 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4746 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5491,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2570 113),Z6426,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,(R (R Z7209 u82 82) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R Z7528 u88 88),(R u65 Z116 65)⟩,⟨Z1069,Z4882,Z1069,Z1069⟩,⟨Z1940,Z5725,Z1940,Z1940⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),(R Z6794 u88 88),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z374,(R Z4112 u76 76),Z374,Z374⟩,⟨(R Z1285 u90 90),(R (R Z5026 u76 76) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2152 44),Z5867,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z6953 u70 70) u88 88),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4561 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5240,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u112 Z2377 112),(R Z6194 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3326,(R Z7091 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4767,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1644,(R Z5535 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2635 113),Z6587,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z7245 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z179,Z3873,Z7570,Z179⟩,⟨(R u22 Z1089 22),(R Z4914 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R Z2027 u111 111),(R (R (R Z5759 u36 36) u100 100) u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2969,(R Z6837 u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z426 1),Z4244,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,Z5091,Z1308,Z1308⟩,⟨(R Z2186 u108 108),Z6018,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3175,(R Z6984 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z692,(R Z4620 u102 102),Z692,Z692⟩,⟨Z1496,(R Z5278 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z6231 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,(R Z7135 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z941,Z4805,Z941,Z941⟩,⟨(R Z1734 u36 36),(R Z5563 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2694 u100 100),(R Z6702 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3641,(R (R Z7290 u82 82) u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z7410 u88 88),(R u65 Z25 65)⟩,⟨Z979,Z4835,Z979,Z979⟩,⟨(R Z1814 u100 100),Z5625,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u22 Z2768 22),Z6737,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z256,Z4008,Z7691,Z256⟩,⟨(R u22 Z1183 22),(R (R Z4972 u76 76) u90 90),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2109,(R (R Z5787 u36 36) u100 100),Z2109,Z2109⟩,⟨(R Z3016 u90 90),(R (R (R Z6903 u70 70) u82 82) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z484,(R (R Z4388 u90 90) u102 102),Z484,Z484⟩,⟨Z1392,(R (R Z5149 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2317,(R (R Z6094 u70 70) u118 118),Z2317,Z2317⟩,⟨(R u63 Z3234 63),(R Z7026 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4732,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1518 22),Z5461,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2541,(R Z6375 u88 88),Z2541,Z2541⟩,⟨Z3467,(R Z7190 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R (R Z7499 u88 88) u118 118),(R u1 Z43 1)⟩,⟨Z1016,(R (R Z4862 u36 36) u100 100),Z1016,Z1016⟩,⟨Z1927,(R (R Z5709 u36 36) u100 100),Z1927,Z1927⟩,⟨Z2855,(R (R Z6762 u82 82) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),(R Z4072 u76 76),(R Z7766 u118 118),(R u79 Z343 79)⟩,⟨Z1207,(R Z5010 u76 76),Z1207,Z1207⟩,⟨(R u44 Z2139 44),(R Z5814 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3083 44),(R (R Z6932 u70 70) u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4470,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1410,Z5184,Z1410,Z1410⟩,⟨Z2348,Z6155,Z2348,Z2348⟩,⟨(R u63 Z3266 63),Z7057,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4751,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5506,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6446,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3553,(R (R Z7214 u82 82) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R Z7539 u88 88),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),Z4888,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1944,Z5736,Z1944,Z1944⟩,⟨(R u49 Z2932 49),(R Z6799 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z379,(R Z4134 u90 90),Z379,Z379⟩,⟨Z1291,(R Z5039 u76 76),Z1291,Z1291⟩,⟨Z2167,(R Z5955 u70 70),Z2167,Z2167⟩,⟨(R u63 Z3127 63),(R (R Z6958 u70 70) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4570 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,Z5261,Z1470,Z1470⟩,⟨(R u112 Z2386 112),(R Z6202 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4774 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2665,(R Z6595 u118 118),Z2665,Z2665⟩,⟨Z3614,(R Z7254 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3878,Z7591,(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1093 22),(R (R Z4923 u76 76) u90 90),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2033,(R (R Z5763 u36 36) u100 100),Z2033,Z2033⟩,⟨Z2984,(R Z6854 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),(R Z4316 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5099,Z1341,Z1341⟩,⟨(R u44 Z2193 44),(R Z6030 u70 70),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3198,(R Z6993 u70 70),Z3198,Z3198⟩⟩,⟨⟨Z697,Z4648,Z697,Z697⟩,⟨Z1501,Z5311,Z1501,Z1501⟩,⟨(R u49 Z2518 49),Z6298,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R Z7150 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z950,Z4810,Z950,Z950⟩,⟨Z1758,(R Z5571 u90 90),Z1758,Z1758⟩,⟨(R Z2698 u100 100),(R Z6711 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3649,(R Z7308 u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R Z7317 u88 88),(R u1 Z5 1)⟩,⟨Z967,(R (R (R Z4816 u36 36) u90 90) u100 100),Z967,Z967⟩,⟨(R Z1763 u102 102),(R (R Z5598 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6719 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,Z7637,(R u1 Z200 1)⟩,⟨Z1141,(R Z4934 u76 76),Z1141,Z1141⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z5771 u36 36) u100 100),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2992,(R Z6886 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),(R Z4336 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R Z5108 u90 90),Z1366,Z1366⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6046 u70 70) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3203,(R Z7000 u70 70),Z3203,Z3203⟩⟩,⟨⟨Z713,Z4672,Z713,Z713⟩,⟨Z1507,(R Z5425 u90 90),Z1507,Z1507⟩,⟨(R u113 Z2528 113),Z6327,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R Z7170 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7428,(R u65 Z31 65)⟩,⟨Z984,Z4842,Z984,Z984⟩,⟨Z1874,Z5656,Z1874,Z1874⟩,⟨(R u63 Z2815 63),(R Z6748 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z4022,(R Z7732 u118 118),Z300⟩,⟨Z1191,(R (R Z4982 u76 76) u102 102),Z1191,Z1191⟩,⟨Z2119,(R Z5793 u102 102),Z2119,Z2119⟩,⟨(R u127 Z3045 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4412 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1398,(R (R Z5155 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2328,Z6110,Z2328,Z2328⟩,⟨(R u63 Z3242 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4738 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1536,(R (R Z5467 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2546 49),(R (R Z6393 u88 88) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R (R Z7202 u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R (R Z7510 u88 88) u118 118),(R u65 Z70 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4869 u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1932,(R (R Z5715 u36 36) u100 100),Z1932,Z1932⟩,⟨Z2878,Z6769,Z2878,Z2878⟩⟩,⟨⟨Z356,(R (R Z4086 u76 76) u102 102),(R Z7813 u118 118),Z356⟩,⟨Z1251,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1251,Z1251⟩,⟨Z2145,Z5827,Z2145,Z2145⟩,⟨Z3093,(R (R Z6946 u70 70) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z579,Z4548,Z579,Z579⟩,⟨Z1425,(R (R Z5212 u36 36) u100 100),Z1425,Z1425⟩,⟨Z2365,(R Z6174 u82 82),Z2365,Z2365⟩,⟨Z3317,(R Z7082 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4758 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1606,(R Z5514 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2621 113),Z6555,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3566,(R (R Z7225 u82 82) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z147,Z3848,(R (R Z7562 u88 88) u118 118),Z147⟩,⟨(R u22 Z1081 22),Z4901,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2006,Z5751,Z2006,Z2006⟩,⟨(R u113 Z2952 113),(R Z6805 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4164,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1299,(R Z5056 u76 76),Z1299,Z1299⟩,⟨Z2172,Z5970,Z2172,Z2172⟩,⟨(R u127 Z3153 127),(R Z6973 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4588 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R (R Z5269 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6218 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3365,Z7118,Z3365,Z3365⟩⟩,⟨⟨(R u22 Z875 22),Z4783,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,(R Z6623 u118 118),Z2678,Z2678⟩,⟨Z3619,(R Z7271 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7340,(R u1 Z18 1)⟩,⟨Z972,(R Z4821 u90 90),Z972,Z972⟩,⟨(R Z1787 u36 36),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6727 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3982,Z7649,(R u65 Z232 65)⟩,⟨Z1168,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨(R u112 Z2076 112),(R (R Z5776 u36 36) u100 100),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3003,(R Z6895 u70 70),Z3003,Z3003⟩⟩,⟨⟨Z471,Z4358,Z471,Z471⟩,⟨Z1375,Z5124,Z1375,Z1375⟩,⟨(R u44 Z2246 44),(R Z6063 u70 70),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3222,(R Z7009 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R Z721 u70 70),Z4692,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u22 Z1511 22),Z5441,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2532 113),Z6346,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R (R Z7174 u82 82) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7460,(R u1 Z36 1)⟩,⟨Z988,Z4853,Z988,Z988⟩,⟨Z1896,(R (R Z5670 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u127 Z2840 127),(R Z6752 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4038,(R Z7746 u118 118),(R u15 Z318 15)⟩,⟨(R u22 Z1195 22),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2131,(R Z5800 u102 102),Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R (R Z6913 u70 70) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4432 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1402,(R Z5162 u102 102),Z1402,Z1402⟩,⟨Z2338,Z6130,Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R Z7046 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4742 u76 76) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1549 u90 90),(R (R Z5472 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2550 49),(R Z6399 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,(R (R Z7206 u82 82) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R Z7523 u88 88),(R u1 Z92 1)⟩,⟨Z1063,(R Z4875 u102 102),Z1063,Z1063⟩,⟨Z1937,(R Z5719 u102 102),Z1937,Z1937⟩,⟨Z2891,Z6784,Z2891,Z2891⟩⟩,⟨⟨Z366,(R Z4098 u76 76),Z366,Z366⟩,⟨Z1273,(R (R Z5021 u76 76) u102 102),Z1273,Z1273⟩,⟨(R u44 Z2149 44),Z5851,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3112,(R (R Z6950 u70 70) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4555 u36 36) u100 100) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5232 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2369 u48 48),(R Z6182 u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3323,(R Z7086 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z787 79),Z4763,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1629,(R Z5525 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6563 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,(R Z7235 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3861,(R (R Z7566 u88 88) u118 118),(R Z164 u36 36)⟩,⟨(R u22 Z1086 22),(R Z4910 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2019,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2019,Z2019⟩,⟨(R u113 Z2958 113),Z6826,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4188,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1305,Z5070,Z1305,Z1305⟩,⟨Z2182,Z5994,Z2182,Z2182⟩,⟨(R u127 Z3164 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R Z4600 u102 102),Z671,Z671⟩,⟨Z1492,(R (R Z5274 u36 36) u100 100),Z1492,Z1492⟩,⟨(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R Z6226 u82 82) u118 118),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128)⟩,⟨Z3394,Z7127,Z3394,Z3394⟩⟩,⟨⟨Z937,Z4802,Z937,Z937⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5556 u90 90) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2686,(R Z6667 u118 118),Z2686,Z2686⟩,⟨Z3635,(R (R Z7281 u82 82) u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R Z7399 u88 88),(R u65 Z22 65)⟩,⟨Z976,(R (R Z4828 u36 36) u100 100),Z976,Z976⟩,⟨Z1808,(R Z5619 u102 102),Z1808,Z1808⟩,⟨(R u22 Z2757 22),(R Z6731 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3996 u90 90),(R Z7687 u118 118),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R (R Z4968 u76 76) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2105,(R (R Z5781 u36 36) u100 100),Z2105,Z2105⟩,⟨(R Z3013 u90 90),(R Z6900 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z481,(R Z4374 u90 90),Z481,Z481⟩,⟨Z1388,Z5145,Z1388,Z1388⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6079 u70 70),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R (R Z3229 u118 118) u128 128),(R Z7015 u70 70),(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z727 15),Z4724,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u22 Z1515 22),(R Z5455 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2537 113),(R Z6362 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,(R Z7185 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R Z7488 u118 118),(R u1 Z40 1)⟩,⟨Z1004,(R (R (R Z4859 u36 36) u100 100) u102 102),Z1004,Z1004⟩,⟨(R Z1920 u102 102),Z5690,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6756 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4052 u76 76),(R Z7757 u118 118),(R u79 Z334 79)⟩,⟨Z1200,(R (R Z5003 u76 76) u102 102),Z1200,Z1200⟩,⟨Z2136,(R Z5805 u102 102),Z2136,Z2136⟩,⟨(R u127 Z3063 127),(R (R Z6918 u70 70) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1407,Z5173,Z1407,Z1407⟩,⟨(R Z2344 u111 111),Z6146,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3261 127),(R Z7052 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4748 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5492,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6438,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3538,(R (R Z7211 u82 82) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R (R Z7529 u88 88) u118 118),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),Z4884,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1941,Z5730,Z1941,Z1941⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z6795 u88 88),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z376,(R Z4116 u76 76),Z376,Z376⟩,⟨(R Z1286 u90 90),(R (R Z5028 u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2153,Z5872,Z2153,Z2153⟩,⟨(R (R Z3122 u108 108) u128 128),(R (R Z6955 u70 70) u88 88),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4562 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,Z5244,Z1447,Z1447⟩,⟨(R u112 Z2378 112),(R Z6195 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3327,(R Z7092 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4769,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1653 u88 88),(R Z5539 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),Z6590,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,(R (R Z7246 u82 82) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3874,Z7572,(R Z188 u76 76)⟩,⟨(R u22 Z1090 22),(R Z4918 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z2028 u111 111),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2977,Z6840,Z2977,Z2977⟩⟩,⟨⟨Z429,Z4250,Z429,Z429⟩,⟨Z1309,(R (R Z5092 u36 36) u100 100),Z1309,Z1309⟩,⟨(R Z2188 u108 108),(R Z6022 u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3177,(R Z6986 u70 70),Z3177,Z3177⟩⟩,⟨⟨Z694,Z4624,Z694,Z694⟩,⟨Z1497,(R Z5282 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z6238 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3405,Z7136,Z3405,Z3405⟩⟩,⟨⟨Z943,Z4806,Z943,Z943⟩,⟨(R Z1735 u36 36),(R Z5566 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2695,(R Z6703 u118 118),Z2695,Z2695⟩,⟨Z3642,(R (R Z7292 u82 82) u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,Z7412,(R u65 Z26 65)⟩,⟨Z980,Z4836,Z980,Z980⟩,⟨(R Z1815 u100 100),Z5635,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u22 Z2769 22),Z6738,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4010 u36 36) u100 100),(R Z7695 u118 118),(R u22 Z261 22)⟩,⟨(R u22 Z1184 22),(R (R Z4976 u76 76) u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2110,(R (R Z5788 u36 36) u100 100),Z2110,Z2110⟩,⟨(R Z3017 u90 90),(R (R Z6904 u70 70) u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z485,(R Z4392 u90 90),Z485,Z485⟩,⟨Z1393,(R (R Z5150 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2318,(R (R Z6095 u70 70) u118 118),Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4733 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1519,Z5462,Z1519,Z1519⟩,⟨(R u49 Z2542 49),(R Z6379 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,(R Z7191 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R Z7500 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4863 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1928,(R (R Z5710 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2859,(R Z6763 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),(R Z4075 u76 76),(R Z7768 u118 118),(R u79 Z346 79)⟩,⟨Z1235,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1235,Z1235⟩,⟨(R u44 Z2140 44),(R Z5815 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3085 44),(R Z6934 u70 70),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4510,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1411,Z5190,Z1411,Z1411⟩,⟨Z2355,Z6158,Z2355,Z2355⟩,⟨(R u63 Z3268 63),Z7058,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,Z4753,Z758,Z758⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5507,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6486 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R Z7218 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R (R Z7544 u88 88) u118 118),(R u65 Z128 65)⟩,⟨Z1075,Z4891,Z1075,Z1075⟩,⟨Z1977,Z5737,Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z6800 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z386,Z4142,Z386,Z386⟩,⟨Z1292,(R Z5040 u76 76),Z1292,Z1292⟩,⟨Z2168,Z5958,Z2168,Z2168⟩,⟨(R u63 Z3128 63),(R Z6959 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4572 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,Z5265,Z1471,Z1471⟩,⟨(R u112 Z2387 112),(R Z6203 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4777,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1659,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1659,Z1659⟩,⟨(R Z2668 u36 36),Z6598,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3615,(R (R Z7255 u82 82) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3879,Z7604,(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1094 22),(R Z4926 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2034,(R (R Z5766 u36 36) u100 100),Z2034,Z2034⟩,⟨Z2986,(R Z6861 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z5100,Z1343,Z1343⟩,⟨Z2229,(R Z6031 u70 70),Z2229,Z2229⟩,⟨Z3199,(R Z6994 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z703,Z4652,Z703,Z703⟩,⟨(R u22 Z1502 22),(R Z5418 u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2524 49),Z6302,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,Z7159,Z3413,Z3413⟩⟩,⟨⟨Z960,Z4811,Z960,Z960⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5574 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2699 u100 100),(R Z6713 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3651,(R Z7309 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R (R Z7318 u88 88) u118 118),(R u1 Z6 1)⟩,⟨Z969,(R (R Z4817 u90 90) u102 102),Z969,Z969⟩,⟨Z1765,(R Z5599 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R Z6721 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R Z7641 u118 118),(R u1 Z201 1)⟩,⟨Z1153,(R (R Z4952 u76 76) u90 90),Z1153,Z1153⟩,⟨(R u112 Z2064 112),(R (R Z5772 u36 36) u100 100),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2994,(R (R Z6887 u70 70) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),Z4340,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R Z5112 u90 90),Z1369,Z1369⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6047 u70 70) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3209,(R Z7001 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z716,Z4676,Z716,Z716⟩,⟨(R u22 Z1508 22),(R Z5428 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2529 113),Z6338,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,Z7171,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R Z7432 u118 118),(R u65 Z32 65)⟩,⟨Z985,Z4846,Z985,Z985⟩,⟨Z1892,Z5661,Z1892,Z1892⟩,⟨(R u63 Z2826 63),(R Z6749 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4024,Z7741,(R u15 Z308 15)⟩,⟨Z1192,(R Z4984 u76 76),Z1192,Z1192⟩,⟨Z2121,(R Z5795 u102 102),Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R (R Z6909 u70 70) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4418 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1399,(R (R Z5156 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2329,(R Z6115 u88 88),Z2329,Z2329⟩,⟨(R u63 Z3244 63),(R Z7043 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4739 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1542,(R (R Z5468 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2547 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R (R Z7203 u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3792,(R Z7511 u88 88),(R (R Z87 u70 70) u82 82)⟩,⟨Z1023,(R Z4871 u102 102),Z1023,Z1023⟩,⟨Z1933,(R (R Z5716 u36 36) u100 100),Z1933,Z1933⟩,⟨Z2881,Z6776,Z2881,Z2881⟩⟩,⟨⟨Z359,(R (R Z4088 u76 76) u102 102),(R Z7817 u118 118),Z359⟩,⟨Z1254,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1254,Z1254⟩,⟨Z2146,Z5835,Z2146,Z2146⟩,⟨Z3099,(R (R Z6947 u70 70) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u44 Z580 44),Z4550,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1427,Z5219,Z1427,Z1427⟩,⟨Z2366,(R Z6175 u82 82),Z2366,Z2366⟩,⟨Z3318,(R Z7083 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z764 15),(R Z4759 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1617,(R Z5518 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2622 113),Z6558,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z7227 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3854,(R Z7563 u88 88),Z158⟩,⟨(R u22 Z1082 22),Z4902,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2007,Z5752,Z2007,Z2007⟩,⟨(R u113 Z2953 113),(R Z6816 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4168,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1302,Z5058,Z1302,Z1302⟩,⟨Z2179,(R Z5974 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3154 127),(R Z6974 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4592 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,(R (R Z5270 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6219 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3368,Z7119,Z3368,Z3368⟩⟩,⟨⟨Z888,(R Z4799 u90 90),Z888,Z888⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2680,Z6659,Z2680,Z2680⟩,⟨Z3620,(R Z7275 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7350,(R u65 Z19 65)⟩,⟨Z973,(R Z4823 u90 90),Z973,Z973⟩,⟨(R Z1788 u36 36),(R (R Z5610 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2750 u118 118),(R Z6728 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3984,(R Z7650 u118 118),(R u65 Z233 65)⟩,⟨Z1171,(R Z4963 u76 76),Z1171,Z1171⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5777 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3005,(R Z6897 u70 70),Z3005,Z3005⟩⟩,⟨⟨Z472,Z4360,Z472,Z472⟩,⟨Z1376,Z5131,Z1376,Z1376⟩,⟨(R u44 Z2252 44),(R Z6066 u70 70),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z7010 u70 70),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R Z722 u70 70),Z4700,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1512,(R (R Z5444 u36 36) u100 100),Z1512,Z1512⟩,⟨(R u113 Z2533 113),Z6347,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z7176 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R Z7472 u118 118),(R u1 Z37 1)⟩,⟨Z989,Z4856,Z989,Z989⟩,⟨Z1911,(R Z5673 u102 102),Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R Z6753 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4040,Z7747,(R u15 Z320 15)⟩,⟨(R u22 Z1196 22),(R Z4995 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2133,(R Z5801 u102 102),Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,Z4444,Z512,Z512⟩,⟨Z1404,(R Z5163 u102 102),Z1404,Z1404⟩,⟨Z2340,Z6134,Z2340,Z2340⟩,⟨(R u127 Z3256 127),(R Z7047 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4743 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1550 u86 86),(R Z5478 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2551 49),Z6402,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,(R (R Z7207 u82 82) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R Z7524 u88 88),(R u1 Z104 1)⟩,⟨Z1064,Z4876,Z1064,Z1064⟩,⟨Z1938,(R Z5722 u102 102),Z1938,Z1938⟩,⟨(R (R Z2906 u118 118) u128 128),(R Z6791 u118 118),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨Z369,(R Z4100 u76 76),Z369,Z369⟩,⟨(R Z1282 u90 90),(R (R Z5022 u76 76) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2150 44),Z5854,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3118 u108 108) u128 128),(R (R Z6951 u70 70) u88 88),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z586,(R (R (R Z4556 u36 36) u100 100) u102 102),Z586,Z586⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5237 u36 36) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2370 u48 48),(R Z6186 u82 82),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3324,(R Z7087 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4765,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1630,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1630,Z1630⟩,⟨(R u113 Z2633 113),Z6571,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,(R (R Z7236 u82 82) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3866,Z7567,(R Z165 u36 36)⟩,⟨(R u22 Z1087 22),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z2024 u111 111),(R (R (R Z5756 u36 36) u100 100) u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2961,(R Z6827 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),(R Z4200 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1306,Z5072,Z1306,Z1306⟩,⟨(R Z2184 u108 108),Z6007,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6982 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,(R Z4604 u102 102),Z688,Z688⟩,⟨Z1494,(R (R Z5275 u36 36) u100 100),Z1494,Z1494⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R Z6227 u82 82) u118 118),(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3395,Z7131,Z3395,Z3395⟩⟩,⟨⟨Z938,(R (R Z4803 u36 36) u100 100),Z938,Z938⟩,⟨Z1712,(R (R Z5558 u90 90) u102 102),Z1712,Z1712⟩,⟨Z2688,Z6670,Z2688,Z2688⟩,⟨Z3637,(R Z7282 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R Z7400 u88 88),(R u65 Z23 65)⟩,⟨Z977,(R Z4829 u102 102),Z977,Z977⟩,⟨(R Z1812 u100 100),(R Z5622 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u22 Z2762 22),Z6733,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R Z244 u70 70),Z4000,Z7688,(R Z244 u70 70)⟩,⟨(R Z1179 u88 88),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2107,(R (R Z5782 u36 36) u100 100),Z2107,Z2107⟩,⟨(R Z3014 u90 90),(R (R Z6901 u70 70) u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z482,(R Z4378 u90 90),Z482,Z482⟩,⟨Z1389,Z5146,Z1389,Z1389⟩,⟨Z2295,(R Z6087 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R (R Z7020 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4728,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1516,Z5457,Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R Z6363 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R (R Z7186 u82 82) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7491 u88 88),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z4860 u36 36) u100 100),Z1005,Z1005⟩,⟨(R Z1922 u102 102),Z5691,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6760 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4056 u76 76),Z7758,(R u79 Z335 79)⟩,⟨Z1201,(R Z5005 u76 76),Z1201,Z1201⟩,⟨(R u44 Z2137 44),(R Z5806 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3068,(R Z6929 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),Z4464,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1408,Z5175,Z1408,Z1408⟩,⟨(R Z2345 u111 111),Z6147,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7054 u88 88),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4749 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5496,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6442 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3539,(R (R Z7212 u82 82) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R Z7530 u88 88),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),Z4886,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1942,Z5733,Z1942,Z1942⟩,⟨(R u49 Z2920 49),(R Z6796 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z377,(R Z4118 u76 76),Z377,Z377⟩,⟨Z1287,(R Z5029 u76 76),Z1287,Z1287⟩,⟨Z2155,Z5915,Z2155,Z2155⟩,⟨(R (R Z3123 u108 108) u128 128),(R (R Z6956 u70 70) u88 88),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4564 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,(R (R Z5258 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2380,(R Z6198 u82 82),Z2380,Z2380⟩,⟨Z3328,(R (R Z7093 u88 88) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4770 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1655 u128 128),(R Z5540 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2647,Z6591,Z2647,Z2647⟩,⟨Z3595,(R Z7249 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3875,Z7587,(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1091 22),(R Z4919 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R Z2029 u111 111),(R (R Z5761 u36 36) u100 100),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2978,Z6842,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,(R Z5093 u102 102),Z1310,Z1310⟩,⟨Z2189,(R Z6023 u118 118),Z2189,Z2189⟩,⟨Z3194,(R (R Z6990 u70 70) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z695,Z4628,Z695,Z695⟩,⟨Z1499,Z5295,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z6286 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3408,(R Z7143 u118 118),Z3408,Z3408⟩⟩,⟨⟨Z948,Z4807,Z948,Z948⟩,⟨(R Z1736 u36 36),(R Z5567 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2696 u100 100),Z6706,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3644,Z7296,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R Z7421 u118 118),(R u65 Z27 65)⟩,⟨Z981,Z4837,Z981,Z981⟩,⟨Z1817,Z5636,Z1817,Z1817⟩,⟨(R u22 Z2773 22),Z6742,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z262,(R (R Z4012 u36 36) u100 100),Z7697,Z262⟩,⟨(R u22 Z1185 22),(R (R Z4977 u76 76) u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2112,(R Z5789 u102 102),Z2112,Z2112⟩,⟨Z3018,(R (R Z6905 u70 70) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z492,(R Z4396 u90 90),Z492,Z492⟩,⟨Z1394,(R (R Z5151 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2319,(R Z6102 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4734 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u22 Z1520 22),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2543 49),(R Z6387 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,(R Z7193 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R Z7501 u88 88),(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4865 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1929,(R (R Z5711 u36 36) u100 100),Z1929,Z1929⟩,⟨Z2871,(R Z6765 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z349,(R Z4076 u76 76),(R Z7774 u118 118),Z349⟩,⟨Z1236,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1236,Z1236⟩,⟨Z2141,(R Z5816 u102 102),Z2141,Z2141⟩,⟨Z3086,(R Z6935 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4516 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,Z5191,Z1412,Z1412⟩,⟨Z2356,Z6159,Z2356,Z2356⟩,⟨(R u63 Z3269 63),Z7073,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4754 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5508,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6527 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,(R Z7219 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R (R Z7550 u88 88) u118 118),(R u65 Z129 65)⟩,⟨(R u22 Z1077 22),Z4895,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2001,Z5740,Z2001,Z2001⟩,⟨(R u113 Z2943 113),(R Z6802 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z397,Z4146,Z397,Z397⟩,⟨Z1296,(R Z5048 u76 76),Z1296,Z1296⟩,⟨Z2169,Z5959,Z2169,Z2169⟩,⟨(R u63 Z3140 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4580 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,Z5266,Z1478,Z1478⟩,⟨(R u112 Z2390 112),(R Z6207 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4778,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),Z6615,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3616,(R (R Z7263 u82 82) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3880,Z7622,(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1095 22),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2040,(R (R Z5767 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2989,(R Z6881 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),Z4328,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5104 u90 90),Z1355,Z1355⟩,⟨Z2235,(R (R Z6034 u70 70) u82 82),Z2235,Z2235⟩,⟨Z3200,(R Z6995 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z704,Z4656,Z704,Z704⟩,⟨Z1503,(R Z5420 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z7161 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z964,Z4812,Z964,Z964⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5578 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2700,(R (R Z6714 u70 70) u82 82),Z2700,Z2700⟩,⟨Z3661,(R Z7310 u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R Z7319 u88 88),(R u1 Z9 1)⟩,⟨Z970,(R Z4818 u90 90),Z970,Z970⟩,⟨Z1784,Z5601,Z1784,Z1784⟩,⟨(R u113 Z2743 113),(R Z6722 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3976 u76 76),Z7642,(R u1 Z213 1)⟩,⟨Z1154,(R Z4953 u76 76),Z1154,Z1154⟩,⟨(R u112 Z2065 112),(R (R Z5773 u36 36) u100 100),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2997,(R Z6890 u70 70),Z2997,Z2997⟩⟩,⟨⟨Z455,Z4348,Z455,Z455⟩,⟨Z1370,(R (R Z5117 u36 36) u100 100),Z1370,Z1370⟩,⟨(R Z2241 u111 111),(R Z6050 u70 70),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3210,(R (R Z7007 u70 70) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R Z718 u70 70),Z4684,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u22 Z1509 22),(R (R Z5433 u36 36) u100 100),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2530 113),(R Z6342 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7172 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7443,(R u65 Z34 65)⟩,⟨Z986,(R (R Z4849 u36 36) u100 100),Z986,Z986⟩,⟨Z1893,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1893,Z1893⟩,⟨(R u127 Z2834 127),(R (R Z6750 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4028,Z7742,(R u15 Z309 15)⟩,⟨(R u22 Z1193 22),(R Z4988 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2128,(R Z5797 u102 102),Z2128,Z2128⟩,⟨(R u127 Z3050 127),(R (R Z6910 u70 70) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4420 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1400,(R Z5158 u102 102),Z1400,Z1400⟩,⟨Z2330,Z6118,Z2330,Z2330⟩,⟨(R u63 Z3247 63),(R Z7044 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4740 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5470 u36 36) u100 100),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R (R Z7204 u82 82) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R (R Z7520 u88 88) u118 118),Z88⟩,⟨(R u22 Z1025 22),(R Z4873 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1934,(R Z5717 u102 102),Z1934,Z1934⟩,⟨Z2883,(R Z6777 u118 118),Z2883,Z2883⟩⟩,⟨⟨Z364,(R Z4092 u76 76),(R Z7842 u118 118),Z364⟩,⟨Z1259,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1259,Z1259⟩,⟨(R u44 Z2147 44),Z5836,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3101,(R (R Z6948 u70 70) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4553 u36 36) u100 100) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1429,(R Z5222 u90 90),Z1429,Z1429⟩,⟨Z2367,(R (R Z6178 u82 82) u88 88),Z2367,Z2367⟩,⟨Z3319,(R Z7084 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z766 15),Z4760,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1627,(R Z5519 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2623 113),Z6559,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3574,(R Z7228 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z162,Z3858,(R (R Z7564 u88 88) u118 118),Z162⟩,⟨(R u22 Z1083 22),Z4903,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2009,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2009,Z2009⟩,⟨(R u113 Z2955 113),Z6817,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4172,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1303,Z5062,Z1303,Z1303⟩,⟨Z2180,Z5978,Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R Z6976 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4594 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1483,(R (R Z5271 u36 36) u100 100),Z1483,Z1483⟩,⟨(R u112 Z2495 112),(R Z6222 u82 82),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3392,Z7122,Z3392,Z3392⟩⟩,⟨⟨Z917,Z4800,Z917,Z917⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5552 u90 90) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2682,Z6662,Z2682,Z2682⟩,⟨Z3632,(R (R Z7276 u82 82) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7395 u118 118),(R u65 Z20 65)⟩,⟨Z974,(R Z4825 u90 90),Z974,Z974⟩,⟨(R Z1789 u36 36),(R (R Z5614 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,(R (R Z6729 u70 70) u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z237 65),Z3990,(R Z7665 u118 118),(R u65 Z237 65)⟩,⟨Z1174,(R Z4964 u76 76),Z1174,Z1174⟩,⟨Z2083,(R (R Z5778 u36 36) u100 100),Z2083,Z2083⟩,⟨Z3008,(R Z6898 u70 70),Z3008,Z3008⟩⟩,⟨⟨Z475,Z4364,Z475,Z475⟩,⟨Z1381,(R (R Z5138 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u44 Z2258 44),(R Z6070 u70 70),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R Z3225 u118 118) u128 128),(R Z7012 u70 70),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R Z723 u70 70),Z4706,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1513,Z5451,Z1513,Z1513⟩,⟨(R u113 Z2534 113),(R Z6350 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z7177 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z7478,(R u1 Z38 1)⟩,⟨Z990,Z4857,Z990,Z990⟩,⟨(R Z1918 u102 102),(R Z5674 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6754 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4044,(R Z7752 u118 118),(R u79 Z328 79)⟩,⟨(R u22 Z1197 22),(R Z4999 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2134,(R Z5802 u102 102),Z2134,Z2134⟩,⟨(R u127 Z3061 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4448,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1405,Z5165,Z1405,Z1405⟩,⟨(R Z2342 u111 111),Z6135,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3257 127),(R Z7050 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4744 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5479 u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2569 113),Z6414,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3510,(R (R Z7208 u82 82) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R Z7527 u88 88),(R u65 Z115 65)⟩,⟨Z1065,Z4881,Z1065,Z1065⟩,⟨Z1939,(R Z5723 u102 102),Z1939,Z1939⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z6793 u88 88),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z372,(R Z4104 u76 76),Z372,Z372⟩,⟨(R Z1283 u90 90),(R (R Z5023 u76 76) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2151 44),Z5866,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3119 u128 128),(R (R Z6952 u70 70) u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z618,(R (R Z4560 u36 36) u100 100),Z618,Z618⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5238 u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 Z2375 112),(R Z6190 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3325,(R Z7089 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z792 79),Z4766,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1631,(R (R Z5533 u90 90) u102 102),Z1631,Z1631⟩,⟨(R u113 Z2634 113),Z6579,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7239 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z173,Z3868,Z7569,Z173⟩,⟨(R u22 Z1088 22),(R (R Z4912 u76 76) u102 102),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2025 u111 111),(R (R (R Z5758 u36 36) u100 100) u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2965,Z6836,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z423 1),Z4232,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1307,(R Z5088 u90 90),Z1307,Z1307⟩,⟨(R Z2185 u108 108),Z6015,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6983 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,(R Z4612 u102 102),Z689,Z689⟩,⟨Z1495,(R (R Z5276 u36 36) u100 100),Z1495,Z1495⟩,⟨(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R Z6230 u82 82),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128)⟩,⟨Z3397,Z7133,Z3397,Z3397⟩⟩,⟨⟨Z940,(R Z4804 u102 102),Z940,Z940⟩,⟨(R Z1733 u36 36),(R Z5559 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2691,(R Z6695 u118 118),Z2691,Z2691⟩,⟨Z3639,(R (R Z7288 u82 82) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R (R Z7409 u88 88) u118 118),(R u65 Z24 65)⟩,⟨Z978,Z4831,Z978,Z978⟩,⟨(R Z1813 u100 100),(R Z5623 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2767,Z6735,Z2767,Z2767⟩⟩,⟨⟨(R u22 Z250 22),Z4006,Z7689,(R u22 Z250 22)⟩,⟨(R Z1180 u88 88),(R (R (R Z4970 u76 76) u90 90) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2108,(R (R Z5786 u36 36) u100 100),Z2108,Z2108⟩,⟨(R Z3015 u90 90),(R (R Z6902 u70 70) u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z483,(R (R (R Z4384 u36 36) u90 90) u100 100),Z483,Z483⟩,⟨Z1390,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1390,Z1390⟩,⟨Z2300,(R Z6090 u70 70),Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4730,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u22 Z1517 22),Z5458,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2540 113),(R Z6371 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R (R Z7188 u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z7498 u88 88),(R u1 Z42 1)⟩,⟨Z1006,(R (R Z4861 u36 36) u100 100),Z1006,Z1006⟩,⟨Z1925,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1925,Z1925⟩,⟨(R u127 Z2852 127),(R Z6761 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4071 u76 76),(R Z7764 u118 118),(R u79 Z340 79)⟩,⟨Z1202,(R Z5009 u76 76),Z1202,Z1202⟩,⟨(R u44 Z2138 44),(R Z5808 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3071,(R (R Z6930 u70 70) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4466,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1409,Z5176,Z1409,Z1409⟩,⟨(R Z2347 u111 111),Z6154,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3265 63),Z7055,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4750 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5501,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6443 u118 118),Z2594,Z2594⟩,⟨Z3547,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R (R Z7537 u88 88) u118 118),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),Z4887,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1943,Z5735,Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R Z6798 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z378,(R Z4120 u76 76),Z378,Z378⟩,⟨Z1290,(R Z5033 u76 76),Z1290,Z1290⟩,⟨Z2156,(R Z5954 u70 70),Z2156,Z2156⟩,⟨Z3124,(R (R (R Z6957 u70 70) u88 88) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4568 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1469,(R Z5259 u102 102),Z1469,Z1469⟩,⟨Z2381,(R Z6199 u82 82),Z2381,Z2381⟩,⟨Z3351,(R Z7094 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4773,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5541 u90 90),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2656,(R Z6594 u118 118),Z2656,Z2656⟩,⟨Z3613,(R Z7251 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3876,Z7588,(R Z190 u100 100)⟩,⟨(R u22 Z1092 22),(R Z4922 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2030,(R (R Z5762 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2981,(R Z6846 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),(R Z4314 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1311,Z5095,Z1311,Z1311⟩,⟨(R u44 Z2191 44),Z6026,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3195,(R Z6991 u70 70),Z3195,Z3195⟩⟩,⟨⟨Z696,Z4640,Z696,Z696⟩,⟨Z1500,Z5310,Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z6294 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3410,Z7144,Z3410,Z3410⟩⟩,⟨⟨Z949,Z4808,Z949,Z949⟩,⟨Z1737,(R Z5569 u90 90),Z1737,Z1737⟩,⟨(R Z2697 u100 100),(R Z6710 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3647,(R Z7307 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,Z7423,(R u65 Z28 65)⟩,⟨Z982,(R (R Z4839 u36 36) u100 100),Z982,Z982⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨Z2806,(R Z6746 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u22 Z263 22),(R Z4016 u102 102),Z7706,(R u22 Z263 22)⟩,⟨(R u22 Z1186 22),(R Z4980 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2115,(R Z5790 u102 102),Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R (R Z6906 u70 70) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z503,(R Z4400 u90 90),Z503,Z503⟩,⟨Z1395,(R (R Z5152 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2326,(R Z6103 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4736 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1529,(R (R Z5465 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2544 49),(R Z6390 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7196 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R Z7502 u88 88),(R u65 Z63 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4866 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1930,(R (R Z5712 u36 36) u100 100),Z1930,Z1930⟩,⟨Z2872,Z6767,Z2872,Z2872⟩⟩,⟨⟨Z353,(R Z4080 u76 76),(R Z7801 u118 118),Z353⟩,⟨Z1239,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1239,Z1239⟩,⟨Z2142,Z5820,Z2142,Z2142⟩,⟨(R u44 Z3087 44),(R (R Z6944 u70 70) u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z562 u76 76),Z4542,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1413,(R Z5208 u90 90),Z1413,Z1413⟩,⟨Z2357,(R Z6163 u118 118),Z2357,Z2357⟩,⟨(R u63 Z3271 63),Z7076,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4755,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5510 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6539,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3563,(R Z7220 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R (R Z7555 u88 88) u118 118),(R u65 Z130 65)⟩,⟨(R u22 Z1079 22),Z4896,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2002,Z5745,Z2002,Z2002⟩,⟨(R u113 Z2946 113),(R Z6803 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4152 u36 36) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1297,(R Z5054 u76 76),Z1297,Z1297⟩,⟨Z2170,(R Z5962 u82 82),Z2170,Z2170⟩,⟨(R u127 Z3151 127),(R Z6970 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4581 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,Z5267,Z1479,Z1479⟩,⟨(R Z2399 u102 102),(R Z6210 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3359,(R Z7105 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4781,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),Z6619,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3617,(R Z7264 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z3881,(R Z7632 u118 118),Z194⟩,⟨(R u22 Z1096 22),(R (R Z4928 u76 76) u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2046,(R (R Z5768 u36 36) u100 100),Z2046,Z2046⟩,⟨Z2990,(R Z6883 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4330 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1363,Z1363⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6035 u70 70) u82 82),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3201,(R Z6997 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z707,Z4664,Z707,Z707⟩,⟨(R u22 Z1505 22),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2526 113),Z6314,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,Z7162,Z3418,Z3418⟩⟩,⟨⟨Z965,(R Z4813 u90 90),Z965,Z965⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5585 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),(R Z6716 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3663,(R Z7311 u88 88),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25417 ok25417)
