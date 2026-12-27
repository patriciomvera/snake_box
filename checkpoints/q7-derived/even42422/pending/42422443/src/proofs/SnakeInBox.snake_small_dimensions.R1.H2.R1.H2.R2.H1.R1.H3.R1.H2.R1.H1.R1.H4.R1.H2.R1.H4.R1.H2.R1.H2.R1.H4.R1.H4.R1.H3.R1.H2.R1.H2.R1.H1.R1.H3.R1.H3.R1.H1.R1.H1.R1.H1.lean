import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 115459861659686) (lf 57349)) (node (lf 88255274378863047984037892) (lf 963849493148254224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500754599946) (lf 1008919574282502222) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 118753631895640) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033517067) (lf 3539313) (lf 13288308806) (lf 5033517067)) (node (lf 59926403964965) (lf 94569274638376) (lf 59926403964965) (lf 59926403964965)) (node (lf 14161584277) (lf 122609103093772) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 7969885227341442498568) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243008891726479364) (lf 1080958479508570156) (lf 9002983988851651575868) (lf 1243008891726479364)) (node (lf 105565532897448) (lf 7084387488397454164012) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826911) (lf 1004418176765280294) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1062957271447273484) (lf 1056879) (lf 1056879))) (node (node (lf 51129505521685) (lf 131952335061104) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197728417) (lf 123159932829786) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040927463) (lf 1004411580903374904) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 1044926379994693668) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3342673) (lf 134151828045866) (lf 1335443)) (node (lf 8486285992611741450374) (lf 94568469331996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15839346884) (lf 1135030259722158176) (lf 15839346884) (lf 15839346884)) (node (lf 16040911055) (lf 74772964802568) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3359103) (lf 129756465823826) (lf 1171471)) (node (lf 11142328850567594852366) (lf 105564391079976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834326425623) (lf 14966489108) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 1044916484389896204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237127) (lf 1597560) (lf 8560235114981610897478) (lf 1237127)) (node (lf 7010609527555859234970) (lf 8855364991469339918380) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668568) (lf 1062942977796333610) (lf 140752589668568) (lf 140752589668568)) (node (lf 2023663) (lf 1062968266563715084) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 7895963147455695224848) (lf 270351) (lf 270351)) (node (lf 11953940559313576148996) (lf 1008906380142968886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 1004418178778546244) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260709) (lf 753700) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3391835) (lf 129754318340146) (lf 1105927)) (node (lf 128105521160359) (lf 837755297430192156) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412361) (lf 1004400582565707784) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663541484) (lf 91268592222216) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 1044932977064902706) (lf 1187857)) (node (lf 133602945163411) (lf 927833887450136616) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287348809) (lf 1062972117538930708) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599003) (lf 828753594659684364) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416360585) (lf 102265521111098) (lf 1098993765584617552) (lf 12416360585)) (node (lf 106115557187757) (lf 1008901980485648430) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925351) (lf 13557555274) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 107762072190996) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 100065222246416) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 8265069192104676802624) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 1044943972181205062) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 909835981346619428) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 12617121852) (lf 40134926016521)) (node (lf 96218878664843) (lf 8043708243428550230044) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470512453668972421186) (lf 81370235961356) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 129751499767816) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812111379) (lf 837761900606865448) (lf 945857082992246840) (lf 1812111379)) (node (lf 135801968418983) (lf 7084333445201925619756) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 118753631862820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 753676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644179) (lf 981897979403911246) (lf 3959644179) (lf 3959644179)) (node (lf 532543) (lf 138551351017536) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 15571083368) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 8560181044298291658772) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 8265006115321614434320) (lf 1319057) (lf 1319057)) (node (lf 44535120437257) (lf 1080983764853276744) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429734148749317144620) (lf 1099000918181838922) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506497) (lf 1098993765584617508) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 129753513033766) (lf 155659)) (node (lf 30239724216359) (lf 8855446040869469945872) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698537163) (lf 8855419057754612645974) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 1062968266563772504) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 3309941) (lf 13556744266) (lf 13624369291)) (node (lf 33538124849165) (lf 774711499716657192) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449493) (lf 122609640030220) (lf 16443449493) (lf 16443449493)) (node (lf 7986798647) (lf 972852292208951304) (lf 7986798647) (lf 7986798647))) (node (node (lf 151734483853316) (lf 11678277678) (lf 7969885260326791331908) (lf 151734483853316)) (node (lf 67623924949035) (lf 864785691287486508) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 1062972118746890278) (lf 778319) (lf 778319)) (node (lf 974943) (lf 1098989367538040844) (lf 974943) (lf 974943))) (node (node (lf 51131384569877) (lf 7084252365015470014480) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 15033368672) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 1004421476508172344) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 93463857414180) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 8707746001783609655338) (lf 2483101701)) (node (lf 31338833174565) (lf 774704905868115996) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 129755190755423) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 81372987424776) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3539327) (lf 129756868477016) (lf 5301723143)) (node (lf 131403384971407) (lf 119858042454056) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 1004411578487455764) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 101158828146700) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642899) (lf 100066497462326) (lf 945866977925791818) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 963864886311043116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 14966734898) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 9932406804) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 9297915697060171284496) (lf 778255) (lf 778255)) (node (lf 1613957) (lf 9298023806540972556346) (lf 1613957) (lf 1613957)) (node (lf 131957033582820) (lf 1044942872669577284) (lf 131957033582820) (lf 131957033582820)) (node (lf 3211559) (lf 909828284765110308) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 108863999754296) (lf 4765048839)) (node (lf 127555698237606) (lf 864776895194464284) (lf 127555698237606) (lf 127555698237606)) (node (lf 53331750412305) (lf 1004411577682149384) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913395) (lf 765686708812726280) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 774708756574732316) (lf 9002857885863061717048) (lf 10035172900632860393480)) (node (lf 1089971177395601554) (lf 1080956277062434856) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12691900407449987498056) (lf 1564708) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846250203) (lf 891806189405683724) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563942537) (lf 963875884313002048) (lf 127550328897616) (lf 14563942537)) (node (lf 139100906021037) (lf 105565330604086) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990891) (lf 1826896) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 115458653700116) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 123154966773776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120453701) (lf 1080969471739166784) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 1099000917913403462) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 1062958370958917668) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9731907719) (lf 3178861) (lf 127555966140476) (lf 9731907719)) (node (lf 129204227498123) (lf 8043744272225569259548) (lf 129204227498123) (lf 129204227498123)) (node (lf 16309215443) (lf 105014769303564) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 8560117987306438590472) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 92369916461096) (lf 7305793462074738245692) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 102266124582956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 129749620613156) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719085) (lf 846777889042399244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 1135020366734786638) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 15033172040) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 16375513183) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 972858889278717972) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 981863889644355600) (lf 15100813457) (lf 15100813457)) (node (lf 57730333810761) (lf 123153356161096) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091627) (lf 12818546768) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195205) (lf 134148203970596) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 8560262118987189125158) (lf 1204357)) (node (lf 96218610196615) (lf 92369446043676) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698504331) (lf 9298167937122211463254) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 1099008066416705644) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559941) (lf 3449251) (lf 14496235600) (lf 15944059559941)) (node (lf 130304812884139) (lf 8264916056523206393896) (lf 130304812884139) (lf 130304812884139)) (node (lf 134154915823764) (lf 14966030348) (lf 134154915823764) (lf 134154915823764)) (node (lf 16577781975) (lf 81366276538380) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 1335368) (lf 8707908145663846449220) (lf 10537312389)) (node (lf 103916399648923) (lf 927836086473392172) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 1004410480452206634) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 127550328799244) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 8264843985735028801552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 864791188845625398) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1004418178241675324) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 12348489764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 1044928579018293290) (lf 4630618117)) (node (lf 57728185999399) (lf 10469572636) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 105012487553032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242064) (lf 666607517815701512) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745239183) (lf 774708755769425936) (lf 16375513180) (lf 11745239183)) (node (lf 1071961176664227982) (lf 138549740404776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 122605479264276) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 5369004044) (lf 2056315) (lf 2056315))) (node (node (lf 10134659209) (lf 1080963977066709046) (lf 9002956974950468698186) (lf 10134659209)) (node (lf 68723839311931) (lf 8855446056262632734764) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 12819333180) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 945837291111481364) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 7600833256674315042832) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 8265105217603160948794) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131957033582760) (lf 108864469598278) (lf 131957033582760) (lf 131957033582760)) (node (lf 3424553) (lf 1044936275599491108) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 118759604551736) (lf 13355786375)) (node (lf 1400875) (lf 927827290380369948) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 1004418174752014344) (lf 62127843385361) (lf 62127843385361)) (node (lf 8255332403) (lf 107761266884616) (lf 8255332403) (lf 8255332403))) (node (node (lf 87970662170760) (lf 89620667236380) (lf 7748542339243313807416) (lf 87970662170760)) (node (lf 31339772796967) (lf 8855364989270316662824) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777879) (lf 122607894986788) (lf 1777879) (lf 1777879)) (node (lf 2072701) (lf 93464662720524) (lf 2072701) (lf 2072701))) (node (node (lf 972865490509791368) (lf 105564055994432) (lf 8560262143176444936274) (lf 972865490509791368)) (node (lf 139101174472861) (lf 105565599039546) (lf 139101174472861) (lf 139101174472861)) (node (lf 8929278100447367282850) (lf 14497079384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563658807279808) (lf 129752305074196) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 6509830173) (lf 7084369458605781860368) (lf 6509830173) (lf 6509830173)) (node (lf 48933703852103) (lf 1008919572671742024) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846250155) (lf 1004418179181199434) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 1098989367538040868) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454789) (lf 3309933) (lf 13153992772) (lf 92918464454789)) (node (lf 6862972516324592599178) (lf 981870488727535644) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16309182611) (lf 778252) (lf 16309182611) (lf 16309182611)) (node (lf 1675405039932162148) (lf 7969840191345168711688) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 14161191059) (lf 837764099630121004) (lf 891816085681651772) (lf 14161191059)) (node (lf 35737953558569) (lf 117659287601196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126021967331803290) (lf 12819152934) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975724) (lf 972878680487821324) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111123) (lf 117658683899990) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 119860592590926) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1004411580500721714) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 972858889547218964) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 1134986279256653840) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 8043744299713359953998) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726061) (lf 972892974609006674) (lf 15906726061) (lf 15906726061)) (node (lf 3342661) (lf 6936741474914936373286) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 11409162282) (lf 1335431)) (node (lf 100617059360903) (lf 8043537106642709839900) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 9298239996915272777818) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 9126903816) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 16375513168) (lf 9887652990688889487364)) (node (lf 129754989961386) (lf 95668786282536) (lf 129754989961386) (lf 129754989961386)) (node (lf 1761367) (lf 1004393986301149204) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 81369229328396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 16107462768) (lf 7969903275824812474438) (lf 1237015)) (node (lf 138001394393243) (lf 1080958476085690412) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332287299617) (lf 122606955659306) (lf 53332287299617) (lf 53332287299617)) (node (lf 2056439) (lf 1044950569250865164) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413228692) (lf 6715371526736136437776) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728707) (lf 1008906378532159542) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 1004411581708681284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 13556596772) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 11946033202) (lf 10000343173)) (node (lf 57727112224777) (lf 131951865233436) (lf 57727112224777) (lf 57727112224777)) (node (lf 999912930287337614) (lf 860280996443275272) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303419347177) (lf 828737101985251336) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 89619861930000) (lf 828760193340211250) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 8265006128515753967656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061571222) (lf 1004421474092253204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255332411) (lf 127550328438796) (lf 8255332411) (lf 8255332411))) (node (node (lf 14564139159) (lf 963872585778118714) (lf 9003056054142271029322) (lf 14564139159)) (node (lf 35738221912093) (lf 1135001672419835948) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 14966882372) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 93468420816916) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 9297933711458680799248) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 1008911876090298432) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 972886383981690950) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 1044938474622779428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 134152767569976) (lf 13355901063)) (node (lf 58827831894059) (lf 1080949679992668188) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716465226540187664) (lf 1044909887320743944) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16443662547) (lf 115457848393736) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 1008895937198424092) (lf 101161244426296) (lf 87970662170760)) (node (lf 93696104730989123407855638) (lf 1008898683561574440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 122609103093796) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 13153894412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972878685320413320) (lf 123156241842248) (lf 1044953867785830488) (lf 972878685320413320)) (node (lf 1135012671898730652) (lf 12885491776) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 778332) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 828743701471100948) (lf 3260675) (lf 3260675))) (node (node (lf 1319069) (lf 819734305072136208) (lf 1319069) (lf 1319069)) (node (lf 48933166964745) (lf 981902372551442504) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930667) (lf 122609103241290) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 127550328799268) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3408241) (lf 129755526299716) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1080949680529866780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564352197) (lf 103360468844556) (lf 14564352197) (lf 14564352197)) (node (lf 16980549861) (lf 882780299124572168) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 927836092177694764) (lf 1098981670956695612) (lf 14161240211)) (node (lf 1405189058732695606) (lf 138550008840236) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725987057693) (lf 1004410480183771174) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703804) (lf 103359462211596) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8043618171440365453450) (lf 1135026963804553306) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 119861129461846) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 1062947375842844722) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 11140382756) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 8855364976076177129488) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 8265123242996786741326) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 1044950569250971730) (lf 16980517101) (lf 16980517101)) (node (lf 3293511) (lf 107763280150566) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 118758396592166) (lf 90117)) (node (lf 10773348921001831055364) (lf 9298122862643030704144) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328513094792527882) (lf 9298167932724164952142) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 122610042765400) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476787339) (lf 3178869) (lf 127556637229126) (lf 11476787339)) (node (lf 33538124898317) (lf 6715389554328785485864) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443400341) (lf 12818448396) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 8560181037701221892104) (lf 8121147447) (lf 8121147447))) (node (node (lf 151734483853330) (lf 94568939716652) (lf 1044938474623041596) (lf 151734483853330)) (node (lf 1531963) (lf 837764093523214380) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1004421475300212774) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 1062958370958917644) (lf 1056863) (lf 1056863))) (node (node (lf 51129505521677) (lf 1135039058432458864) (lf 51129505521677) (lf 51129505521677)) (node (lf 869299194305118368) (lf 14630715482) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577798375) (lf 1004413779926663224) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 11408850980) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 846770193803214890) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 774704902646890524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1933514) (lf 122604673818632) (lf 1933514) (lf 1933514)) (node (lf 16040911023) (lf 1044909887320064008) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3383707) (lf 134154512400466) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 11274879016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151174) (lf 1004400583371014164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528305946681) (lf 91262015537164) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1499287) (lf 16912769148) (lf 972886377337913414) (lf 1499287)) (node (lf 9224227824150620029098) (lf 9298086849239174463532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958062240) (lf 1062972119015325738) (lf 123709958062240) (lf 123709958062240)) (node (lf 2023647) (lf 127550328897548) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 8264898028930557345808) (lf 778273) (lf 778273)) (node (lf 11953940559313576148996) (lf 864793387868880954) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 972885278027612228) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309861) (lf 15570108452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 134152364916786) (lf 2617319431)) (node (lf 128104447402121) (lf 8264979100320919928860) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434569) (lf 1004403881100640264) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663541480) (lf 6789149491433807593480) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44531361898509) (lf 1080953530431176720) (lf 7969840217733447778360) (lf 44531361898509)) (node (lf 133603213598867) (lf 963862685005971496) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769431) (lf 1099000914557960212) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 846767993437601804) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563844233) (lf 1135009371618508858) (lf 118753430536272) (lf 14563844233)) (node (lf 106115557187741) (lf 95665565270062) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 13556768842) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 108861583835156) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826967) (lf 105562780467216) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 8043744292016778559552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 1062958370959122502) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 945864778902454308) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3342691) (lf 115461338054716) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 8265069172313467502620) (lf 129204361732267) (lf 129204361732267)) (node (lf 12470512451469747699730) (lf 122605478772748) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315699) (lf 134149546344456) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 92369916067880) (lf 9002956965054864048184) (lf 3422724115)) (node (lf 135801968320663) (lf 783720897994670124) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 122610042732580) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 15570108428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107127827) (lf 1008919577168183374) (lf 6107127827) (lf 6107127827)) (node (lf 516155) (lf 13825065032) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 15839256684) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 909808493958610964) (lf 3178761) (lf 3178761))) (node (node (lf 1581217) (lf 864770301345923088) (lf 1581217) (lf 1581217)) (node (lf 57730333745221) (lf 119854821228616) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788193594314407980) (lf 115461539381328) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522881) (lf 1044953867785797668) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 134151559610406) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1008885489422041104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 981902374564741206) (lf 15772278987) (lf 15772278987)) (node (lf 7584211023) (lf 1062972122102333528) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3342709) (lf 127556905664586) (lf 13624500363)) (node (lf 59927477723173) (lf 7600833269868454576168) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443285653) (lf 118753631862796) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 74772965359624) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 12215148598) (lf 8560181070686570725444) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 8265006130714777223212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 1099000915765919782) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 115454224498700) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 702640711539064848) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 138553498501216) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 101161445851192) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 972870983906312228) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 8707755008982864412714) (lf 4630585349)) (node (lf 22542605918217) (lf 9297933718055750565916) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 122604673400840) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 6936642379230459625480) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301985295) (lf 92369916026920) (lf 134154915053656) (lf 5301985295)) (node (lf 855780147877691534) (lf 123156577386536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415315) (lf 909808494965243924) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643491687329514818043960) (lf 107756703219724) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159239) (lf 927841589735833654) (lf 972888576092667978) (lf 12282159239)) (node (lf 1548349) (lf 8265123224305089069100) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 12348547128) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 828743699055018004) (lf 1827007) (lf 1827007))) (node (node (lf 86441664369572614215221262) (lf 94567664025616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 927843783054786618) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 1062972120760156228) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260711) (lf 101160438923300) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9597689991) (lf 3293533) (lf 111063023042616) (lf 9597689991)) (node (lf 127554691580040) (lf 8265006121918684200988) (lf 127554691580040) (lf 127554691580040)) (node (lf 62127843434513) (lf 1004413776705437704) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 97865662087176) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512728588) (lf 10940022812) (lf 7305793459875714990136) (lf 10035389081661512728588)) (node (lf 1089973376418857106) (lf 92367030386728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1549291054346977352) (lf 778276) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16846250171) (lf 93463857414156) (lf 16846250171) (lf 16846250171))) (node (node (lf 14564139169) (lf 981890282822516800) (lf 134148203970640) (lf 14564139169)) (node (lf 139100906021021) (lf 12214403126) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 14094426194) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 118757188632596) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 131951059927056) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1135012667536113728) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 111063492853834) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 111056043720740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92918464454791) (lf 3195245) (lf 129754989428796) (lf 92918464454791)) (node (lf 102816082649227) (lf 8265105201110486532124) (lf 102816082649227) (lf 102816082649227)) (node (lf 14430134419) (lf 93464864047116) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867123) (lf 7231970428395444469768) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 1134999476013858856) (lf 882808886426894396) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 105564659515436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 129757338239012) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224719037) (lf 882806686598234124) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550643867) (lf 1008923975214694486) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 16107044936) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 16376389748) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 81370035126292) (lf 3326217) (lf 3326217))) (node (node (lf 15101075617) (lf 1008885487811231760) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852041) (lf 1135030259721961544) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 14966030416) (lf 16175177963) (lf 16175177963)) (node (lf 3227973) (lf 1062977062656868388) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 97867943788586) (lf 1335429)) (node (lf 127005338443943) (lf 6715371533333206204444) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772246155) (lf 1135024762164019286) (lf 15772246155) (lf 15772246155)) (node (lf 7449731119) (lf 666607512983797768) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 3473785) (lf 753744) (lf 24740957921293)) (node (lf 12617883818) (lf 8855211866882985787432) (lf 12617883818) (lf 12617883818)) (node (lf 1098997070428668052) (lf 129757338238988) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577781943) (lf 9932275724) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286293) (lf 13825761358) (lf 9003056050843736145988) (lf 1286293)) (node (lf 138001394393267) (lf 963864884029227052) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 891817740988891178) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 129749620490252) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 9297861653864642740240) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 8265006136212335362102) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1044938474623066172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 12616957988) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 1062942977796210730) (lf 2483200005)) (node (lf 57727112241161) (lf 113260167282716) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 74773166325768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323209296) (lf 747672307484622856) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892722831) (lf 10939924496) (lf 129757942218856) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 819747495990444072) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 945837291984273428) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 115454224138252) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416376981) (lf 864793393975787578) (lf 8560262138778398425162) (lf 12416376981)) (node (lf 33539064438813) (lf 1008900882584829996) (lf 33539064438813) (lf 33539064438813)) (node (lf 876579) (lf 14966816828) (lf 876579) (lf 876579)) (node (lf 8658067569) (lf 81370034765844) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 7895981161854204739600) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 9298167921729048674362) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033566376) (lf 122608834707526) (lf 131957033566376) (lf 131957033566376)) (node (lf 3162411) (lf 103359462211620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 12348784696) (lf 11208351879)) (node (lf 32438747504683) (lf 963856087936204828) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192721) (lf 972852292678778888) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 108860778528776) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170760) (lf 927831143905607708) (lf 909828285973217336) (lf 87970662170760)) (node (lf 30239992635415) (lf 8265105207707556298792) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 122608700391460) (lf 15101272279) (lf 15101272279)) (node (lf 68727732019293) (lf 11945787404) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 972878685320429716) (lf 1135012670153392192) (lf 1044950569250947154) (lf 972878685320429716)) (node (lf 139100905906333) (lf 12482838586) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 14496292952) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 134150351650836) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 819734301850910736) (lf 4362346513) (lf 4362346513)) (node (lf 57729796874311) (lf 1080977167783411784) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 972888576562495562) (lf 15772246187) (lf 15772246187)) (node (lf 3473723) (lf 115454224498724) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11342520453) (lf 3342701) (lf 118760409858116) (lf 11342520453)) (node (lf 8633913991695816810658) (lf 8855446047466539712540) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361377491) (lf 1826828) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407238955417700) (lf 846751502910849032) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 972880879511273532) (lf 12013723795)) (node (lf 66524816023607) (lf 123156845821996) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 14966636582) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 101161244229644) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627467) (lf 1008926174237950042) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 123159127523406) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 1004418177570586674) (lf 16443547845) (lf 16443547845)) (node (lf 3260685) (lf 8560262109091584475156) (lf 3260685) (lf 3260685))) (node (node (lf 352291) (lf 7896134284241535614992) (lf 352291) (lf 352291)) (node (lf 99135754527523827993837576) (lf 8265105228598277226574) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 139104396091621) (lf 1004421478253002834) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 97867675353126) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 118758665027626) (lf 1597575)) (node (lf 127005875364007) (lf 8855193845887406506012) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463941) (lf 1135026961187274842) (lf 15906463941) (lf 15906463941)) (node (lf 16175194287) (lf 828737101985054728) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652997286160605194) (lf 3391869) (lf 118761349382226) (lf 9887652997286160605194)) (node (lf 15839232173) (lf 783718698971414568) (lf 15839232173) (lf 15839232173)) (node (lf 48934106587207) (lf 1004396185324437524) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440295513) (lf 945837291111350284) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838659603) (lf 983075) (lf 972886377069412422) (lf 5838659603)) (node (lf 102816351084699) (lf 94566053642284) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 1004418177033715754) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 1098993765584617484) (lf 2056431) (lf 2056431))) (node (node (lf 103364831715482) (lf 7084306408210998558736) (lf 103364831715482) (lf 103364831715482)) (node (lf 1613893) (lf 100063611781174) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 909834883244310596) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 655396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3227993) (lf 118759201898546) (lf 13221568645)) (node (lf 57728185999369) (lf 10469965852) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998050958) (lf 12818907144) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 846751500763168776) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 972875381953134642) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 8855301938875533361192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061472918) (lf 122605479362580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 134148203511820) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805747849) (lf 981886984287633466) (lf 972892974139195472) (lf 10805747849)) (node (lf 68723839311917) (lf 11677925422) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 13289119814) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 97866467393556) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 783705504831881232) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 1080969471201968192) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 972886377539240006) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 1044942872669356068) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 107764756545596) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 85769960620060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1062924286098661384) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 118756383326216) (lf 16443662515) (lf 16443662515))) (node (node (lf 10738606216) (lf 1134996726765027356) (lf 1044936275599687736) (lf 10738606216)) (node (lf 101717107957927) (lf 1080956277599633448) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978123) (lf 14965932068) (lf 67626206978123) (lf 67626206978123)) (node (lf 68726792364093) (lf 655372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 131952334995528) (lf 9003056061838852423768) (lf 1269787)) (node (lf 9298023808194401632412) (lf 119859653066816) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047258149) (lf 1826908) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 846758099175309332) (lf 3285391) (lf 3285391))) (node (node (lf 10805813393) (lf 837748700360425488) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 1008923970718318664) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930661) (lf 1044946171204460618) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 129749620490276) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 134153572876356) (lf 2885787659)) (node (lf 1417261) (lf 9298239962830412316700) (lf 1417261) (lf 1417261)) (node (lf 16443449555) (lf 108858027065356) (lf 16443449555) (lf 16443449555)) (node (lf 138554908754148) (lf 7969876220142187741192) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161436819) (lf 963864889196724268) (lf 972880879779774524) (lf 14161436819)) (node (lf 12953526455) (lf 7084369473998944649260) (lf 12953526455) (lf 12953526455)) (node (lf 1567320846489067610) (lf 1004411579695415334) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609204256956) (lf 972880879511109644) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1286173) (lf 1080987066810892384) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568800) (lf 123159664394326) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798663) (lf 1062972119552196658) (lf 7986798663) (lf 7986798663)) (node (lf 3408145) (lf 828753594659684388) (lf 3408145) (lf 3408145))) (node (node (lf 1466531) (lf 927820696129224720) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 981897976518230094) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091565) (lf 1062964968028889170) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342663) (lf 108862791794726) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 11140825126) (lf 155653)) (node (lf 10773348923200854310916) (lf 8265123208911926280208) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519691862294538) (lf 1080977168320561230) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9298240007368016167084) (lf 1044953867785855064) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624270987) (lf 3228021) (lf 13556645962) (lf 13624270987)) (node (lf 59927477723179) (lf 6862963506918730334248) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443449541) (lf 14965932044) (lf 16443449541) (lf 16443449541)) (node (lf 7986896983) (lf 7748542312855034740744) (lf 7986896983) (lf 7986896983))) (node (node (lf 151734014066692) (lf 107213927415852) (lf 9003056046445689634876) (lf 151734014066692)) (node (lf 33539064487979) (lf 837764096744439852) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 122606687322150) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 945866977925742604) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 6198808649475800924176) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151800) (lf 138553095848026) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 122607895183416) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 882798990016725028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3195219) (lf 7969840210036866383914) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8043555121041219354652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15839346884) (lf 122605479125012) (lf 15839346884) (lf 15839346884)) (node (lf 16040714415) (lf 1098953083653816328) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3441023) (lf 14496268376) (lf 5301739535)) (node (lf 96218744414351) (lf 113260972589096) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 1004403881905946644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 294924) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1761431) (lf 837769597188259894) (lf 8560262136579375169606) (lf 1761431)) (node (lf 9224227824150620029082) (lf 8265105209906579554348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 1099000916034355242) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023615) (lf 134148203970572) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 8855193839290336739344) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 8265006138411358617658) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404841) (lf 1004421477313478724) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 15838576676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 103366441533496) (lf 4764803079)) (node (lf 128105521160329) (lf 837755300651417628) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523123217) (lf 882780300131205128) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663525096) (lf 8560036922513145774088) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44531361882121) (lf 1134996725959720976) (lf 846777891189915704) (lf 44531361882121)) (node (lf 837769598262853778) (lf 981877083783888936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 122606686879780) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 11408850956) (lf 16846315739) (lf 16846315739))) (node (node (lf 14564139157) (lf 105564055601216) (lf 1044953867785797712) (lf 14564139157)) (node (lf 139101174472891) (lf 8265069182209072152622) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 14966931530) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 111060607123476) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564815) (lf 9664266256) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 1008911877701107776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 1062972120894373958) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 108857825738788) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 118759872987196) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 8855364982673246896156) (lf 102815948431499) (lf 102815948431499)) (node (lf 12470512453668770955282) (lf 14965571596) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16309182643) (lf 7231952413996934955016) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 1008898686447255592) (lf 8560262128882793775160) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 8264925065921484406828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 14966030372) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 15838576652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389979) (lf 1008919579315667022) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 14362001480) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 15838576735) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 8560199058696801173524) (lf 3211529) (lf 3211529))) (node (node (lf 1843361) (lf 927820693310603280) (lf 1843361) (lf 1843361)) (node (lf 48933166948361) (lf 1135026961187029064) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788191944845590572) (lf 122609640030288) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3547567) (lf 1062968266563715108) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 8560118003799113007142) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 9298167898639304491024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 9298140915524447191126) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 1099000919121363032) (lf 7584210991) (lf 7584210991))) (node (node (lf 909820593553129611) (lf 3252619) (lf 134153975529546) (lf 909820593553129611)) (node (lf 59926403915789) (lf 7895981175048344272936) (lf 59926403915789) (lf 59926403915789)) (node (lf 134154915823812) (lf 122610042732556) (lf 134154915823812) (lf 134154915823812)) (node (lf 16577880279) (lf 1044909887320621064) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220755) (lf 12483584058) (lf 972885277557784644) (lf 1220755)) (node (lf 94905178124558541550600218) (lf 864785694508711980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 12819185706) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 118753162035212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 7600761199080276983824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581699) (lf 16107110512) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1062972119954849848) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 93464662720548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 972870983906623530) (lf 1409392645)) (node (lf 57727112241189) (lf 102265050841116) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 666607518017028104) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242088) (lf 7453151213295266594824) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 15570108508) (lf 9731956875)) (node (lf 1071961176664260774) (lf 131952670539816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 1004413777510744084) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 108856349065228) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642887) (lf 963870386754863158) (lf 945866978596896842) (lf 14429642887)) (node (lf 35738222026797) (lf 8855419034664868462636) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 12819300408) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 891794094777729044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 7084324422609508073488) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 1008908577555415098) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461608) (lf 1099000917779185732) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309863) (lf 945857082320945188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 12348686392) (lf 10134560903)) (node (lf 1044936279962468488) (lf 864776898415689756) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192777) (lf 122604673957896) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679219) (lf 101164197019656) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512728584) (lf 837759151358033948) (lf 8560172056890246201400) (lf 10035389081661512728584)) (node (lf 8929061901273685835922) (lf 1134999473396187176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956297288) (lf 1826852) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 16846119099) (lf 945849385739436044) (lf 16846119099) (lf 16846119099))) (node (node (lf 14564139145) (lf 1008911880586788928) (lf 1062977062656868432) (lf 14564139145)) (node (lf 106115557073053) (lf 123157516910646) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990851) (lf 14093639762) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 9932865556) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 9664659472) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 963883575726948424) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 122609103142986) (lf 16040943787) (lf 16040943787)) (node (lf 3326265) (lf 945866977925742628) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11342520455) (lf 3244397) (lf 134153036005436) (lf 11342520455)) (node (lf 129205167055019) (lf 9298122869240100470812) (lf 129205167055019) (lf 129205167055019)) (node (lf 16309248211) (lf 122606955347980) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250681444) (lf 7305757404690416893960) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 11544059948) (lf 7969876248729490063420) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 11543314476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 134155384815652) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141304224653501) (lf 101160438923276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698127515) (lf 1008923977362178134) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 983112) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 1004403883919212594) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 1044916484390387732) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 1080943082922901520) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 131949449314376) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 129757338239056) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260741) (lf 1099005860212703268) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 101166478721066) (lf 1138823)) (node (lf 100616656707719) (lf 7084306414808068325404) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 8855446081551400173658) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 74769206706184) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 15570108496) (lf 80999653353768227677749252)) (node (lf 129754989961386) (lf 774711502937882664) (lf 129754989961386) (lf 129754989961386)) (node (lf 134154513055892) (lf 134155384815628) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577650871) (lf 828743699054886924) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220741) (lf 14631067738) (lf 9003074065242245660740) (lf 1220741)) (node (lf 103916399583387) (lf 981879282807144492) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 1004411579963850794) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105567) (lf 134148203872268) (lf 2105567) (lf 2105567))) (node (node (lf 846764701413228692) (lf 6346436645261274316816) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1630403) (lf 927841584031531062) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1062952873400983612) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 13153894436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 8707836073776157229098) (lf 4630683653)) (node (lf 31338833158153) (lf 119857237147676) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 122604673597448) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132188991568) (lf 765686706262540296) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 134155988795496) (lf 11745222795)) (node (lf 1466419) (lf 8264961092519480180776) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1004418175557320724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 118753161674764) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416376969) (lf 102265520717882) (lf 1044946171204436042) (lf 12416376969)) (node (lf 68723570860077) (lf 9298167914032467279916) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 13154902084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 1044916484390027284) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 8264916043329066860560) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 927847081589669952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 945864779774967878) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 972880879511109668) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 127555697705016) (lf 13355835527)) (node (lf 25841543503883) (lf 981870486714122268) (lf 25841543503883) (lf 25841543503883)) (node (lf 12396716473473078771784) (lf 1004421473286946824) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577896691) (lf 111059801817096) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948680) (lf 963859940924637212) (lf 945857082321141816) (lf 9731948680)) (node (lf 65424633258023) (lf 963862687287787560) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843417) (lf 108858027065380) (lf 1843417) (lf 1843417)) (node (lf 68727329366109) (lf 12348489740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972878684649324680) (lf 113260637044808) (lf 1098993765584699474) (lf 972878684649324680)) (node (lf 864795044787617948) (lf 12483231802) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315726437) (lf 14967046232) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 6936804515414115024916) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 7600878292670588829712) (lf 6509830161) (lf 6509830161)) (node (lf 44535120453641) (lf 113257751363656) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 1004421477716131914) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 118753162035236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11342585993) (lf 3285391) (lf 13154091076) (lf 11342585993)) (node (lf 8633859947400709554314) (lf 1008892086491807772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605092909203) (lf 122607492284428) (lf 133605092909203) (lf 133605092909203)) (node (lf 1675407239156768868) (lf 8560136001704948105224) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 14161207443) (lf 94568939323436) (lf 103360267681852) (lf 14161207443)) (node (lf 66524279136297) (lf 131952938975276) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 1004400584578973734) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 1044936275599491084) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111115) (lf 1008926176385433690) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 131955220676686) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1004421476105519154) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 1044916484390486036) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 8043708236831480463376) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 8855401038958056620110) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175177957) (lf 115455097012306) (lf 16175177957) (lf 16175177957)) (node (lf 3211591) (lf 101166210285606) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 127554758180906) (lf 1204363)) (node (lf 6715398561535624495238) (lf 756690507358601244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15839346884) (lf 1080987063925211232) (lf 15839346884) (lf 15839346884)) (node (lf 16040943823) (lf 846751500762972168) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 14093615186) (lf 9887652997285959254020)) (node (lf 1433647) (lf 100066832859176) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 12819005460) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926621122665) (lf 972858889278226444) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 1335416) (lf 1044943972181082182) (lf 5838921751)) (node (lf 138001260109995) (lf 1135001672419442732) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 1004421475568648234) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 118753430536204) (lf 2056415) (lf 2056415))) (node (node (lf 103364630364308) (lf 756683907067609104) (lf 103364630364308) (lf 103364630364308)) (node (lf 1459221259681833026) (lf 8265069186607118663734) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 66527500509225) (lf 1004413780731969604) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 14093533220) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 11946131506) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 138548935098396) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998018190) (lf 9127583752) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731837160) (lf 74772159692808) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 963859940119330832) (lf 7969939293626715226162) (lf 13892968591)) (node (lf 102816619585683) (lf 864783495485456424) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 1044916484390510612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 765703198936973324) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458901) (lf 1008908582051905594) (lf 115454895603792) (lf 12416458901)) (node (lf 68723839311901) (lf 927837185985019950) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 13288333382) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 101165002326036) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 7600842263873569800208) (lf 1826971) (lf 1826971)) (node (lf 127007486173319) (lf 105561169920064) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960523) (lf 1004421477447696454) (lf 7449960523) (lf 7449960523)) (node (lf 3457327) (lf 1062957271447273508) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 108864268189756) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 1134992876326420508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026216531) (lf 1062972116733624328) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 9127559176) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 774711505823563816) (lf 1062950674377605176) (lf 1204243)) (node (lf 135802102669491) (lf 1134999473396580392) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 115455096930340) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419772) (lf 14093533196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 10939727944) (lf 1099005860212703324) (lf 3959660571)) (node (lf 1135011022429847708) (lf 123158187999296) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852630117) (lf 15570821224) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 7969840197942238478356) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 864770298124697616) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852101) (lf 1135024762163740744) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930605) (lf 1062960569982378058) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440961) (lf 115454895603748) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 13288210502) (lf 5033271307)) (node (lf 33538124898341) (lf 1134992876326813724) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564352149) (lf 122608834625548) (lf 14564352149) (lf 14564352149)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 981879287706239020) (lf 8560262131081817030716) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 819749695013699628) (lf 12416639145) (lf 12416639145)) (node (lf 1567305453124927516) (lf 1004413778718703654) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056891) (lf 103360267517964) (lf 1056891) (lf 1056891))) (node (node (lf 51129237069845) (lf 123156242038880) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557171361) (lf 14362280022) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798631) (lf 1099000916571226162) (lf 7986798631) (lf 7986798631)) (node (lf 3457297) (lf 846767993437601828) (lf 3457297) (lf 3457297))) (node (node (lf 10773096719422698307588) (lf 9298086833846011674640) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 50033081278475) (lf 9298140911126400680014) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177901) (lf 1062972121699680338) (lf 16175177901) (lf 16175177901)) (node (lf 3375433) (lf 111061815083046) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 127554489745446) (lf 155655)) (node (lf 1368103) (lf 9298140877041540218896) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 8265123247394833252438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1044957723592818776) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3277173) (lf 118760812511306) (lf 11476885643)) (node (lf 59926403964941) (lf 7084324435803647606824) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564237461) (lf 115455096930316) (lf 14564237461) (lf 14564237461)) (node (lf 7986896951) (lf 909801897694150664) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243008891726479364) (lf 1135001675037114412) (lf 891820483728162884) (lf 1243008891726479364)) (node (lf 32439015923739) (lf 9297996777246626889772) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 1044957720237375526) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 111056849027084) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 85771570872336) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151776) (lf 131956428636256) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 1004418177973239864) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 891806189405683748) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 846770194608521258) (lf 1409359877)) (node (lf 1384489) (lf 8264916049926136627228) (lf 1384489) (lf 1384489)) (node (lf 1933508) (lf 127556167467103) (lf 1933508) (lf 1933508)) (node (lf 8855513644349823500462) (lf 666607514057605128) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723147) (lf 3506559) (lf 127557845188696) (lf 5301723147)) (node (lf 131403384971431) (lf 117659019165736) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 1004410478975811604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 97859890610188) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 9003056051943247773766) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 8855401020266358947884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564909216) (lf 12819251250) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1958111) (lf 1099005860212703244) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 756683910288834576) (lf 778267) (lf 778267)) (node (lf 1876165) (lf 864793391090106426) (lf 1876165) (lf 1876165)) (node (lf 132506789388457) (lf 107758515617860) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 16375513124) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3244381) (lf 107764488110136) (lf 4764917767)) (node (lf 101166412513416) (lf 9297996768450533867548) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192783) (lf 1004410478170505224) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 6936741458422261956616) (lf 1990771) (lf 1990771))) (node (node (lf 44532435656717) (lf 756694358065217564) (lf 8560136028093227171896) (lf 44532435656717)) (node (lf 1089973376620322978) (lf 1008898681950765096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526963769417) (lf 122606955348004) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315707) (lf 882798990016725004) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458889) (lf 927847087293972544) (lf 1098997064119550032) (lf 12416458889)) (node (lf 103916399599773) (lf 8265105211006091182126) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892515) (lf 1564752) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 9932767252) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826959) (lf 113259361976336) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 9298167925027583557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 1098987173548294214) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 1044943972181000228) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205152082650513412) (lf 3260777) (lf 12617220156) (lf 9740205152082650513412)) (node (lf 129205167038635) (lf 9298086840443081441308) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698602707) (lf 122606686879756) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056519836713138) (lf 7305739390291907379208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422773267) (lf 1080956280485314600) (lf 1098979471933538360) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 100067101294636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 127550328922148) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 16375513100) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361555) (lf 1080977171206242382) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 14630469704) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 16376127604) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 945837291111841812) (lf 3260681) (lf 3260681))) (node (node (lf 12953329809) (lf 963849490866438160) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 1080987063388209224) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314358828) (lf 122610042732624) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178821) (lf 127550328897572) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 846767995585265702) (lf 1138821)) (node (lf 100617059377319) (lf 6346436651858344083484) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772377291) (lf 8855446079352376918102) (lf 15772377291) (lf 15772377291)) (node (lf 7449960495) (lf 129757338239068) (lf 7449960495) (lf 7449960495))) (node (node (lf 24740152582155) (lf 3424633) (lf 14093533264) (lf 24740152582155)) (node (lf 59927477723149) (lf 8043555127638289121320) (lf 59927477723149) (lf 59927477723149)) (node (lf 118761350267028) (lf 6376095756) (lf 118761350267028) (lf 118761350267028)) (node (lf 16577880247) (lf 8560262102494514708488) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 12886237248) (lf 1044942872669454404) (lf 10537312403)) (node (lf 103916399648939) (lf 9298023798844391161900) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 14966669354) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 6174670860) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 8043483056850111528976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 16912449656) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1099000916973879352) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 11945787428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 93464663031850) (lf 2483134469)) (node (lf 31338833174537) (lf 105563585773596) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465414) (lf 1004384089891045384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992464) (lf 666607517010395144) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956871) (lf 756694357259911184) (lf 15838576732) (lf 9731956871)) (node (lf 1071961176664260750) (lf 11275272232) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 105013293219860) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955257345633878072) (lf 111055640756236) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 8560235117180634153034) (lf 14429905047)) (node (lf 35738222026781) (lf 9298140892434703007788) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 14966784056) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 81369229459476) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 774698305577123856) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 1135009369000837178) (lf 47834057990151) (lf 47834057990151)) (node (lf 128108541542568) (lf 1004413780866187334) (lf 128108541542568) (lf 128108541542568)) (node (lf 3326247) (lf 101161244229668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 115461069619256) (lf 11208302727)) (node (lf 127555698237576) (lf 9298023790048298139676) (lf 127555698237576) (lf 127555698237576)) (node (lf 53331750363153) (lf 945830694914506760) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896947) (lf 103363220307976) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035389081661512712200) (lf 864780749122306076) (lf 909828285167910968) (lf 10035389081661512712200)) (node (lf 1499191) (lf 8265069178910537269288) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 122607492284452) (lf 15101272279) (lf 15101272279)) (node (lf 9298289549712696230074) (lf 972870983906312204) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302433935496) (lf 1080969474624847936) (lf 1099005860212703312) (lf 828750302433935496)) (node (lf 139101174472877) (lf 12214796342) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990819) (lf 14966997074) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 127553281785876) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346525) (lf 138548129792016) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 981897974504865864) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 945866978798223434) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 1044946171204288548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9731907717) (lf 3260781) (lf 108864805060676) (lf 9731907717)) (node (lf 129205167022219) (lf 8855419025868775440412) (lf 129205167022219) (lf 129205167022219)) (node (lf 14698569875) (lf 1564684) (lf 14698569875) (lf 14698569875)) (node (lf 1675407239156768882) (lf 846751502105542664) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 8560172059089269456956) (lf 12013707411)) (node (lf 1515577) (lf 113261241024556) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 1004396186532397094) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139104664527037) (lf 945857082320945164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627475) (lf 1080981569252753494) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 16912449608) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 1004410480989077554) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 8560235087493820203028) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 79172890853392) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 138546787582024) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484331) (lf 134155384815696) (lf 16980484331) (lf 16980484331)) (node (lf 3293509) (lf 93469628776486) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 103365502009386) (lf 1204359)) (node (lf 127005875314855) (lf 756690504137375772) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509461643) (lf 1008926171352268890) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 765686706262343688) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 15838576720) (lf 9887580933094851559428)) (node (lf 15839109290) (lf 9297933724652820332584) (lf 15839109290) (lf 15839109290)) (node (lf 134154915709076) (lf 122605478903828) (lf 134154915709076) (lf 134154915709076)) (node (lf 1112522164304265398) (lf 909808493555515404) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10537312389) (lf 15033720928) (lf 7748542346939895201862) (lf 10537312389)) (node (lf 138001394393259) (lf 1008900880974020652) (lf 138001394393259) (lf 138001394393259)) (node (lf 70925010313249) (lf 105014769614890) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105535) (lf 115454895603724) (lf 2105535) (lf 2105535))) (node (node (lf 87971467575444) (lf 92368640737296) (lf 87971467575444) (lf 87971467575444)) (node (lf 1663171) (lf 963870381587365942) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 891820484734795844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 13288128548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3178841) (lf 101167015591986) (lf 4630814725)) (node (lf 57728185999397) (lf 123155772080156) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998051014) (lf 1004393985495842824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507192107241) (lf 9127100424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 134156257230956) (lf 13892706443)) (node (lf 63225878437907) (lf 864783492264230952) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191327264458147414166) (lf 972858889748545556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332443) (lf 6174310412) (lf 8255332443) (lf 8255332443))) (node (node (lf 14563860617) (lf 927843788759089210) (lf 1098989367538188362) (lf 14563860617)) (node (lf 68723570860061) (lf 1080958476622889004) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 13154115652) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 91269397528596) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 8855211853688846254096) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 963875879145504832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 1004418178912763974) (lf 7449976939) (lf 7449976939)) (node (lf 3326251) (lf 103360267517988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 129754720993336) (lf 11208417415)) (node (lf 58827026571307) (lf 1008892084880998428) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396644407632502259728) (lf 74773166784520) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16846332147) (lf 9127460872) (lf 16846332147) (lf 16846332147))) (node (node (lf 10738606222) (lf 981874339434151964) (lf 972878680488017976) (lf 10738606222)) (node (lf 65424633159703) (lf 8855446054063609479208) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 122608834625572) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 12616957964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972878685320429704) (lf 117658683621448) (lf 9003056058540317540434) (lf 972878685320429704)) (node (lf 1135012671898730668) (lf 138550948364346) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852597349) (lf 1564764) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 828743700665794580) (lf 3219847) (lf 3219847))) (node (node (lf 6510092321) (lf 8264961079325340647440) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745223) (lf 1135020364117164104) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 111057050501194) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 6174670884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756683911430455428) (lf 3375473) (lf 127556503011396) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 9298167905236374257692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056095482002) (lf 122607894986764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 7305793433487435923464) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 107213927022636) (lf 1044938474622943292) (lf 12013756563)) (node (lf 66524816023593) (lf 11543707692) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 1004403883113906214) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910140) (lf 1098979471933243404) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 1080983768276009050) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 13825409102) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 1044932977064927282) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 765703198936973348) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 8265069165716397735952) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 9298122896727891165262) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507057823917) (lf 122609640112210) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227975) (lf 103365233573926) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3260753) (lf 129753781469226) (lf 1335435)) (node (lf 8486322024707362447522) (lf 9297915703657241051164) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1654980) (lf 9298240000213807661152) (lf 1654980) (lf 1654980)) (node (lf 16040943791) (lf 945830694041518088) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605188) (lf 3539325) (lf 127557442535506) (lf 9887652997286160605188)) (node (lf 11142328850567594852390) (lf 102265856147496) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106488855) (lf 9932890132) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 81370034634764) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237139) (lf 983107) (lf 7969939304621831503942) (lf 1237139)) (node (lf 138001260109979) (lf 8265069181109560524844) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471083827036192) (lf 1044928579018416170) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056383) (lf 1044953867785797644) (lf 2056383) (lf 2056383))) (node (node (lf 103364831715476) (lf 7600815242275805528080) (lf 103364831715476) (lf 103364831715476)) (node (lf 1459205866317692932) (lf 9298122883533751631926) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108807751488355205487820840) (lf 945863680263340100) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227941) (lf 14496235556) (lf 3227941) (lf 3227941)))) (node (node (node (lf 107762072748165) (lf 3359067) (lf 127555295051826) (lf 107762072748165)) (node (lf 101716168335497) (lf 7084387479601361141788) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 14966390792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124990184) (lf 1044909887320260616) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7600842263877932630150) (lf 981874338628845584) (lf 8560262125584258891826) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 9298023796645367906344) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 1062930883168428052) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 11140382732) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563942549) (lf 1080966176089964602) (lf 1044950569250865232) (lf 14563942549)) (node (lf 68723570745373) (lf 963865983540854830) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 14966898758) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 103364025614356) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 8264925050528321617936) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 1135012667535720512) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255266891) (lf 108858027245638) (lf 8255266891) (lf 8255266891)) (node (lf 3506479) (lf 1098986069003108388) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3195235) (lf 111063291478076) (lf 1122313)) (node (lf 102816082665643) (lf 7896134290838605381660) (lf 102816082665643) (lf 102816082665643)) (node (lf 63227757748243) (lf 1099000913752653832) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880243) (lf 127552476479496) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 11275624488) (lf 1098979471933440056) (lf 1543675923)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 122609640030244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 14496235532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 138549404860488) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898615964) (lf 12885884992) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7315693637) (lf 15570108511) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 7453376399873705295892) (lf 3326211) (lf 3326211))) (node (node (lf 15100813469) (lf 7600923328666862616592) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874309) (lf 1008926169741606984) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788193594314408036) (lf 1062972121162809418) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 1044950569250865188) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2885902347) (lf 3506545) (lf 118760544075846) (lf 2885902347)) (node (lf 24741897609229) (lf 6420241649148895789096) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443400389) (lf 111057050353676) (lf 16443400389) (lf 16443400389)) (node (lf 8121147507) (lf 891787498379329544) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 8707836083671761879100) (lf 1220629)) (node (lf 12953526441) (lf 819749698234925100) (lf 12953526441) (lf 12953526441)) (node (lf 1567320846287716380) (lf 122606687223846) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056887) (lf 1044938474622779404) (lf 1056887) (lf 1056887))) (node (node (lf 51129237069837) (lf 1135030262339436640) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197728441) (lf 138552827412566) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 1004410481391730744) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 972868784883023908) (lf 3490065) (lf 3490065))) (node (node (lf 10773348923201055662114) (lf 8265105194513416765456) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12175328519692063694914) (lf 8855446074954330406990) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 1099000918718709842) (lf 16980484325) (lf 16980484325)) (node (lf 3424585) (lf 11140726822) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p33145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0e1ca83c2877f0e541df43c1872a0f0225ac50f096912de28784b6870b0da41c2438386d20e0a95cc61922f113be28684ee89db143427644f18a1a13c2291c50b0a45148628585208a4b142c2925299872a4a6292fc1f924bd48b60ee922ca363143c8d851ed83f647b28ddc36d23754ade2b5867aa56b186c32152b381c60ae43e18106a56303640298220855f0874111858b055d48de91b83a2a55f03945824787909a1e1c08252ad8a8619ea3d8c8910f6149ee092927b02a120ce42c88328f9722443e552aba33e0ae2954c61b0c794a9e0f080d8a54b05ac0ca52a38ce20e8c3f78888a543038c582529f83c60e1a94ed23d11114a6e2f485f30aa14a6602d8591078d4a5e05c80b500450e8e1c583a2a52b140c3a1851aa5273d3483381851dc14a461b780b123414a3e0ba80ad03914a362b485ae8f231f943c8528b83c2053a944c6c30645147e281851ea50f161c2d752858c2e18542a8528386da048c1724e3190a6223e448888e9c5738ac71881890316384a718ce31030a3882940c5870b5538ae7158e1d030e39ca93fc7110e321bc2582c38b006a041491b83a2948b2c145268a45065a28a293ec169032949ee287917b24e61a4425d4ba7872e174c2a84b05974e2c341978b04864b0dac1925279835a06dc0a747b78fae1eda93bc1b50386053a93ad27124e7013c11152718b1e162c396526f84be0c8a15cc1f5057149b60ec814e974f0ccc19c8ba6a4d70a3c75252698d860c928f9c74523e51da64268768a4cf048c1755265872a16141e1519783ee161c10f47b9a32e1ee2931c0a30545193e2be864f05aa14d4106876110c50c9e1b58326a4c305ac0cd525f8ba6022c13b525d83b6035a158c36f0561496e1b481dd070549662ac85a2a4af0ab4311c6230c3e154292ac1f300f609721c4c74f0711494e72680c51da9494639986dea49f049425c5189871e17048c49248a49b00c4922524b835a06dc0a8524983e6020412e52478cb2123a922c55f07491fbe42687eea48706b40db8156a483039401991b3247f46ac082523d909a1e1a91dc56f0dde19ea91cc38b030e46dc8f592378fe21e263eb8788a46b15042a186cea2f716448bd443b8a1602cc21d52338e9e07ac1c352318c1a0d9c05182a0a45f02c406b522d86a248ae3a48386a45318342ee8630a44f1cdc1bb52258a061cfc229851ca447079c1c343a18716157c1d051918aba4642910c64d01c6041415c87c381b61e0a293c74f0a4d036e44b87c281ab036c0d880d48a4f142c0f58526a22b02cc069415982b215942b0911482b33ef42ae8fbe82ab05540d78158a43f03ec23b42d986ca0b623b2c7650fd147e61b091f8a43b00ac1d0521b85b645ea160c023024e0b0417452198fb2485e45187b8a42b21443c5c89d0f15484e0f19211824a055a35ec6bf0d7a1542907cf9b1ffe08ac72b422183ee08828bdc1f722f548361b48388a41715ac2d55209834a032a903c1e701b548160af84e0a407183431952018c1a0824151519d8a2202f48ce51ff8d8a11b427751fd8a06075c8fc851d23f71f8442bc85910ad47e60eb837aa3ef048c0f182fb02ad47d635d8165061547ce30a872ca3e314341b586cd0e5947be0f58388a3db199407d82c8833f02c40f380d0833b06740d6819ea39714d48e585e4a3d7038c08351e98ab6080a8f3c57f00920eda2a2c0870a8e15142a0827902de008a8f2c20123c701948f0c79d0ecb22643b251df8c3619028eec28b0409476e0228066a3b31b0c39651d78e8a1bc28eac86d0f3d474e11c8200a3a31b542f251cf8eaa1f9a8e6c535239721a444b885ca3931b5433951c783de00bc1468204a38b078c0a947858fda1d6e3ad87850201470e18a81c8a3830e842f291bf8fd621b6446886ca37b1d6c4438672a3771a5409782e89007200c44b879aa37304ec09881c8a36f158c01a83a4a36b039408351b38aca08128d8c695025e12e28d7c3910c96039423251ad820e46ae3d091a990ea1e128d3c09d234b200c44b876ca347186432051a18c360ac22f3c6c109dd178e28585268a53179c29485e28c8b04f409981c88c7f18fc389864481db16e42f240eb81da03ac0e4519f8f86225c441519d8c4a10ea8cdc36f055d1bee2888625087d1be637c870f0df51ebe288843a8ec31d843d747f9909a1fe28ccc70d0c6622848cbc8a310ed465644187f3912e200a3aac7550fe51ece44b87b2a3271fd4402518b8b76462a8c8c6d70bc9463e09281c88f9b1d843e648298eb620a28c6c577076921962d187578eae21923e3c75b0f8d1fd63ab87f4a31721a42f2518988061d743da480b9006225c43447a991321ea2155c36f05551d763ae880a8f4f225c3d3518790aa1df643e877ca30b04a40968022824f04ac0938022a307048408f8022870f0da41c351818d8205b4277517f814603328bec6410ad2190a8bdc05b044545e62868409087545de1a181dd070d0de61b08378a2eb03bc1645173812603228b8cec5051a407a8b7cea51f4a0a1c7c1516d851a3b9a8b5c1af036e066a8b4c1d90246055a00dc1f700361514112420183de08028b3c7170e1e05ac192516580a6015c0e4516385fa048c0aa439f87160e7a713d1631c4e00940148e909c4f458c713802f1c25458e013802d006638528b0c28505163e0a8afc1d706ed) (ReplayFast.packedGroup 6 0x1ccc195932f16be4c943f087df0fae21ec5b6859b240618cc59d87070c162ddc8ce83f908122e0c0af84f709c14cbe55781eb265e27345b68061241a149c0a68e56a6672ddc3bf860b266321fc319532f83d6149c903932d829a4832995cb8d16da110c226845116ee2e244e680b303d2035a994c409264f05dc36684f08c6b1c8425d462f8c6a1c043175325839e4c82991c85110aa221c43d86e10e0e18c2990c74106f14c7e05980d6a63b114c5b680610b36033c06686330c6a0a1c0d2870706194c6e5af832b03ae2bdc3a183790fb2485c5c6931981ae02840588b3b0c1a094c15053178efe1f8298ac0b123354c4e3a1837890a71cfc20484f109d606e42338b7d0982147c42988550ffe21ec1fa86330756181c21f53118bfe19e4378530f830e3d3a90ad225242a0642985c44908a64c2a96ccb6d25b24b6c5c48f9b261b1134220930b971a2ddc2fc91a2a61302c497353078e860de4982d1fb0a394c0e0528430a60315ac2d752ff8c160eb421952fd8fc6220297dc1e90a494bc6974851ea5b33e8496c8b8f25e22e2497cc4f317064bde0b692f583b24bce0898196a5e34b64977c1df0a494b8e0d2830ca5bb4af403b52d9971e28ec9718a3b16da2e3c96c8b5f06be1cdc0e7832b06f21f8442b92dca5db210c0668b3b0142029412f919b0c4a2dda96cd2d925454bae28e92e990ae21fa973c61b23354b96312919aa5bf133c1e252d994762e3c96c8b5f06be4b7c971c4f925c34b6c5c452df8656073c1778b8f0e6e0ddc3f0885716da4b7696d8b8924c7498c28e52db89aa148296cca3b171e0df47d084f90a4a2e2296bc6130545498e226844124c54b562b685850b5d4b4e4288887109e1f3c195834116aa057435a830d0dc209442eb8296a4eb49d4319478d8efa1e32968c8290fd94b3e5c183f9112d4b360df8156a597146c964c6e1258f221c42852c5a44a4b0e8c380cca58308cc7d1438986d20e223dbc0a516ed1e663db8798a57f04340a952bd809601340e452bb8ad216aa951c1e324194a3e0d58862a4f7032c31892758f022202937c563254549ae2b49280a4cf0294066526396ee2e342fe91a2a4af2d3c1048b3aa48b3e542b18fa6a4831cd427c851aa4733b8c8598287203948a643d8630a44f186c156522181f61994165521d8dbe157437042c186da0b028e0c38b23810abe0fb82aea40b07dc93d51fd86da499a327c1f10c9d47ce1b79256a3df07dc93a51eb83ea48828f4c733245147262ae91c8a3a315748e851b386c247f28b9c1cd22e54636286928ea3131afc8f9515f81024622454c28b24d5229e1b39262914b0dbc93748a386c2489a450c1ef248122761c5924491370e2c90e4899806a48e244bc505240922463a591ee911b0e348c6487d806646ca42cc1ef23d1213601a91ea83fb07bc0fe437b86c20dea150c367054109760f9825c84b707cc12d4407871e101a421c1d322fd1476281851c87630e341d843b7871a0eda106c1f10419082e0f8820a85470d9c1514403871e100a14fc367053d080e0f7820283ff07bc0ff420583de081215dc1f505751f961b0915e86ef0d841bb437586c20dd21b9c36106e50e761c5839c874b0e2c1d244638722118a1d9c38d07650ed61c683b488c30e4423044e18a0a1382218c50908611e4e3f287928fc71f943f147c18fca1f023c0c7e50f0106ae42c81aa8f1f21643c7481590b220523ebc85910851dfe42c877e80171f5c00547a58fae1e923bbc7d70eed1dae3eb876a909721344254775909a1dd2415c84d105521ee43e887a902721f4409480190fa20023dec87d0f7920c644888308fff22443ff4887913a226a420c89d10811f4644e87d090bf228c42f483f914620fa417c8a3105d203e451880e8f9f228c3e7487590ea221a424c875109120f643a883c908f2234423481d911a2072403c88d100d1dc644687709073226441c481b9132206a42ec89710b91d4e44b87529047225c411470d91521c32431c8a70e192186452870c90bf2284386453590be14d242ec85d0a691e6643185348f2f218429a41ab8f2e06aa3cac79503551e4e3cc81aa8ebf1e4c0d5400b8ebe002a3acc75900151d4e3a9800aa3bb07bc2ae91dc86170d8c185430d86c60c3226fc50509bd128e28384a2894b141c25244a78a0e129a217c509085d10ce284843288030e3c2004405871e10121ffc38f07fd11961c884648a37140c28d529583ae4a52944c36b2511179e28685e6871307ac1c4527383ee49ca927c50f249d2e9e0fc8ba6a4d30dac934521b8b22486a912c1d5244947e63a191f8a4931704924522f83ce48ba90fc665243d46de1c591b6a38f15848e351f586c647d28f3c38d23cd47fe28691fea3430dbc8d042ad86de0ab2159c36f056510fe288843e84e307e4138427583f209d2139c1f904e513ae28684ea88330e5c20c517583f645d221cc511087110de2888436887b144421e42e786da0b9a175c36d05d50bb61b682ec86530dac194432386d60c8a190c36b0641088e0fb8222843f07dc10f422583ee089213bc1f904ed0b160fd82c4859307ec1644477873211da10ec1f704390f161ca83c4897b143c25e44bb8a1e12ea25cc50f09710b961b682e485d30db4174517786d645da166c1fb05990b1e0fd82c6859707ec165427983f209e21e3c395078d)) (q (ReplayFast.packedGroup 6 0xd8c27c873503a2140c195891f1236489442788510f9e1e2c443830d0616063c3709251243a16ec32680e30c12220c3384aaf82460ba2304c0db10ba0ae4344860910bd22465c78a3b019e2abc9a78b8d24ae1d2c19585fd234619048ef8b770c0e1ca459d80ab11222d7c39b81cf26a20de2448c891019d4d3e5c78aaf14760cac9a78b5f06b24d4c4e693250fc2205484984f717061b340bb931909e22ddc1fc93038c164c0a9aac0a508660f6c31953538e6607a406b80a1016202cc59d8b770c1a4cac99285d726a31f8440a843107f2108a9a7c0cf269b1d3c0f5889ea697028c9a4c379262e032a9a0c6c702de0b0c194532b8c1a4caa99dc25f23354cae99292fd0c612abe0678aaf139a4cac5c6874b267617f492b533ba3464ce65bb844516d94cae557932aa63310240bb84f0955f2abc5c692d98e964bea92bc35f06d2224617f8890955f07a4557489f85fe48323c8c791113d2abe06b80b316da110c5bb472f82ca1aec18645b79d9e0a3481a40cf819e1cbc3a292d9263217e42db8a3b06960d4c99c45b78e5e033c2fc87450b6e2e245578921123a4cec27a8b830a1a1b049049311250a18f494385af0b061cb41b7836d24ae33c299dc5b71712074439780cf0bf24c643a292d906564c1c5af834f068a4ce657b909723be1904140861504e6406298cc0cf0e5e1d142db8b89261b4c345b652098cee1bc2397d319241216dc5c4872f16be075c5c7832b26814c6690485b717121cbc5af81d7171e0cac51d84f9260d48262db8b8926324c740ed9208a6331cbc1af83590b6e2e2498c931ca66f06c40df8150a6330cac2db8b8916be075c98987d9242e033c2fe829704a2097c59d9319266b078406b5319814202cc150861316ed1cbe5c793190e5e07742db8b8925e7424c969c4f3170605b4979472fa6322e3c51d872f139a16dc5c48b8f263228ec0e8873509f21474067874d25b24b4c57b884f242e079c98f8b77245e2cec0558613054209fc76d532f809e088298cc5b717124c6498ec9cd2637113c5b653198b6e2e24976c1e724134c7c5bb8b4f88822db243cd2c90a391cbe2db8b8903aa1cd419584f90a3a214442a878b0efa1cbc04993348e5f48240c845b7819e10be3a592da8343161c110419f8b0a10da067caaf06562e34067872f03422e240cf842f16be1d440eb837906960d4c3f087d90fbe2d5457b877f0f9e21ec2db931d139916de21781a11712033c0cf875106962d541a981db263510be0cf81a11712033c387872f171a2abc1958749069a0d0c5c78af716aa177435a933916da166c317887f10f2205444386e109e62e0c0b684ef09e2119c1fc840916fa2ddc1d6860b085d13860b684f0833f06845c480cf0e1e1cbc5c68aaf065628ec0e8819f16be4c943f087df10ae21ec5b6859b089a18cc983851f0c1613d42608b7717062df4204846709d5067e0d08b8914760744067872f171a1d245c784f916da113428e9337033d068606787130e221cbc5c68aaf06561d3c5af84e103be16dc5b6859b0a4612fc0d089cd03a601841bc87dd0fbe1ffc43d83f70c5e0e6c2eb84268343077c5b685230b364bb443f8881102a1f8c990837503420bbc1788b4f09a6048c1758b7d25fe2ddc059843d222a01442c883c4a5db18cc901860b16762ddc05e925c8b6f13840ef8b8d16da110c228932e89c32e3455780cf0e9e2d7c3a38b8f0e261cbc1958a3b06be0d640e793250fc21dfc27085b7139a2db403092ec8b6f28ec5af8aaf264a1f7c43d81e916da166c31992030c162cec5bb80bd01ad13869958a3b16be4c943f087d716da110c5bb843b07f210245c1829f82be13dc35984e0833f0cac99140cfa5b22abc1958b8d033e0a7c1a8834b06a62d7c57b92ef0e822e240eb83790fc21f643ef877f242e21ec2db89cd08a62db42cd80610c5e0a3406745b7971a2bdc5aa81db26310a7e51d85b717120cac14f8b5f155e2e340e7933f260e13d45c193250fbe21ec3a08b6d0b3618cc901860b26762cea9a3c40909e14cce37784968b6f0cac5c68aaf033e28ec14f8b5f264a1f7c43d87e10efe1d040e786d125b24ccc97d89cd16da166c03086330c5e033c2db93458ac20a348e39343a3aa1792999c52503d24cae4e6885388a22db214fca3b155e2e340cf832b069e0d1457b8b5502ba4cac5c4873f03a24d0c14f89cd0126485427a8b830d822db42cd8061019e214c999521583a2485214fcb8d06562abc96c819f069e2bdc1a28b5526562e245b6859b053e13d45c186c1262216cc84a429f83a21cfc0ae851d10a2215c3c58191051a09fc14f5343971a4cac5c4933f889a2db214fc7bf0faa21fc1868707245e18b459d822d053d4cae0f58524833f0cac5c7932b25de2e240cf8b5f03ae4cfc9a0d2f9260d4cfe5c68453088e273499ecb7703b64c7a0cfcaaf171a2e3c96c932b25de2e24399832b069a0d0c57b8b550bba1ad499c92e316762db42cd862f10fe21dc43c877f0f9e221c37084f3170605b40cf89cd03aa018406680cf034a09fc186419f83ba067c0cb814124194cee5bb840923394b8e35a91e90c1a094c43b92170f9e4b8c150533983ba114c223932f939a4c7c5bb532b971a2e3c399832b14764cac9978b8909f2074428e930726462d7c99bc5dd266b4b4c57b532fa65628ec5578b8d171e) (ReplayFast.packedGroup 6 0x4d7a44bca3b00d6273444b8af720c20cfc969536d8e364cea969d361171d225e51d936d167601ac9198b8900d6418439f8a3b1db6062c912884f10aa20fc43d889716ee182c9698630912f467431280bd07f2102499d8b8316aa1aec44b536d80d648cc5c490610e7e3b6c9b6818b24494e4e0ed806f0046059c0858194a7231d34911538f82ce05a4011538d80d2008a9c5c43307ae18ca915c1e724554e2627c833d20cd1e563be8794a70f21dc31853738c1a028c40b880f0f021f0443b9372a70b1834051884f10aa485c3be887b26e748c49b980caa7071c4438c86f6a7031ddc439537f84be0a4a9bec253202d4dee346872ca6f3184c218465f8cbe1cb29bbc1dd26eb1d341c342a18c260a829b9c2870c614dc62d1936f8eae1e7297cc11303391e5e3f088570a3d1d763ae8796a5a7175c14d51e980d6074c0ea8b5f22d748cc5c448818d960c9a147d1e916be1cfc306916b15ee0a3c31888771102485c3f1923105064c4a147c28f050e4c4c90c9230a2d747a45af873f014601ac9b692250a3e45ac97c8b8f25a648c412882998c060a62969c4bf0f7e485c3bf87d9019a47e402f82ef03b2055a8f4d22d171e077439f806b25a6489442a936d10f647a457b536d8c1a213c42a921710f648c431882510bae0a629b5c7530f3608129b4c0a30c1a49ea9b3c33d0e6e0de23ffc7ff07e94d9605180caa6c713e439a851ca6c31d2494f531d90aa21ec3be884f242e028c3069203114e08cc0664891867a224290ac06b09ea1bdc3608b82a31f1d2c292491b8b9209ca035c91b00d5033e287918e80d7485403580cf25de2e22067d31d019d4d7e3a68642819f485403580cf25df1d2c977535986f21b849a8c8870fb54d3e4008854a68f04440858022819f27340678b88a5e3094c18640cf819e2d7c3a181d506564bc4989532588de008a067d21524c6033a253c831094d4c662699210a61b1d1c977476f813a168c3ab876ea42b01ac90a930b83be13542915215971a2e2439f933f00d648541a88b5f03ae0cac99092f18fc2215c978851ea5f71b040b69346a5e312fc03580cf1242247408992f502ce05a4925807300da008a90acb8f17122e3490a806b25e24be45af81d726a14bc6035834d15ee0d0c5aa80cf06564b8c9a752c9a5e218c290acb8f171a2e24035832b139a075490a8b5f25f2494290ac06b019e0cac490891d069a0d0c0ee8af716aa177435a92e316762df42798b8302da482444f870f0e2613c4277925f08de4a5c8cd5209822e065a5bec73f259248923dbc3f90861063e049935880d7063c3db806b25f62e22035c18f00d62df45c6874526192df699f806b831e01ac90a83550d862df45c68745019e248448e85f90c7e19042d39209250948560c78b7d171a01ac1a28b550e8a2bdc2fc864123be185459d827304a6406230fc2ab0562187c13b4b7d94760744035818f065648545af8355260e1b0c27a8b7d170548569af8a3b03a2063c195874916be4c1c27a932517051ede0c787b726222e223dbc9cd031e1edc5c68745261627340c787b7171a1d142fc91a316ee02940c787b7171a1d1451d806b15ee024c0e680cf0656032c3be87df2626227c5af47b7947601ac57b8093039a063c1958453242a1cfc27a8b830d824d845af835526924c643db536194760cac0358af7242a13d45c18453264a4d7e44f80cea6bb159c01b839d04064d6e3d287f0a6b3028c12980cb24624d4e90b8778a64b063c3608a3b00d60cac3a48b5f06aa2df65b69319264901ae035891b139902460df814e80d701ac0c7809117121d1496d4091831e01ac3a2930b031e0d3c5af874300d617ec3a28a3b039e0cac98993070fc213d442b877f102a2e0c8d1851f16ee02940668b6d07b22df42198613167501ae048806b1712063c97dc74725f501c609382ea80d72e3499f8091031e0d3c51d80cf124224749a984f51706180c06a842300d601c4208802302e211bc2f3532596ee182c3a081cf264a1f843ef8857102a21ec28f863316fa0f5c59d9357815610ca9a9cb5f039e4d4619593068123063c04893118e8e4b6a048c32b171a28ec0c7834f16be273499287e110ae1d040e7834916aa09ec36880cf044e2e2422992510a3e13d45c1809116762db45bec6c1097e13045be812508ce179c27584b903721c44390868d0d224c445d3919a81234c943ef887b0fb2485c3f0877f0e82073c051860d05420a8c995934b108618cc12c8091008615541f793238bca019c3b58872a43b13e490a4891839e13e4928418f971e28ec06788911712063c57b835f243a2e34931c74d113f078c44f521da67e0cac27c85dd0e6a0744991851ca42b07442298093244a485442a81a50efa032a0c7c91b031d247e2fb85509237033c304c07501a9063e3048a3b171e22445c484f903a227340c78b5f06562db422793068d130eb4345811d094d063e5c6827b09f21cd40e8832b123e246c3a6834116aa063c9318b6c8c2317f431f418f8d6a05741b184f90e6a0744281884f10a21f3c3c58887061a0c2c0c781910dc21b7c90e807b0b76193407185e110d21ecc06d885d04b60ae4344861110bd182651d8b8f11222e2427c81d10c124cfc195930716bd4d3e59d80b124af01d4953525188a64c1a304c0cf0c12273403a92068c130d045aa86b502ba))) (q (q (ReplayFast.packedGroup 6 0x511e3b58066a88b17042015443885637a426c8de2995f37a40c38caea88303146a354238aae508a9b8c55b26e22162a1fd1e100cd50f68f08200a877142405581aaa357038c8d554238c9a508aa1cc36d06de50de2c8805b044950d62a08015044950ce03e9420a86315dc1d8542f8c561782a16c4a9285701441e254298102170420254278fde0e92a12d23f0409508e34f8670a8431e8c3ba809ca83f0dac1b680fb0cca0b32a0ec1fd0ee20262a0dc7c10e1950661b5836f12351f2632680e30f920bd4a0bc105253a19c2a0ac48702ad504e1978b56a82301ec04e47718ee21e7aa07c1c103660542516ca2f145a0cc451e540d8d3e01aaa05c033235704148d58858a8130f6c2bb8045076d50160729404a80700cca015259879a15dc92c54078ca603a4231540580661594a01d23f0405500610293ff8ce24ff643a87a08f930ae43c387c8a7f7193433853f986da0dbc9fbc04f04394fd6306863086c70d8c35a885ea7e72d641988b52a7e31d049a4c1d326912f4e5e993f117a2112c4f553f188a6111c4f24bd393da2f4c2248be6a7df28c45b7833716a54fb601b839d26b608029f5c1f903ee0ab29f4c9ff088a2fca32fc6630cbd1b8635a86e096ab008c94b8b54a7cf00cc0fe53e58cee19e43114213a3360ac413182130aa14f8e0f281250bc61c4425d53e183d21d2c2f1537981564de29efc12502a14f7638887210c794f6e0f18382a7b3019c8f082028ecb010c01580670eca0e7a9ebc1770d9a13ba9c6c0ad015e008a0b3c16902ce4c5e037938c96bf4c5c1bd41eb83d62d7a9eac69305d94f4e39a84f30a391b6e0ea84490db54f460ea844f0a3d4f3e11a8fa2a79b393482a82391f21301623d84bc97ab2f546024a65889a110453253cb888e2962597d3c5165e3a7435293c99dc60a347d14e9d9daa0a347c84b2fa1661a9482b4a2b8312062c74e4a25944a2cbc27a8a2a944b13cc27c8a24a78f4f1c9e484c317c613cc5f753c994a613e45ee53c7898e130460584f318254f167cf90a9051a3b7a9e1c6b310f145b67d3916d216d03e60b3819481eb03e407a81c8a783119c25a53bf86d605ac0e453bd82260542904d209267a008a9ddcc0108862fa25eac44d088e2f52602cc0508822fb29dcc625017a10f29dbc27f19914ed67c98ed704fe405a9d9c32d0e5f094c39753b188a62fa2989c253065a1aec0b29313061a1f443ed53af8b9209d29d6c1d726254eae4fd8a0b180211145f449fba75627ec22089eea757113c2248bd4a4d305ac934538783a648c43a092170fb20dea5b6c6bb16d916ce42f93868b6316c429b85b2a7534d8c9d3d18701952cee39f81d51675086605c821905614e96086811500451e563ca80caa747119c25c5389a71205c416253a18ade19ea970c62525c14e7e15581bf05d94e268f69389058d4e4e2e88276a7171acc37053898cc613ba409c81310a94cfe1a39260a67b059c0878196a67303bc162531b825e12ea983c125097521e639a8878a5db4a5c15852c7a58e119c38c84eea5cb0e641cb84eca5c302f41584b6d84a648c45b6830ca59f06dc97a52c788ce13b425c841123094afe8ce925f10a548a6208817509e1485690a815702aa04548c1521580da01cc8c192bf004545ae30587790efe203c43f938a971f10245c14b8d8e6607342ee809324f5129e2538810971305c40e44b838e1e1c4c5bec4f116ef06e43d747918f2206425b6c7d10f752d7e3a785248e0f17742298735244a2df442a870724512d56130919a969f06e4278475d886610c42bb875d08092bde2c8805b078927360b0830a90a702f4972443b8eee1fc2147c7570fd101ae21d8853139a4cf421d828f00d64bbc5a78b8890a701ac147843b25de4c1a035cb8d10a6273457b8b770876076c9768b890a4601ac88a814303392bde147844316d928ee01c92bd0045146e963851a887728ec8b58b5f15ee2e2497081e90a4a1d1c5c7833d0e962e34389806b20ce0a3c27b8b8316da110c5bb840908752bde98d8b8f22d62d7c51d828f00d6485419c832f15ee2d5430186c30dee1d149c95215a6362e3c51d916b16be073c03593130fc21f5c9768b8d0e8a17e437b8423242a1ac436092cea63745ac5af8a3b00d64e22976d33f051d4b8697689cd10a62e343a2931b25c14bce2fd8640a5db2e3c4e6931b171228ec8b58b5f067a214c5c6874b0a4a06c4976828f09ee2e0c95c9338a5db01ac833516b80d645ac14792ed25e54e4e99f8b8ca5e74bcc4e6537f8f16064298dd31b051d4bce14792f303d64c1e98d8b88a5e7214c5c6874d00d60e1a429c853051d24860eb9306923b02b406b428f80d64bcc147925d1242247405780ad27260352986c6bf04ed47a61bc81910f1e1f8236dc0a501950a3e14786da9677182c052927a912f425c1458f9a8db72bdc0359396851f225c4e692f316be0a3c5c4930d03be01ac8308b8f066249845aa428f80d641845af828f16764dfc5aa8331171e01ac301819d084e122c37c428f9db647a4035828f171a1b6c3a285fb273b19049cdc71b0ded1b6e76d91e9051e2e340359061171e17f484b86db21254e663a285fb23bd4bce035906114763b6c0c59092912f4bcc44b5397a0c23e6c1448edaa5e701ac0ee922d24662e249798b8e912f225c0358b8d272b1d3494f52d38c32) (ReplayFast.packedGroup 6 0x143c2888bf309ea297aa6bc50f0a2215e42bb8c99253232a26c1ccc31ac2142c6c18cb90d3e381ca6083ef07ae30bca628ca8a983296c27a8be89c0f142c287850d182e302c2608be29b0711e465a84d9038e06d42868cb11b0632a4a628c2f01a60fb4a6c4d838a1a14441e9842b179d2feea658d5b083e360c7038487090235845fd848129821364a6b83ef07ae3144a628db6a983142c287850d182e302c26094d697f7142c28685111be6136460b8bfb17c652c62208de69c0f356ca65841f1b0612046b0848729621a7c6f984d9038e06d428685111c0e2f3ca608dbd298a31546f380d329b303144f454c18856379a703cd611c0e53146de83d31bcd52c6285850f0a1a38346ff84d92962530460354b18a1e143426194b09b135364350869f1b11536670686a51b1d360e6b08de129b21a8434f8d83028a3752a6ccd6129b2121c6ea54d9a9ae0fbc1eb8c4b298a36baa6bc50b0a1a2f8c5f484f50226296a668c14519a11d661c794d101d21d62a6ac4dd09b64a3aa55c50f0a1a52aaa69c5c90c09532ea658ca0a9a31364a3c54cf8cb6533607782caa997358424584830912143469c8d4f1a8a35546ad83e309b22d9aa3fc56728fd5326024857f0769531e325929d23692986286851108561364530475990521d62718ce310d59469e8d38404a98b143c28894a6a98746f43f654c1898a2f7a678c28719e1517ea2f87f0a97f143428894bd8116174c20c54bb8cb60b2a926c63b14c902a601680e507221e1492640a7814e02a43a95351a6a21b72a5cc50f0a1a52a2a5bc50f0a1a14441df83c10a82005420c5439806e50e2a5ac22b0ec94a7694e8672854302ac15054b3a9521252a58c4c717b129a6287850d09e613e4534483990721fa2a57c73f08a64894a56d2e90c65381e285850f1c0e2dee26284c716f5381e7038c5507da379aa55c0f108ed219e43a886698eb143c28680dd01ca038c6448c750cca11daa54c399243d529e02883c0a6b31cdc3599358a79707dc1244a6594ca4f2c52851d98e8a4762a52c2fd05d5528e071864d020a1f0c15d428f851e1682105c049041522361e9888ca9430a3443e549f8a621192a47c5c9291d522e144948aa93b46a43b95495a92a041aa4dc0e5030e1364a08846510461db2a4cc30f24bd525e8d691c6a92b1194a49c8230f05524604b8401089213f2a17c789020147368e6942ea91f0c3c13b548d8d3e1322a45c185235a08129b7c2750a82088261cc55518724dbc100548988521162a43c14b02720722a42c57707b601141da52558b760a1c92a548385b6088aa40c2db059148fe91f91c6a8ff00dc102547d8f461fbca3dc0370ace0e92a13c151048a054a6a0cd35199235042b394269a8333246a08d348d531cf41bb88950d5135062b380371a820db41b48203044e0c028f4c1cf23d151e6074865308c951de6a08204a8eb16ec2f2547386622baaa38c73d0d520dec44ac7e311292c1e19e8b06a8df041c8d487ed0749519e2b1803528ce1fc41d2546781c6517e3c48104a8871364232542d8b0a50b2a20c5bb0bc1509ea1391d1806e4742a13d427003550e66a08200a86b0dac1b69338a84f08a469651d19a82080a6d8c3e71135355e35086709a83509c3d14d13851a0802678c5bb23a132be03e84d9080931a60ff8c31a3aa178200dccf1287230c400d8d3a986330c46648cf1044e08e4a3a401b9862006ca33946f1992156c100879d0eae351c61cc5770c5630e200dc01b1ac530e61e985a0803731bc0e294730836519ca378cc91862156c678943906da0dbc00d81f7037630e49fc804f0076089c11282010a821e6c3d187f30eea31a404680231a1a01eca088d131b62372c65785c101e21014a2184029a2701ec67894391a7651c46a04c69a8ce51bc678836b06de50d4148827900f202746ab818b1a6130e6a33946f199230c42ad836b06de30ec11c944104021e8c3ba944f013230e403c945e9873519ca378cc91862156c678943918d2344c61c8d1707b6011411c80c523c951cea33946f199230c42ad820528de3324618855b19e250e43d187ef28e634d2a2dd45b0f4551d69fc8c3aa8e70e8c1e68d3aa8e317042158402a8cf519c664546f999200bc6374c3198623572a36c09d270203b2a35c42b0b821db43f98402a8d3464c20147b58f6a1dd4a08546799e209eca1a8d0d04fe31ba8f0d1e127cd492607281049b8f19042d44c3186da33c41b79197048607040d98241029e0db4678836f232e090c61d8c31199215941b68cf106de465c1138029040633240148dc719e20db41b78587044a01048cb822728721e8c3b492491a6951964fd8be8a383090c0ab4dc799e20db41b784870366465c12182410382055a6dcc6d5238130c61b68cf106de465c12081c10366090ca0a8d3519e20db41b79197048630ec678943918620f3c1f28db90912371a618ccc90ace0db4678836f232e090c6188587044a01041139448986300dc0158c30a8c712240ab546185360a4ca2fc5c904f1492603383cf1a751e662e08799249151763b591daa86b0dac1b6836f04e650d4138545b8ed2476aa2cd3f50f72229a92cc03724b2080aa2bc6a100d551562a4867aa8a70114a24d449074551461b68369060149663ce875724b1513e03d8098a89b0dac1b7944b8ba6022c13c54498fe2)) (q (ReplayFast.packedGroup 6 0x443e891911f09b244624fac9f5089e11145fc49f5940a11044fa510983b24ef2883c7210e36199c9424e7b80b20f025ffcbff07c20f548844bff9d020f2473d4a09836e06bc0cb49f993f22824222845117fd28264fc89f7088628222e5c5cb083127e6227844d088227e2746c58907853a0e02a81c89cff08541754e7d84764f3a5e0cbc1088a2ee25cecb9d088a2e6273cd0911cb6031476f437386e648644534e779cee39e474683db1d0539e673b8e7f1cf20f4c73e4e779cee3a348838e829cef39fc73b51079d1a0fb48834e839d06443a746c3e11d19442e0718cf49d1b0f9c1e7911c9d070fb41ea910a9cff3a0c74683cd1cfd3a0e1ef83c91d05018e115943d00c5510e00d822b18754ff60de81bb27b3197c16553a78a2202cc0e45355908e209a955c60b014a1f843ef877f102a21ec9aa80cca4570d3c91552598c3a1542926c409171e14940d681b109e21c6c3d7521f8146114c9d39224a3671d0c8d951d3814a112c3058432a39b00dca3b4b8983c2463498b850d171146b60598e0f83ce035a701c60b295d37de39387150c8137660af8dd89bd7075422493d29bb307440c84d25838e06d406b485b90b61f8c8fc4ce58066531a648cde1297e349252fc64d057116fe285850d17be295427c8be48763360c0da81bd0b2a297c2df847f076232346f9804701fe065c2ca80471c06061c2ca8de707a6298490f8dd4876316fc23f91ad1bee16fc2458d83093632840728ca1165a360c2df83d7235a3244672802d247e0414707878308361d546ec8deb08560ec28d6cd8307ae16fc8d6849b0a1e06d40de91cd14a6122c0cb51cd8936142c287850d17b213d45ed51ad8b7e11fc6a74ddf8dde0d7a65dc0e5288531b624d94068b7f16542df8a5f1976377c07f8861038606d46364ddf9b06297c69c86990ab22c1406e8d051b7131b663681529b7303940718d729a0b143c2868cfd8cb211da65dc0ff14be32ea67bc65b0cf533d601991ad0405297e52f84851a7133be632818719c9297e67a81451942360c01a83cd0ab20e8c3f8876b199a053452f8cee99eb33d46978237199933d66c183cd0ab233d4650803507461fc43d28203199933d61e6855919ea0e743f8876b028630d401591da99eb0f342ac803707461fc43b5814319df476c61f486199ea33bc6dc88611a0533d66dc8d0319de3284662855b1b06342c0a28cf7046e1a8492c848719f133be68291cd1a02474c67c8ddf1b060f342ac83a30fce1fcc41187f10eee33d46338187195e33f4a5f8cef282209fc6624caf89b2527c65751d3a39a340468280ff1b0606d40de859519fe0f4c8e98cfd18ce065c0c3921f8e4e1c5428585110836493452b51d38a1a144421584d9179d47366dc8d031b0611e467c8559079a11e467c8cf5160936e62ca8db9008e319a67ac50f0a1a03940718d01295233d2535c4f714d5377e01b8cc49b73360c1eb80ff0a16143c0da81bd0a1a34146338197030e294c52b8a55098653026c6c0e30c9a4aaca114c6d8e2a06d4027823f05b6520c1808543058e0e1c16d872b038e31b26c1c50f0a2234fc94c8cf29a4703fc65dc1c3036a0542636c30f055d30962878511253234fa596c5770aea2cb260cc14519412fee9fe820296e300cc0824b2d9a7e143c28883be964f143c2888d81253233da53dc23f24e5297e11c8c3e90c3122465048358ed61fea419c04327b120c624d8c0a8f2710ac5b8469d806e0e8a34cc3d7079a36922dfc04718e5168663694bf190110b66ef84d91bf90ebe34c8a7a808f011c666411b8c9619c2023c0471ac2046c2df869d198210b428785110af215dc1d7442d8f2652fc299802f0b4231742168239094a1e8c3b48065018a37b22d0c5110ab652fc2998793005e142c41882010f461e743ba8757289e1684060862917a637b2418c237028236323c9d4b71b8a0f6c1eb8c5d0286382a34ecca10b7e16ec02394bf023614cc0178d610ab61c9c38a863d052e1a746a7848108fa34e42418d551ab635ac1f18db88d3b07bc2ad869d296e34fa34ec5bb0aee35241c8850f0a1a18ac8e68b2708ba2cb234ccc1909ea307a2dfc0470b7b52fc6874533851a09fc691411b808e52fc08d827f1a1d046e0178d610ab616f43f8811b0a6516f628680470a22171c20c801500f2003c0178d610ab61ddc3d28099040212940608227046e16f46508141187d16f603b8c428a67011c20d8d388a2f10aca64443b88760272252c55b23a5128e2ad8200885b143c288804500860ebe6e292991a11060e2e4827682370e8c1f383cd07be36cca628c4c81cf075c3a1837b23f64a52023cd610a1e06d40de851129962fec65d8cad032e330c2ab8d83194e00c41d287f10ed6125c0238ca92532531464c8c2f00860f9c1198066808f330c65d8ca70aae00c41d287e70fe601f40da81bd032e12fc02384050b7e16f4299853108020e3c287850d079a10b408d8bd90aae00c41d287e7075e039c3a9411b88b61252073c11b0aae00c41d287ed109221d4612850f0a02143465a8399243e328c07381830d0219c20c1c4a5106a20c43c988610306145c27e4047a9ae155c01883a50fda21d43f38755071e309428785010a1a136426d8cb50732487c65181f50c9a4fec34c869d10ba16f41fd88631066297c25184a5079a011c1da4a5f8a16) (q (ReplayFast.packedGroup 6 0x47ec9d6418d8f1e0632a27c7410c594eee13f944e9767098414b4a4397660cc419e8a4297672ecc1978a7697ab097c1a4829494072f549dd8c1c93fb27c450183ad13f956b62b78cf6aa871abc2689542ab5706dc0df808d2305479639487270b9a09e48f280830391568ead189c6976b11245da55a9912a1aaaad3c5fd2b0556960fc8292ab4711044e255a18092083259ec4491679567ea258296ab3b17f414d5147835e178a86dd0db0d3e437a86bd0d7228e1a848a2559b83ae147aaccc24f049201b411249c1938601ac17989c086ef1a0c17983769803111460040a983aa02a2acbc1d50d0602a639d844f015156564e7833d130d55e631b9578a87b50f40335593888227f24ebcb9d13ad56465e089e0ab1f03c424655878b4e17dc31f451b89f2146a9a7c26501194796043958687eb4d3c1fa46278a8e152c3134ba594962e9419b8bc6a24b02cc21c43778e7a0dda747c02923c93a06ac78e8f07da0f4c7404e8f9d1e0f54892558f9d12446c1ed9144ab1b2dbc5b484f316cd562eac583e307de39aaac5d0ef07ca39d2ac4d0fd21da0f9c73855878b9a09e25ffcbff1d1244341e7911aab0b15b4aa346ff8b120efa1cac3950dfd03460d780d0ab0707e414b4b3f898e130c59f4bb7898e130c5db55798ad2551aab6c7290e361c9c3899578aa431ca439382a7055254828e1c7290e4e55b437091c2ab03268c220899eaaff03dc18882c4aafb01541e14ad595b2130456a482fa9ce20baabdc087039155e69388224aaef123c24b86590cf555d6097953f05d955ce0dc8328aae307e40fd894b2a0624caaacc1af2ab155be08c82ecaadb1734139556b802a02e430f539f83f207dc0fd939eaad323dc47a8550902711041d6851f10264d5aab3c44f2a6d559630b86190e421abc09284d1072a12ec942956380320f0a253c0ab0882129aab0c1f7048d557e0ea84490a3d0b9e2a185490c4d04ae17482e702560882aaec6772ab71c6c389955285b30b643af533d81aa035ca3b933d032e00e49c65559837e035aaa8c71b0e420afcaa882ecaaaf54944dc555588d212e2aa9c5f90de155460db8328aa9f11b420484eaaa9b170c302554b83ee07ec17355498b0216aaaa3c5810b51496631092588d5f13443575545888a129aaa1c3950aa1550625c84b5025a0f0a1cac399072a12d2a9fc1fb073219942a84905962e111c5884903920624142a84b29aa7e2ccc2608b28aa7f131c2628b24aa7b165c2ce8a92aa7707e40fb94ea8dff461425d46af88d2493a355c6af0dfe1aaaa9cc16d032d26260e88988aa6f26c422089ae8dc3020c13a44a7823a129a28dc51b0dc1129e1d6868b094d54d60728cf4aa670cf451352b1a65e4ac2a98c30f04e554be39d851eaa5b17d431f552b825e0bb2a94c453088e26c2788cf110d423c52a93c0510871129e2538432aa4b13e419e9294a60b1d0c98287e4aa471cfc28f5521a9ee0722a8fc57726e1547601b83a49003110c2268b1e87ef20041fb40638086018a8f1c029094a0f6c02291e2aa3704bc1755519889a26d2a8bc037040554564e5844516e9544e38d871306961bda105c57f041553ee07b94fa908321043ed544f805e544ca27409b805e026ca89c77104011e460af879127155446a7e84f0aa1f113454447cb899e149a16cc7cb05b154361e180b90555538ea80805b29c5542e02b8222aa134884176550782d205cc1ae55058d061cec054550382ee0ca2a80c05b044153fe389889e86ef0ddc356c8950d5953de0dc94f7055553f60bb816d06b953ee18882ca8ec71d8c03254f9848a16c2a78c2ff0b611eb63d687f923cd20be0a68135097520460eb94f08fff1ffc40847fd905e1ff2a79ca8b29e62a229a7d34f0a3d224e35688019002224aa7bc315010e187aa7ac31504ed53ce1d68a8c81a306fc0685295a52a47ec3f254f18e861e5c3f24e3183ce483207ac0f508ed02a62638e310a3d027e0c280a88137027c001809aa9df014493254ed88922c82a75c0b10555537ea6f8a92a9d301f40fa54e780a20f0aa72c0db0575538e3128e8ca9c30a3c1d14abf957e0cfc50a54df952a165c54454dd820e002404e54db81c6297aa6cca97141e0cf45435497802a09d2955c2a704e5018e01480628eb3114495541f583ea1d62634c56118d148fe0179496a2d700bc91f4799871e1e625aad3eb16a9084e31182128a9b110c8b542c18a9a0b026abc5571aad0dce0e98372a91700bca4553c389e64f0a9f6c56727d946ae01991aaa8b31834a2c53c9a79242ca59dc44b16754cae3a0932aa5c70cd4971534b83a64d2a8f7d3f923dd4ff607b93fca43f075490f4dd989ea3762689c02f1a25535e0198202a3b30dac8ec54a183de5282a65c031074950ee1b3943aa98f074c9b2521d867e487297fc44325fd49460ea9250a4030d9c900469d8ace1a7212dc28704b54476121911ca94b1d349064e7f825639fa252c0290949527e09194a4a6cf134c9f15363839e4d9a98cc1d126c546060f2931890fb07bc43e47e58e861f92683c50d230121864308d06a8ef06b40dc80d6a79f0d5c1af93bd82d60ca26d8c5591b6147362b391cc84b701ec2dd825aa637187c1385123881a02dc21c511f8d2a4c6a88ec56b250d44662c085830e590b6634182d897a727d45ef89e908922f3a4fcc9f917a5) (ReplayFast.packedGroup 6 0x4c1206fc0e101be038c16c491f8bda247ab1bc05b2c6d58ee0f28522ac731d2c30c8525036210f28b2d165044958de2c883c2ac6b1a4425d5393862e4e4ab19c5410a7216bab18c65f058d50062b29400ac5f2f941d68bfc94cf0eb453346618cc21974396562d8d1a1cb433084bcac571a74b118454ac53038ca125627a4ca1614abe805b234158962c38222ac4720743f546558cae1954396562184824a1ab0fc1cd067e024c0c8554f8d8a553a96bc6c306510de60e9833b06f102ae05592d6ac3b184c10488a6ac3715a42d455b38e82075c22695b2ac33182c225863096bf074c5af80cca9c71864901c74b0c85480639f94e28e73166439c80a324061ee490054e383aa114c28f4ba39746396c85383e720e52e8e5d183ef07c63942808d0110463538c11b82311ef1585e0a695b4ac2b171c20c56138b1a1cb2b08d1190b51583e0628ee6ac1b492c0cb411195ee0ac431286fe82170444085836f252e07240b49346ac174fac0119297009e0ac2a8ac59715590ace0fb82b2938f5454b0589c50886271ab05c45108962d8aa8ad51516d558260e98b9299fb125c67e848eac0f074c1bc475983a61d043ac8378a83714241b3861328360a8ab02c123029d56a60e995a8ac07091cb00c5870b5157feae285850b51558e2a39562abfb2d6419d8b6e91ef23d447b8022abf7150cabe55f98a6e150430255f780ee012c028843ca02341548088f90a8e70f1402a87ae95d32ba4a398af8abeb014403b55d785ee575a356c6ad06f51e460e6833f01261e42af9c71b0e1e18f2ae0c739089a5702a84c12f223e46c4a6a95088f2f1cf40eb91f9098e1e5aaf8c71b0e1e1902af7c12305d957b61509379102a1efa35ec5a50b4e1af2af5c3b11ac104260729402820704240028102abd316142d6530fa94a06c48d04c1f830e062c79f4ba5a61e3b8a521ca4317490a9e153902294e7305460f84f714e557665f58bb9067a295a317c59b0c5d5556771827f203933962b28ce4a627075c9894feb8ace3faa0acc5d702b1546e3469554a6af184c9ab52ab8b9a4aaa689c5611a25138636084e08d5f1a3435755018d2a546aa6ac5912a0149a61a59268a5cb1414a6a478781ca1e1a963d2e5258d575682a9047079a4122a71d00704523e8a559cab31723575417a82f71721162e2c594e295ab2b4c56a55d597360bc45de5171845253ca8b7c6372ba92f862cc859d17ce2f8427a8a58a02308b47fa4f7fa02208dc1188f7ea0233f8c1149010a06756c435186a521693f6e8b7903522e209fc7724f85845a4022789c5810ada16b2763d35b20663c4c13f8fda9d573aac14682871f093aae76382811d551f7611e87b18f621f72abad575236156f60288e8cab6f04d40e4558b9f3638fc83855899f3e429c1169002a07b42b485890a5207a36347a65023809e08827bbc27f20453a8e75182831eed51fe0c381070012025aa27cee3045a3afa7f2cfe520d151167cd9095045a3ffa7f2cf93045a3fda790cfe51e4140ce9ad903295732ae45d0c2f105ee2e82975c58b043d2f165e295bc95971cfc975863095672adc56582f315653dee7bd8e4c920b241458c535babb23ac41438f88a5fb2c248d98b16a2d72a1c54a82f3150540d68b7828122e14096071916a9fcb16dc7c582871d693c8681a8f2104fe3f92806d58b2b112f1697e944e972740349904ab9978a0bd45c94ab595722ad41798ad8a01b4bf4adb4fed8102511275ec28904fa3af27c0cefb1f6a09fc8124e1784fa385a71ac2831c6939a60fc82949c8b158c7f64e4385ee0bd457d4e41846a390271fd47f26b61a7271cc565216d38ce7c08e431c7e38cc1188e389c87390c11b82291c89390e7218e689f033dec11d822f046a3e027bdd00d1ef608cc7d8500d847208ac8064feb8abe15647f551118ab615842b391108443162c1104e43845a390aaf3c22d26e1491692285650ace41eaaf2c281114157863268672a5834b0472f95e11c6d4b06af292c11ef1579611c822b200d578e72f82371c6d578611c822d1c81577e3258672ab8b571483895df1ca15716ae295df0792394aae2d5c51cad577e1ea83e120dd2ffeaed8bfeabbb396c801822b1f3d576eaed83eb07ba3942aedce5707ca41c2ae4d5c9212157661409018abaf1664ad455d58b024aeaae9d01d20d209f47d155d1a0ee47347d155cfab9e395c84a83e720e1573eae783df07da3942ae7ce5f07c241daae6ce5b1f3e08e48534ad595962b1c2618ac295a72b5426284c715a5572eae58e751cd60f7c73755cbab960fb41f390eaab9743bc1f090f68b6f0a042db55c99cb60f848395343851a4d0aa0ec07b04fe5072ae3c561040505662af8158ab8b0f3c83e55c39f360a3476d55b5ab6a570c84183cb20ed570e1eb83e320dd56d683f9073079a429a80fd01f2b852e8e72f83e520ed1f4e3e98a4916120ccc5d15161a2c256d483b83c921054586838907d079a425280fd161203e09f47d255c3a02e41ac1408f928fa71f4c19c832f16051f4e511832d14811ef63e987bd054156a639e95a906f55706a918597295956fe76f90a71f3e406c9ddc55b277556f63a0837aab7741cc9f68f9eab733b8c3508ee6ab6f1d0431855b587a60f7c83752e9a5d218baad9c79723f156c682890a70d4242aa964c73f259156be0eb87430a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x20642c2942b10550156283850317b6207420484570352023c00183991c0a161402a44578a0e140c29e4399903a1024283850317b60fac27d881d0812141c281896b104a023c001839900ab0f1402a845687330e643108585077a1ebc62c80b700764c92412c81d08122092415c82b1b460f84629482b87d60f74622445788ae1eba412c4cb103b2074410c5050a062e0240fc7470a4120760d4963a903306a40478e0507ba36a2362c40b0aa118b621b84390e4206fc25e453d886e449430c89ff08a2303a27dc43708721c6c5a744cb89d613b438d8b76835313440d444c98a0a141c28184d1180d06a6283850309aa06a42848bf3233a2d1c2828c07011e000c5ed84570f5e10dc05980b7017627fc1e284510a821614607932717062ec413c863b1a3e17f41298b2488af141c281896b0a122fcc2828c0712da1c6c92c846d09d5115636286c90aa1101e30c87ae87ff159436c95de8353142428383ff0352102428184d517e50ffe0d484d30a0610242848b72835313440d443a19b820f246d4425d816610f20d4c5070a0a140c1d041a781664cd20c8d5470b52161421e40f187c23162064c5830d1a1542047c191011e03243158d690a12140c07884791bea192c67088251046206c44184551aae0fb46c5814d18ad03c66b48557019218ac36a8c4f1092212c43788890bbe14c4339408f834e06446b480c901e218ac2ab8da718f61b546cf825d1b36023c1f684071889023e6b4808f0191069e6b480c901e218ac284850303520ffc0d38d9687ff06a40c880c90c5635a4284850308f20ffc40c8454835306446b480c901e20f4c6cb8dbf18f606a20d3d4310fee207422a41919ad203243158d5307d214242818455103e20f40d340f18aae0f7c0c840c98192107c0788d690aae13241ef839d0fce1d54a188d3d1ad231c41ef855708ae031461e8557073a1f9c4118ce1080e3532264c0c91a6d101e28285070a0612a4a5384090743135460340f19aa603246b4855707d203c469b40c99ad2141428184071aca106c1d08c8b1c02374c06488091052212427e8ce1030e37c42408cb6874335a42828503090e11e41d0882719c2321c6fa8dcf196603240c38809109213f21d0c5090a0a141c2818807108e13246478c7f18c213f420083a1031201e46358c7905224ebc0c1919d264e2fe42678bf08993211c40385050a0603246eb96411955101e6b283e91ad21414281841b034e20dc41d87f31046211c6708c710192375c6e784fd0902061c65543ff8eaa208ca188ce11b690ece41588888743142428280810b82101a12ec5b91042202c2ef41a988f236d20d3c5070a065232001c3a7000634da047c5090a0618ac22a881f1092313a001cd690006023a0c8cc2d0a12140c3158454800720b42a985090a0a140c1ce87e70fd21d543f9881b286211540c8840107fe000c2988ccb26ba166493741919a7a154c41680f11a86354c0d381a9032233720d4c03719d235320d3c5050a0e12a40d3840917b1069e28485071799064667088290fda0e72078c5070a061a7c1ce88390991032628485052c85023e6b4882d011e357c2b480c90aa6226c62d8c33006e0e82064c7ed109235946278d58811f35a4416808f0aa603240a1839d0fda212441e85070a06132c6278e008193332c047962b04ba00dc34e87f10f4a47743f688490f12017c28281a7034606a428180f101921dec3c583b30bba327c27d819102050ece34e87f10f4a21f464f40f1a942327a047c05f0aa61c2c2848505034606a43818cd5006e33a4b15869d04ba1f9c3f887f30f121e943aa8c270ad237ec1d980f1197e21f413d862d10fe1dfc0649173011e09fc144884d080234846ca8d7929323772078cc290a7e14f428485050a0200e4078802300f210046bb8ddc87671424283804100a20ecc6e14c2799aa1a743f387550fe21e943c487f300be14242838ce7197a309c020805107663702613c553006e33a46fc80f10072309c34e87e70fe614fc29e85090a0a140401180790802376c6bbc089010a46e2673c70b0a1214140d181a90e0621f413d862d10fe1dfc064917304fe023c144884d1a3e10046c98d77061e497c6ed4cd599aa339a674c3a325a2338628285070c96118266ac56919d1115e284850308ae30b6b11839c905b14dc6168cd507c20f7c1ee83c918b238146e0942b095237e4283864b0a0a11844168789028632f401a924899ab30b429b8da907a60fb41f48d97188a592c6d14c7b8a0a141c3258c4f26aa1182627c5050a06593a616cd370aa60f841ee83c91c1230b46298dbb19c253bc01b8cd51be20e94028853f0a7a1f9c3f887f30f4a20846e98c4f196e00e4078840d0045313ea508c8a985b14142818c7b186600dc66a8c4f08fa30b48db87ed1092593c62b4cd58a0a141cb244c7bac9a31ec66a56498c96592444e4c7b98f60a348e6564f8daa13eab26c5372c971344a154e098ad2154c29b85050a0e370c6748c5b1c1250ac01b84a91bf6192c1d29649a5a21182410c5090a0a16e41ff406580ca1dac41054318a12141ca1856478076091403b5645846e535ab21c07d080159060c384fcac7f03c4011563d8e961482b15c5090a061a74b11845684bb1424281962a80ff1ecc03f825d02c21d4a15cc65305714c163a4838485b316e420240e183ae) (ReplayFast.packedGroup 6 0x381609284b69c03131cae04dfb8c3210da6fcc6db26a60a8237dc0bd0df537d6a5d922101ee179a6f8d17b25c1377619e8a2c9bb7504c5164dd783c61d3417d920c9ba70764a9c4dcfa5c23a341584dc385220d7a6e0cfb1239a43326dfc359053536eea7e8319246936d632086431b5316149464da7868e4a926d1c19502d651826cfd525142d366e2c6869528551ffe3ff93569b2f0534ac44d9585f64a0a6c9c173269d0fd639f8597098e0fd26c5c447158135e6263859d07e935de268924e90f313e40e888789ad30c643674d65811210626afc5d1062e09e26acc441170d171630c95bc8b87170c2e2872c930b54944c24cbd997a0e1a6a9c6952ae9353630085f10aa1350e388920c9a7b1b8c24b4d378b86172498a4895a33a2252690c9b729da2cc268fc53928a933a607d91b099cf02dc6454ce1a2223fac7de85551f7533760ec810b02a533562358492999700c41d14c8f8b92323a65fc291275d314e2a48c52997b06c41584cb7806232ce2ac857929c132ae3a286429333266c1798998993f1c443908642991f060c13980830561322e20b87ae990f424484a869f213131fe8f6903898f702c41584c798bf21902638c1d109ea14725a4c2f5169131ae0ea952e98c317e43a292a898b7048ca854c59a46e040a454c8a91f4a0a247724c578d2a54aa3dac7b524a91b2e13386cb0651314e13191f2989f1d1c2f1445f808a0e443aa875308be502244ac895253131162a1853b0b511296252823928b530f63aa948498670bfc9ed4c318c320eec21e4c2d8472478a614d2470cf5309e3cd91c6983f00d4a2f4c1583c64cb23dbc7e1102a112c30580a50f6e1f7c43d96190bae108a605c50f26f530262a1853b0b5d3016058925c97f7112c5c94bf58c960394a0b4bf181ca522c2959494979b00e4b1f4bc58e6e057c27b91e8870b1d341c24bc3ac6e447a5d8d5f925752e0e3a68e3096fb114c974922496ef09c4041957a8e73114c39c4b4f845208ac7264b479c823fd2592c60d0e7e480422994ac93e71cfc90084532709063e0e6818e857303a415c49758e42408c175496d883e585421349658a8e14fc2d447718ab2391204ac02f040a1dc404a45ab8a8e14fc2d5489b8a8214e42d442b383f20aca44ad1b122f521be88f94d52a0121261b7874b0c361cb2423d38f032920ee942863c90733aac8148fbd04fe3c0241bc5611862344a416c29128310c7e091836d0e5a0bb418f93fc90570bc41048ff4904348343a685b08e17307c74981891dad1c26287851103451c0e21583d109362f32362c56517f6577a316c64b08c9141e0b880fc88e70bfc8e244578f0604021d0d4d5017a58da078d2850c85000e07884d50005068e2c283be811f148c0d6847f011d03c600181e50a46000a047c4ef0e1e148202ac17500a9000e28385030a12068c5f98bd10006134404740038a06068c28480f112ca258c2838bf30a0a2fe4001848508ce0ea423992c70d2206dc9d1408f834620ac04794ef08ad06a609281d902a103c6001856b0ae614dc0d185090a062f440d494e701e1068e1d08b8f0992068a29ed501048616c2264c4d52c75068e28185050742068c5ef84c9105a25cc4ba8507180e0bbc389871100060494983924f07720eec241847f08d6550c0a98155011e58cc0d880730f5e105c01144fb83ce0e0a0d1c1a31041132e2b585a88347132c1d0870b0a0a068c283874b0e9e18b45e18c0909f62f642cb8bc489f7000c334870903461c0c315853c899713ec265862d89a658ea27dc5050a0e302a265c5050a06305a0f4c1e90a450e8627d92db0a0a140c265897512e60e8431683b917be1abc41b86c5105b000c2b9882c906f134427d462d89f61abc96d84fb09961414281862d074225cc4ba800324b210f40df840b0aa21a4460296348c5b000c28285030ae615ac0d48bde87434b6c2818505099625cc4ba84fb000620dc1d0862d086e196492c43a189f61abc96d84cb106e140c282897312ea49641d04837800615cc41b43a18a06132c96d850509f62f7c1dc897312ea000c3d780b3140a114460a83a10aa217ac8d144cb89f6102423384ca906f15bc20e482d8ad6023a40ec40916f913ee96d85030a0e25ac4b68505180e000c27d954f0812132c23f841d0ade49645bb881c89f714142818507180e102428285030a0e301c00184cb09f611ec23f8585011e2f6a40ec4550aa21054278481988121072353c58528550e862b7856b0c7503c61d080f11b5114f61bd88950d4d0e861ef83ed188906a61d083df07a6365a047c08f1b460fa46d4408f87be0f7470240038352000c29081a9103a000c0478711274606bc291408f8352000c2848507011e1484291874b03d22fd44f984511799023e001924d103901560b88022800720740d480030a12141c281805517e6258c4b2808f08ce1a44239c45508e620942a8408f8352140c2848055011e141c9838bf288e711cc40c408f8a06142402a8bd112c6141c5f981a9011e14f441688198d1a5502047c81d0352023c34885851c0a20641f58c5900764e8c0db92c6905b140c284805512ca258c2838bf3103a000c22a85510a7a209620784ea8a7b119c40e4055903a2094233805488af115c6d183c91b75115e1e883dd1b2d0e6630c954680ab20740d485070a062f6c204845700aa)) (q (ReplayFast.packedGroup 6 0x240a3dbc1f90e7317e47ed47018abe177a345c11d121a181e12988ec886710642114295ab4a0a54476436582ca2db214ac365052a04740fc937c886302cc3d7430583a61de43be92170fbe229c380837a85a73b1413e8ea4852b0b4c14a922d121e0c141b2c1fb03f20a54944890c860b0cb41824361a75a486415143318e7a25f2169c2d3052a180c73482d385a623b2159c503023a0d9c0fd81f70e864eb43f087d903560acc42f42d383f607e414a928905a654ba186c60d0e7e48c43dc931486170c3427c830a861b235c27988d8861713dc4b94295852a54bc182429592460c1413d829503f607e419d833f2af63fac46743098fb2485c3f083670146074c453830785ae06aa12cc30b04b20c32182d5a511d90ace33e956e852b5694476853f0a960a549c895a50c0a07e480f429598660acc14a9233122e0b5446f88b3023a2464035873912150ace9198917023a14fc2a581f703f20acc302901f11ba241c45889010e6a0754229931d26324f4c46488fd03ba496c0b685ab0332050496042d583f607dc6ca42b38a9e14fc2a58547060e0c2415988dd00c255a2159c013003201dc29f854705aa0acc47142d5860a0c1c184806105aa54ba184c013003201dc29f8547115e0ace2d782b2860f48cc48b83050e6a004c00c807703f607e41988307061221e41b08321035a4dd21b0c8cd012622d2198c11d0a9e14fc2a58547116255a405181d5089e03343be885527a2131c481430983f607e49548013003201dc4868307823a07e419a82531c8d0c16009801900ee0474919891703f607e4462890712be23ac22783052552250c1298e48860b241c46281f911b6024c43c425984b2193a16ac1fb03f2237419f833511c24aa4463429583f20a52169c8ed121a0ccc46542b383ee4b0214cc73f0c1649d436d4285893a22f208ec90905aa0474a9d959b05661124b1188c2823b242408e953b11650476ae088df1212047448794ff27d5047616a8503121255d40fb81f90e860a1408e8299275a1edc9f582ab0e42181c050939f05a624aa14cc28503f607e481c830520310476181837103f20accb11811d06560cc44a782991305047605281d503ee07e49f582ab0e42181c38d81b9037e4e7c498811d05e6260208ec74306c21f9407088110fc212fc40a843308620eac1fc84bb09e225bc4bb868b023a4b92142c90905aa0a140fd81f703f24fac91382ab0e3655cc49f42b3aaea07dc0fc922712cd0a163a1957503f60a1449093ad0f6e24dc9b4896109ea13cc469926912d10a16aba832b056624dc14295a511e10a160fc830716760a141458f88860f07e414182891f110b56aa789092aea258cae088e52c4625ec305850903f607dc0fc953b27d60aac460959b0e421c4c38d80a103724e7c194892f127a0b4c44f894c85a70d940fd81f703f21d040e9903920323ffc183830905a60b54947562383ee07e491355c1921207dc0fc92272b81586696b8354ab832424aba953b2b825864acd88c30892259ab0cc53f0a8e089c0fb85ad28895706484953b044e553c0fb897b2b3616aca22559baa9e2424aba95c12b362302ae0d54f121255d4229844b12c5568692889212b37111c45d53bd83f607e49de557b91e6254c19a8932929f24044a7832d127d0ace0fd81f906420c8c0dc871b05652fee0e98bfaaaeb02f431282b2aa8b22c4aa288faaa9f24249f581f903ee0aac0d8954eaa8b153c29f854b0a8e23e447795452ad1553e3898524aa733b6c13f8f9a9eef113c3cb4ef99eee3be2a97c1f9276954ae2eb9582aa4b07ec0fc83492511545e2a7853f0cf54da60bb936896bf1cf45af54fd8726078406a891d262d53b61a9819ca95b0af41945499934e268426189a2a92b161c1219272a91b12a457b548597d6295c27b8bdea8b72bdca2acd9b23f9512630d8974a8730d2c0cc54318ace15647d14785806a1e12a0bcf51216640247d29041282708b48d553fd806a03943c2c78507454e8e249937b807601da475c8eb118a01844af536b9196245c27a8914a527106c246470b8e164a4a7adc33716c1278677c90f5030e3d6a0e7c1d1039e07344f0536983f607e43668328a6ab0e4c0df80b70176055c5e6815297e306145f8534f8ac60e8a996c45326d1129e30984a690b71d0c42d42958bfa0a52961c0a508924b0caaf4b4f8126094c7624b47969e2d1a992c71b0de93af601594489d473af4751531588a618c2974c823280d02a62ce82f50151216e42d959aa5a3208c44195dea58f1d2471852a986863faa94cd0151f220a0482b49f383aa27ca937d0151f2209fc76a51fb891a051424a43798e6a0de48fd955ea4ab01d494548138c26204a923c2f72a492fee3058bfaa46f07640ca91e9836e054a8f1c29b052e0d0413c51c78e8218ca8e2c23526b945ce04991e8a2233e7c866d01b04fe3b7a81ac1bd0e5940a67cf82292005404e2b395168f8b0b4415c87c50f523ec27f5c16b06413ef60f7802f00fa4daa6eec5672871083616482cf0419376e6ee8dda9f6315fcad04f0185e601aa722c1251c893aae2eb90349a870bec6a1830f07053a3616f82229a87078c17d81231a860ba2722c4d1096d1e363c68dd89c831d249514e1d868a4d8270bcfdb11ed21e670e8e171c290e5e35a887887270e4c1cb841e9c13404c769827f1f1d) (q (ReplayFast.packedGroup 6 0x2ac4b188ff11b2094c0e6809305424d4c9b240ab82c22464055811d03f2234c5a788f881570a54181835506ba04743db81630f7e02ac93188dd04120b54477416383aa1dfc93388f500c2498c46e41619232192414a811d02c60d341a1835102c22314483894312d225fc12981d505421efc3bf926724c623aa0b0c1630c92007c08e829d003202fc4598917052a0d0c1a681dd06d205ec0fd81f702c224dc159893918ae249427082850d062502270c6b3127605b406742b3852a0d0c1a6817b02c224dc39a811d03aa1e6449a4285823a184c39a81d50a060d9c42f870d10c6213c3bc87c1102a37acaaf86db24ce00941594161922604740b087bf0c0e0a820b0c11d0c261ad439a81d50a06028c1b388570efe20546f5955f0db6499c9bc9357004a01141ec8161050a127438687c105650a168f383b70af6506a0b0c38f00fa0a54195811d03da1fec3fb87770016201c04e816128521ef497841639232192414a832b023a058c45d88c1116e142430987432b5e4eb449087e10fb220549bc935707f20c2446284f3117e05b49b484ed116a119c142836286130a5408e834b06a6138445a88b1262622fa0b1c295023a1b7c397816312fe258c1a58353127a23fc12995ed05420fe43dd84e10fa24ecc4b94163852a07e40b1896906a61ce447c4163823a0a54195874326964eb43f0877f108600943ec9217102a2484ad7861326f24d5c15080ab00fa058c26d82b3a71a1d820b1c3d9008a0e3c14a832b275a1f8c3a181d50a060474051836703da1c3424e91e70ff61fdc00588072852058c159830912511cbe14a832b023a251c4a9834b06a624cc47982532bda0a841fc87bb09c21f44397894a8dbf04740fd81f70dbe24bc0ea873512c2251c4938c5712921e644a2495183ee07ec62b8949098625424b0c295065604749d689210fc21f64279877f102a485c42189610ec3017c08e81f726f24d5c15080ab285220343b0920f1f6124be14a832b023a07ec0fb894d12c624bc39b8c572c0e25ac3f0881526ae0eb44ac46df852a0cac08e83670dbe25344b187370a12184c9a596070fc21f643ed8815242e221c9bc82a112fa24f41a393bd26d223fc3588973050e217c9c584dd061125f61b1868312f91b7e08e829506561cd436f95af275a24849a587e10fb213cc3bf8815242e210c012938d12c34bdc4b0538da6f24d5c150961d07b250a4a2e880c8dbf075414a832b023a251c36f8933068e4da4479894b27a64f0c4278855242e1df415082870db51b7e18186d1052a569c1ab4649885e24620f9c11d0c26142446581cd12460a54195836706be0d64487827b06064da439b9363122a1f843ec87db0d6613dc9ac87d7102a485c42f88870dbe157414f9357054215ec32481f2a6fb092c46e4967a61623024adc967088a256a9a3d30b12994b8e971893c9d070164741479189ee1e4299ec09326914c5e0ed9315a42a065a976c08b0ba609d2972c16b28714b1610392710b0e57aa954c0bb00454a6e19c8920a52f53548ce9636a51f01449bd528988a60754962528581ca119293ac5470a7e16ba18cc31906b1018e2b08062a4d315448c485a88f5b1eb47d8525ba88e1fea66ec02700cd16262c4961287270e4c66e4d4d8726353292cc39325d9314e1c98c52979b0e4c5e6445587261152064c393019120ee1c9883a80ab0e4c02a48478726211a078c39301e148661c9960aa42b0e4c9c746bd87261af2085c393021501c61c98070923f0e4c48f5209872656aa8f9c39324b1471e1c9933c97130e4c5c451078726441a8e1c39327c946161c9931682cf0e4c0b34b5587262d528c1c3932719084e1c98212a06b0e4c9a3503387264e927f9c3932411188e1c9862294770e4c51d4feb87264852734c393253539261c992849bb70e4c8f941278726049a6cac393230536361c9918480470e4c0114551872615426a1c6d50a51339e6a181f7258240446c6814119cd36360fb92c12022050479b4d4383ee4b048088d971a8604740fd8d9504123634019822d207e47ac85a4d8d83f63e8c7c78d8d1f4d365608e81fb03ee07e47bc90071fe63fbc80580330c9a038ca11869f12e2220c12994e49a8707dc9609011044e0a5408e81f92a2e053498895891a863e0c7bc82091b2a0c041a2834f124a094c4774d9583f607dc62b89569a8707dc80892c102820a54a8b86ef03f6505c2b08d431bb63fcc6ca8f369bb707dc80892c1028207ec1168ce7207e365601996289a8707dc0fc9239050208b47f74ce79e5208b47a74c31852a54941a988cc978b00cc4b8c64d280125762f3835892af25c44ae89590986255a4b8cbc5098e13044b84bc592fa13144b54b6d83f244425a3c91709e6245259dc71b0c85260e0dd9034930351dc97a451b83a2146a4bbc60d238d02a634180a892df0dc46ed494f83c6350a49fc33d178924c636086f09023548440844a78982129a160c54f058124ae0b794ac9213510c6644903817630c23b8c5670ee124063a691de91f7156cb2248498a16212230ec61d19cd23861c9829d023a4a5a461c02d28fd146e39a851a8b6f175c2db48af85de40ca409c02f283920462e691c28f33130440941f383e61e62160c68f058108be5a38f791f2208bc71b47e5aa7240623dcc1fb03ee315c47d88ff0a9e14fc2a585470986) (ReplayFast.packedGroup 6 0x202ca14417f823a183439f887f0c6615542ca85bb0f7e0a8c281836703f607b414382810eba3a9c67386510c9e218a0b1c295023a25a44a3834f06a20d1447c88d3031e24da0afc1d5023a028c14a877f0196057c4b48947069e0d4447c809311a5057e0ea80a30efe032c066873f10ae1474900850306ce4c0c8e9807d07b2057c24f81ab02fe13fc42287f305b250a4186415f814618340af8877242e48c415194292326479a0afc60d27ea18cc16c91932811057600f80ab00261cfc14a811d117623140af88b706a20d3c1a288ad116222d40e8815d04a60a843df8857102a50eca918c7126ae046424f84bf117e0eac45e816188ce12da0afc01f118a22ec009811d0156183414a832b2b424eb40eb8b930fc21f643ef8815242e21ec9bc82a112ee0fe42aa8309115a058427a88b52852094c3f9918a803f22cc05580130e7e04743068629052a0cac05181d5003e07cc31892c9265a4f0c43f88770efe205490b80cd004a058c0af82270565058e08e894712a24e34493415f80260754055873f023a007c0f9932d01461834318887f0efe03340128877242e205456584f9052a0cac9e192c90da218a429f854b03f2058c3028fdb0a2604740af87b9271a23ba0b1c1d50e7e04740f9932d01461834318887f0efe03340128877242e205456584f9052a0cac9e192c928b2144c281827b069a058c0af836323a64e3424e83d90f5907ce0f985dd0bae047427c80a32512017c30694af0b2a075439f9319263a07dcac1937c83e7177408e860d01461cfc0af81f326620474051860d03aa07cc3df82a3246217642ed85dd0e7e140c0fb85950616205c3c080cd0196017c1198043050a092c455430b823a028c30681f30f7e0a8c91885d90bb6177439f850306ce07b498191d3071e0204024830b04660f6c14286db243e1de427986d310be1d7434386850f590c2e08e87bf24624c0c040838f23a6028c30682a30af216542ec85db03aa1cfc281836703da4b0c94483d709e61b4c67394290eba218c402867f10c90a163ea8295065604741b381ed004a08cc3da94110d6a1db4431807f04b107ce2ec85dd03aa215c3bf881527a603340658025260601f48d3415f852a234c4a3834d11f1007e08e80ab0c1a004c051873f0a060a541958367112258249f895a12b5e4eb41b085dd0bb61b4c3f087d90fbe217c3bf921710f615f4421923112ee00941f7823300f61a6c3b74013823a02ac3068295065607cc009815f003e25344bf96090bae1774ac188fe82bf004c0af80ab003e008614a811d12fe23641a6834325c623fa00fc15f2616232a009c11d03e6028c055815f053a18a431382950656004c1b48351069e0d143a488d911a62324466850b06ca094c46b95ed24621b041fc87bf0e5a149c27588150956235497f88d0802704740f980ab02be183414a832b03f2004c469894706a6582475588f8802707cc055815f052a0cac00988cf0eb22342009c6d1023a02ac30682950656008400c801f03f2004c1a9872f2c121d642eb8e1683e7057c4b388ac82bf22cc055815f050a07cc198811d0146183400c854706160f0c27088ff0a4e12fc16a93672a8913860e6811d0146024c0c79365127a24dc3bc880f25fe1f2c49c4331823a23cc0c789328617073408e80a30616032c3bc921724620474198825312690cc60108019003e004c47b430b8042006400f8013012623da0f9c11d01460a5419580210032007c0098741267a07cc47c4285852a0a141a780ab03ba4c444a641dd823a183414a832b03b90a16055828506164d3448b430b8c520acc0f588e4856716ac673428582be05ec1ac829483bb54acb04415f81560a54195815f02c207741a0952512a625a43ac895e83bb02ac0af8161052a0cac0108019003e004c0ee88f9120e0d1447981f38eb223da0eec0ab02be058408e80a3052a0cac04993f103ba25fc0f5895283bb0a541a2890e82c30a54195811d03f223141a48345116222dc755932a82bf22cc368817b023a02ac30680a3171a23b414a834103e6244a055c6491232058405588b302be245c14a816303ba0a141a0890c850b251c499952503e5077614a832b023a24849d684f909ea1f8440a81dd126e250c49d93790e8a17ec360893107f2109423f84ea83bb4da4a92897882c70a5419588cd18624da41a088db119e0c2c490415f823a22cc05180ab02c2192414a832b02be07740ea816311a6233cad793ad0fc21dfc40a80cd26ae0f64468416383aa0a54195811d02c60a1404993650efa21543ef9319275a254c49986c32ae1058e14a832b09ea058c49088f283bb04740518295065623fc46c894d06624cf20afc8b3015605843248295023a077447f893d11b2024c9b48345039a4d944b9897f0ef6057c185878b2c3d07760b088b30156246414a832b03f207540ee88c9119a4da41a288d711b63aac9e141dd83aa1d3408e81dd050a024c9b287790efa203c42a9319056624dc4a1893b26f21b041fc84eb0bf224c423f842485670a549b4834512f10a16478936911f90776476816383aa0a54195811d01261e349b240ab8156569c48c40ab8156058432482950656047445688bb118222c40e8815d04a657b415083f90f7e1eec42b881528761f449ab92f10dfa1ac435d851f117e127c2758467117902ae0b08649023a)))) (q (q (ReplayFast.packedGroup 6 0x37ba270c50b0a1e1434603811314d113761c6850d0a221b5426d8d03197215fc2408df30c961374b178299297e347426fc2b30b76472a26ec50b0a1e14446088bf729622f7226dc50b0a1e143426d8c0d182213d428a84dd14d9136e285850d09b62fac5f2851509ea297426ec1131961136e28585110982117e1d68c02871f0b5c285850f17de304c2608c2085af143c16b84c709862f7216bc50b0a1e30442628bea833306646768cc519d615740f886d508be0b5c1c78cd9297e331ca5b8cd7071a15fc8e5828718c90e3e67682d703e233ac26d838e85af192c32682d719bd136e28785110aea15fc1df8cd6871f0e3c22f8ced0aba217444191c888bf16e42dd8cd9297e331a0ccc1990ac2159470841999ad6066422d80e50c9622845b8878310460acc942419999e600cc07f81dd0a1e14340cc8497092a117c113822b1812053423b8c4701ba0dc20ccc7150e3a1bc40ee8199044e37dc2d8449f911248f40718b7083330e9c01982030f421e7c43a886d0332127c36a849d0957038ca01449f8e4e071c33985310c9a12742f285df04f60a0431485a90a820ac46998d292a62343a0ccc0ff036a06f419581890db2066451e449d8a1e14346bd94a91bf9117e24a94b923a2080c6d68dab1ade1e8436a864d237910b614581ff0f421e7c43a886d0ce614c48c843fd98ea500a16bd4b9199d07764308d6103ba143c2868ccd18e608b4023818719ea038c07282d71a510fee4c9898f09e626421f8c5970b3628721b8cc1f236d0d9e0e181b502ad0d96a628dbc86c751f4809436193f235221a8ccef192d0d0e052860b0bba49ea198c0332bcd0c2e6a78ccd18e6136413f85bd1a890c266b9849b1ae10c1e285851113f10b5ea548d4e85670acc16b94bf0a6633ac1438cc685af10b414682a28567324c6328c89050213642d042a399b2136466f42a199c6334464b42999baa13646f9428591260fc212cc01500ed08ce24b94ab091907ce287850d09b220c20f6c013171507762ab855b19d906aeac38e4901e219042d2891e831f1d14979417f9d463fc4761827f1ef90596311925882c7585caea415f8bd617d42a8411d810e051cadb411986d21d3433040eda9aa447a055c0b7017640ca03fc5630daa530c44e40218ad633da009ca3709ee2e02000c001044e49d467340019166004c000829503f20084476892300fe243c1a283510d16232c0498ec480ff01fc39e806a80ff0dc44768295065607ec0fc96070fc21f643c787cf00fe232c1aa809326d24b5c48a81ad1bb2245c3a3852480ff23b408e8295069624349d992fb1229008600989230042246414a834f121e07742299311122d008600087450bf6468a009c8b30042569c0098021000209ec08e80a308520a541958919121e183439981d326421f843ec87e30fae485c91888a700fe0d1c48686b501562454204924d0846245c2eb84532c1102ae08e836703f607dc282816510be06ac055867d02320bb4485407f8da20a541ac88cb06064da48af829f1229004e46f926312324d3448b84530025008646f8001052a0cac08e802124c601fc1a1891911da243434585dd06ca0c3448a924d122d01fe93186d1052a2464476835d11961ccc2ee93690f222452010c02100fe03b40af9369168d057e14a86d106ad03b6010807f121e0a5419589171242113c488407f80021d2c00c85472c724b7c29040218da214fc2a581f90c0a3f6c47640138da203b40ea81d3039a0084009807e81db03b448c415d81264ea2076c917023a18344888e0100d503363a28c78819707ec0fb82fd250502ae183870c80ff07549a3402183aa073446c401f83b24bd408991e8802700844bd40019166004c000895b1166000400f844f0892255200fc001116610bc4b1844512b1004e00080131176110c45c401388a2112c4aa4001852a0cac08e80ab0c1a004c00f815d0146032c000960927e256bc9d683610fc21f643ef877f242e21ec421923112ee009402185bb050e01fa065c1d501461cfc3068817101e4dcc3e08781109e21dc91882a3019a032c90093f50c66010c01285bb00ff15541f7823326450006055801f02ba058c00981d5023a1cfc281860d2606474c0af828500022b2c96484db09ba07ca000c11d05320fec1fe838f014607b400092252512487c701884f004a01142aa8577107e17948e588690d6e01fc22f84de8003047414c81d509ea136c26e80010db605fc3be88552a4500061c781d5023a028c39f85030c1a0a54195836700022c94a9192c30aaa213c98e8025008a485c3e7885f0f6a0964151400187561cfc281811d0c1a0d9c0fd81f7097e0004319919910fe21dc33e849d2876485c08c818f054500062ca85550aee0f5c67380ed10d221c443587550eea1d5ca0885a30002130c1db429987fa0754051873f0c1a48c46fc87bf242e215c3bf887718e203349fa8633004a1554a364285802605740ea80ab0e7e140c08e81f913e64e1428e84db09ba4d6c0f9c4bf07560474306836703f607dca2c86310b6621fc33e849d287604640c7c2d705da12ec496417f83aa0474051873f0a0618341b386db05321e543bc854d0b2a127c90b885f19ce0a8c16b87ac82bf0574055801f02c6004c0af811d014618343df82a323a60124918930301021cfc43f93f50c6615541c7817f28ea) (ReplayFast.packedGroup 6 0x4b14af582412601002e666807f0082358438481f3014e05f40058489090a11ec6538cf91b32311c6d0803301ca08ac8ed876723522dc2005c17d0016029c03f81c3036a3694245815082fb05f4005c0a703e601046b0870900fe142c28784bf12ae08341228141056658cc2d8847f1a7e353c314850b0a1e143424d8bd917b6136428a800a841b12fc0e1850b0a1e06d428681512212120c2458da11b32126c5ec8bdb09ea294a053c1f300fe01046b0856b0386142c28781b50736159c1ce80370fce1fc43aa876b041a029c25f89570566054424184e1008a476ca5a82271a0216bc24d8575076d0ace287850d0a2209140a096330b6233f4008801d002e01dc20c841d262e17e418340a7814e05f60a68d54814f08340f9807f00820bbc6aa8669091211ec6798567073a1fc43c487e70eaa00dc1c581ef0a16140428691e7299252d46118c2f18a20acc07284a102f605f40c080a70ebe223c355851e841b07cc0208d610e1233ec1068dbd029a0c22106c567073a1fc43c4839b097e08340a08309a96a3122106c50f0a1a33f465480dd16e107ce0208d610e1207cc1068d39079634fa106c1f31a7201046b08d55029a1c241068cfb079e30da106cd55029a08341b142b3985e46d4628420d845630fa0f9c07f090a35540208d610e1201fc23f848b090a070c285850f036a14340a882452c6616c410681f31b6e136470384c5056507ce6a7850b0a1e143424d84d903e60ace2638c06841b18a43848d3f07a2002e6588033071a07bc28685111bca373467f80e5297e106c20c80491a3237b47638079001615842dd88730bc1010603f85250082121410682b307d20f5c69194c51b650ace6f383ed07a60d92106c07f0a4a010424280ff038606d4184820d05650c262868b66856701fc292804106120ad423f848500660ec41168391071e36dc15984dd1bc90ace20d849d056630e46f243919b7a0a64a5f841b1c1616dc61c8de6871f13641c8807f0a4a0104184865b074e07ec39385950e46164c2a885b508fe00cc07f855b076208b459681ef071e126c22e8daf10ba106c3cd82b304010e3e285850f036a06f45ed8ac309e613d417e838f14a650e4163430988fe121401980ff0762142c287850d1b72504c6ba8503061235c45ec8bdb23ce13d4a1787fa8a07070c0da820da98a0542020c52501fe01fc1d88041041a123ca5c8505045a4d72106c04100fe0ec4116814d0a0634e2020c5250ab601fc1d8822d0a6611ec0a69413008204246d040418ab60ec41168b2d0a1e14441e6951d07ce1f9c6248c410f4e0f0432d8041002e0832299c55b23a214ca1b2c36518a914ce34c850f0a2236946cc83ef294e311a292c07f0b2a328424483b1045a142c2878d5515aa0504125451fa9822f8a28ec4f31431142601a8c588a0b334ca098d6e8a071d9461f44e198aa30dc62884df8936479a1b0c5c90dde0a4430243078a161434a4285bf09ea13cc52e41dd805e50020ccc50b0a220d8203fc07f03ba050426f407f8332077403f84971a92053427083070bf2142c286958c89c30f241ea8c46860f071c24b814d036a036418344df99e6333461f822b248a33348e88d3888c3142c287850d1bde336c6f38de51b9a1594325849b09b21384603846117b2208c26388830cd9077603f841b0332143c28681dd0902121c26f8de71bca373424d84d916f1137e286851109ba0f446ea82990f251376285850f09ba10ac6ea8dd10a2a126c5ed44dd8a1614342888bd1179e145414c41dd80fe106c0cc81b5037a14440cb81dd192e336c66c8cef085629845288cdf07a211e467141dd837a01fc0da81970836066428881dd09ba330c62f8def1bc2137c64a44dd8aca137226fc3d5030e10ac52844dd83ba01fc0cc81b5038e034c20d81c30a161434288815108f213744fc8bd30bf256341ea8c5109b2312a26ecde5189a32c467f80e50456500a0eec1dd038e143c0da850d048a053424880d72c8e005c16ccc0908ed0b5e1e8851516d1066669f870903b901fe0ee850f0a2201fc0cc81a31b91066603f8ccd03321c5438e86f103ba159426e84df0e1232a46e28481090e1b546db8dbd0c960b5c3368883110a1fcc411886d0a0636bc26c82d9001218b2281d4bf1a2a33c463e44df8a1e14440d18d9889bb01fc0ee850f0a22137436a81a31b89137666685652a3a1fb443a839b00fe07740ac91fb0a1e1444a5c81a31ae105662b295e080ff33340cc84db09ba05642b2807f028a329c24a951d2972137c3268ca280ff0e3411986470a0615fc6848cf9006e01fa281c56503de137ca8e8dab0ce6220c42e85b90b763674a5f8d1089bf1594a6141598332333426d838d03de342c6618e111b5a15fc0ac951d0fce0514119864709bd13760cc850309ba330a281c1990daa330426ec1450332333426d838d03de08cc32384dd02b21b546858dad0afe54743f384df90ba16e42dd8c9089bb066466684db1a1238446d5856523a208ac0a08c5c89b71c5438e86f10a16143c26e8cc10902121c6fe8e0b0936136c27084f317b60f446f644dd871a07bc38a871d0de2143c28685110ac2137424384791986326465a86d50afe192c26f962f1819137e65a84d9195a52fc26f8c9a89bb1c5438e86f10a16143c26e8cc31c1a120426d8dff093613842798bdb07a2)) (q (ReplayFast.packedGroup 6 0x61c1fe41c78082002c6b084871b1201aa03fc041001601fc6b08c4328ae317a0ccc0411ac2142c28883d314ae0c1c1068a6481a712140a9407f8082034c6508d61001601fc25f8487033235fc15083e71b6200ac11c94b50fe25174593419981a6328403f8487033201046b0823b00d61a846d68ced07ce4d7203fc05f00fd066602f800b038606d4a3140d3836a070c02f800b01fe053a020c00b038606d40208199090e053c020819908f2071c66f80d3038f01040cc83a7053a11e424384850e12002c0e38d811b9232a46db8cfb006607cc11486c4838f06641d3829d05320a8c16681f304aa071a166c03300161c8c0e182eb0082066423c84851b0e37fc6808dfd0aca08a436a8203085a1e8c3d0879f1b2248f443a886d0ce6056415986471ae6346c5b8830f01ba0b32151c299006601040cc83a7053a11e424384850016142c0da81bd0a22175c20d81c7032e361c6ff8d01191237446f285650452061c03e842b0406294453187a3089e1dd404b4299808206641d3829d08f2121c2428cb50532136a14ec243250d095612a80410332121438a871d0bae1bc414e8c910b764d1464a429d81ca142c288864b19ca47240bd8883060e208c316846309ea117a12ac0410332121438a871d0bae1bc424387090a1e143428884d917fa2f9460683ad1b9232a43258cbb07664722069c0410332121438a871d038e175c37881f3008206642438709036a06f466b819706a2034c18341c78332095420d8d451a9213640da81c70a16143428880d717a50a660f98299033201042438c968533066420d8041090e121438482991952330c6318cb1195a159421584d900fa577c8ca8400853306f40208199090e06d40cb841b090a1c2414c818719ca37246f08a611bdd0a6664a8c810c9615949688cba84ab07cc0208199090e12147088cc119d633940c38c9283e7095436a81f3008206642438709036a06f40cb829919b2335c1a88a6119b50a660cc841b19d509560f980410332121467641f3808206642438485036a06f40cb82550ac215940f98c951c22039401981870836041c6f0820b0f0509560208199090e12141d3800b04aa363c66180e52806089c11492871a1509560de80410332121c0da8197074e002c36a81f301ca0954a018c77044e08a49438c6683e701040cc84870e12142c28685111952330420d8cad1962136421581f314c10956017864b0082066423c80e5114204143c1882306164a12105c7f3104632ba0f7c029046a1b12009c01309f213cc51a41999a7201040f784890332095414c8227041616c410682a3079e30d214cc1ef0082050c12a8299186a158c0cc83cf0056514a14cc255008207bc2448cec84ab159c8e88233046a30fc105c041028607be0cc81ef092a34e41058255006a52e414c8d7d053a0e942b38cec853b038ca2f4299a972143c286856328ce0dc406e84770a8614ec2d7822723a2333a12ac1c300161c8ca5c82e9292a32946618ca31932158c16882552a3a325a12ac50f0a1a1f9c3d380db1f62297c11380dd05b1082e0e1800b036a053a0f9c4f917f107be0f781f3194e00cc66941f3806a00dc64b41ef83e6334c0f98ca7008211ec6d080e5001635fc0cc838d03de49dc5b8911d0f0646a467c87a70f420124114820b2b8e4f9c3a9829d04aa36ac13d8079275e34420f9c19903e6159ca8e91d10fe21e2411380410ad611ec00581c30e464a1c60482eb05320c265b880dd059236e20f9c04108f6337c64b80e5020a46a43f6839f079207ca159c28128e90a666528229193107ce1d2856719b506663848cd70e1236642b391d1001601043848d810386143c391850d045208d467d8c49223a525417481432965010600581c300821c2428581b50a1a14440cc8153022603fc11982b31b7a338c81481f3041a3834183856523a2369424084db08360a642308d2513e90ace00581b50386054c08981990e120acc2fc83071a7e0f446a442b39bee0662119c00b1a5d066603f85b100ea06620f9c48b02fb0d8c6d240418016070c0da91c100824a1a03fc00b06cd01062b5823280170104612800a808301fc0f980ff028201046b0804702fa142c287806b16ca2da42618c8c8547044c18342338a7608ca020c00b0482010403f9287181208ce2b6823283e701fc0e181b503e60542106c71d0e2a554a0f9c07f0016081c0fb871d0e2a142c286823f009e08346b095eb03e6125c1d4937b15464c5cac6806b0de217e45f041f3801601fc10681f31ac1083610684970ad65882106c3a72c4107ce03f83d307ae379a0bec3d707b63152069c50f0a22299c53640a7a9b6467c0ac407f829a002c103807f1ac2360c02080a7090e11e465081f307b61c740e387150a1606d40de8511032e0c1c37885f901a627e46f78de5190a061c0be41f38016081c6c181b5037a317c62881971856061c0be83d3189905f638e87150a1a0c1c36886f114aa339420d82a2814f002c103807f1ac2360c053817d00fe002c0208c1901fe1254a5c8d291ac215646b5839d0fda21d43f887890c9a2134339817b0da20c1a0bec07f1ac2002c1038d83014e311c0228cd31ac208e4014943f10b1029e1ed83cd188d01fe00580410a1e143428882410b0e05149438c092c664a342b6849508ee007420c841c8083081c395871d0e2a) (q (ReplayFast.packedGroup 6 0x1604320874d0e8a184e30986b70b86176e8149050833318540cc44bd8ada176c2d784790b0612f2296c17f009e0134a778f47028612040a085db1f3641f47ff9091211e14b4826470980d6095484846fda3423c4c15846dfa9de05fc02685db00d2424437a86df13fe131c50046f593ce27ac26189ee8dbf13044fb83ad20f9187e4d789b3136226d41d684c1223509c613d861f04e21f9236dd5a313911b4e2fe82970846512c360d3d729791aee5768af308822bba2e7c39d059113a68fe85830b5d111e22384e908863562274c44716ea11345b9428789d2139a140c28705023c0c13f902a85030a041468ec8847b2b9c5758adf150208f457942cd859a3bb2273c5cf083103d60dd817f009a012ca7785db0922139c07a46b786f6073c28c959103a62642273c4e713050c7e2d985af0b060c7a358c9db175611245d6469b9802282a1bdc67f0da2184c2e186872b221a644eb820906f51a665a28445137d0dee39b82f10fba0dea343c44f088226f44ea823d13bd184e30986850d0e1a2411e868b933a1124560468993a611245ca423d85e2082411e4687967a26ea342cbb513b9184eaec8ac713d62e645e88b411782082430982f106e519fe33f8685180611145064685889e564a33fc9f117ae11245f542cd9f56437c85c82cd12e119f603e8187005a0274336d49d020519ae016949a8cc31b040bc452d893614b232ac01504f63f6c313d63304e9151612a806a89db03940c3802d08af082c22b445b8c9632ea219c06902ff132422d8479086605fc7cd8fa105ae3e7a22dc17f1f3a05fc7d0803b0992116c0bf937b0af6151c33686550b06161c2a185410a8a106ca3b84ed0b6217e47cc84d900262e122a2c45b08460784aac80d728ee02b48c19033083203f424893d7058e05348fe443382fe53bc7cb425596f609520bfc5b10af61604066937b03c2181c9bd857b0b0e16c4948803b0a8e19b42a081e10c4e11e409b814d170605fc2a281c9015a1b84219959c82ff16c49bd803b0c4e05342bd858708f219842a3866d0a8207840bf46338c662be20bfcb8301ae02b421982930e162884508926f045205fa319ca2115d62bcc9238a808c4f00ec9bd857b0b62198496c85872522151c32a85830a820784a7793070922192409a866b01ae0c040569183272219cc6af80dd08de1064035863315aa2decac6862716d119862a386608ce70da43a683b08cdb044c98b466b8b0e151c0f0803b27aa03ec8c180d688670d641af93d70bfa10ca330c1e1123a40ca32ac57b0ada19542d8465f9fae061c7584411882213b2143cead1f920a1c7c3444796d62d8c2238b688cab16042a180cd0cf5194606b947701fa460a327cfdb0c8919260f0955902a519165948b1b1626130c58b4633a00642ac7cf907f1dbe421c2b290cd071a01247de463189f213cc52a4627841a4012306c1730c1705bc0114607838a035a2f2ca430fa6131c52245e1a06612422efc56d0bba00ec12e45dd8c3255221f9c3ad0d121ff41f945dbac6a15ea2ecc4c90b875604222844f159d16fe297866b0b3d16f68b095bd2b9d16de0ec806902ce07240568ff2812306c404845b386da048c0e445ab8e7607540308d788b47078405881c8847b08f43d891f884bb0974afb45a18b42168c4ce8ac704ba362a2d1c44d0886268c12e8ace8b432b2456b89a50882097456845898e221c842c18dc6872b03241ca457d88ce20922bdc56d0b5d15d62b495e88acf0c3c910455d80ae014c0e443e781f61994a4041f387ce07ca2a6c31b039114ce2b392a08a5b08a4553423386de0db4119801a8a4b1b0c1a286f48a3f18643d7919d0dc1144645490448a1f021c0e4450d8aca00cc9fd87c911161e94a6b450b8bfa109a282c7210b1a10c41e14119953a01ac1798aa08017002c08c450380163a0a280c00b0b110476005811c89c3002c93444dd801658c226dc00b0b850e4e00583928943002ca43449d80162dda18fc00b063d1186005962c88bf002c9ec445d80165842085c00b021511660058660885b002c32a43fd801645921e6c00b25b90ede00591b88763002c88c439f801647621cec00b0cbd0e4600593be871f002c51d438b80164af21b8c00b23110d9e005927086cb002c8f7436180161912075c00b01d50d46005872c8393002c0e4430b9cfa578a184c1db238d0c1e0ec8a0902a503d6005866101e901961ea842b008a019422c42d980163a0c1e142d18aae19c443385a2859b00bc0168f2a8017002c6ad42a38a5a100a150c53108050a660278243034102560c28289012909565b484c316c908ce5cc8209168108362618b3f04122e5a0f9c23926b9071e9748782838700a41158832837b158c95041b581ca0dc20ccc5eb0c8105f641a84de80ff0a349f640478ade0d82020cb5b16ba13cc5b0400b801605f466680411ac201fcaf5822d008e46ac6b6855b0a1a143ca5481091b0d011e0be800b0082011c63b417d808201fcaf58d61199a08b40cc8ca1091612240be86a500d5066600587230386010403f95eb040e0bac6b08ccd045a156ca6b94030f46037491e8d051b72196c184407f808235846668233046e01fc2ad91d128ae36b203fc00b036a06f403f94c5038e32840f98d8118ee065c0c381991b0907ce02081c719423584666855b046e23ec3d1923d0206) (ReplayFast.packedGroup 6 0x53bc9e0800305de00ec04586872b0601c4a26829b04f607c407f859500be124423684e508de138c5d380230b020ec41c592590702512c1a3834900da132436f9091018209542ec465f83fa108a30fc02d247a1dd4a6e40f5824603d2296c1b11fd507f613d861f03e2106c32a409d890a11e40fe809d0cbe061c8a588a1227907f67588f1511423c2a04ec02d0d32537404e91a900fa1e840fe852c8d331dcc3ba91a90f46041c0fe80e51fa519c6786914322563f54016818700fa50840fe4655a126421433e8eda8c3f187c2fe82cd80ea271a07ac2eb0b0616a2001c0f500060914166861f8bfa16c2166c0f5000609142b6817f0d0e012c37e82cc8bb31adc18fd09920722f147cd42cd828e091421180150b5e58cc2d885810832190438b838b09ca1b4a07ac003048a0b34264814d0d0e05fc02586fd002a189ca77804d097a03d43f285d881eb000c12294ef02fe0054343804b0dfa013425e82cd029a132430f8003048a45bc26489f90bf218e407a856d02fe012c3438147063e0c0207ac245028e05340bf81f101fe15b41b4838b0b5e302433d858301e9187e3138fdb0bb30fcc22d84ff8c8a424222dc45b09fe2c4222dd567088a2c7a1f9c61f05af54dc4da42cd80060914219408f8e3e13c2001c6870006089c047861303fe4144a77904902fe013425e804b0dfa005c00a81f101fe108c264857b0a82150c2c1841923fa0fcc23f82c904aa414c16b82cc87e74f5ca2582970c8907fea77817f009a12f4343804b0dfa00542ca805f073612fc23c84230af615042c1841923fa4f5ca25829715ce2bb457783f315e1037e28a8a56811f53bc001822702fe013425e868700961bf400b801503e215b420d808f044e412406f85c904ea09e465f85fd264e16b42a184771f2200cc829904b1daa411482784d917e1037e7c88033209a412c76a845b202a10aca0891a51fd9023e13d93af24dd000e001841b03e2023c0ff861309921aec06f8fab1dda19540bd803301860024a1040df8d762bcc51090d909ea037a0ffc1ff00ea000c20d8297297a560c0ff803b0bb201b402a45d983fe000c0f8808f08360a5ca5e84d701be15b42e9958323fe15442d289c689ff112458b445ba0a6061c76a41ff954607c40478003083605fc00a857b0a82106426b80df00d2176206fcfab21b23bb486e80c3030e1b543d1884b09fd000e826808f0d0e07c4a7790490006412a061c56529ad000e7c8842b0006159401982030f361e8c3d087a70fe648f43ba887503fe01f420190531fea34ac29888c3030e3ec433880c3018e037c67a41ff90461d547608ef30a2e0f44778847908b63bba047c6870ada07fc20d9059090a11fc04785350d32413434d82970b5258f435d469ba97a2e9c9eb91ff289616a40dc91a08d33106c23f8535090a53bc2c184b50d3252f414b84c90c8a414234cc03b08fe151c2a1856d00da01542f3867a8cab43647768fab21ba061c91f408f88fe121420d868729de05fc00a804b009a1bf425e857b0a82160c20c91fd0caa023c9eb944b052e2a445418a8915162a342538a7e8137061c2b0809a8d0f161c121857a83ff07fc82646139d3a415a0ffd4ef209241648259053090a11fc828904f085607fa29ac27b1fb61b0492f452d88363f2a231d1d51a850ffe21589e483ff1c0c1e8851527c62f420f8c52d00ea14b4122822729de07c47cd904d20fa3d1c243848b0902424484c908f0d46159424d864b0ce2220c44588230f4a118c002820283e3271c1ff81f10a5a090c122822729de00ec8d0930f11c207fc08684d109923cdc7a18f3d1e525644309868687ff144c4fc83ff090a121c7a98f4d0a6a1d1431c867f0daa3d4229ac52d29de0ffc2438f4304863cdc02484791e923d3479484851ea6144c4fc85a5000215b40cc85510a6a19047a8955d0daa19fa29acc9d083618dc7498f45073a01f401781f51e750ffe2b6852d0486000428989f90b4a095c931806d13f60914a77803b0d3206642a886af07fe122c24090330a6a17e433f870d00aa1a6a386c51323fe1a6e5e984f304aa429229ac6410e52441c99c842302e614d234cc7110e2e18e498383ff2066108c2bfc0890a6b02141db43ff9e963cf426184c7176e0bcc5cb41f18a5a07c426489f924c607fea77852d048a13240ff89f90b4a0004121856d04ae0e36ac889c11e022e7212bd49f0e221a3c0cc855083ff414479e904909020f44827849b1c0a2f6a0f8c52d04860914a778485090e11e47a98f371e9a3ca426484871e923cf47a1822713f207c4931959083e3192c2b2838d0afe07c434386990d360bcc7d887ab0f4e1ea443a87c70f3614d41ff82b903fe16d479f8f3b04f6095ca988f388d0f2f445f4842b05e63d147d8841b0f4e3a4c6138f508c274fa41d68b728a5b15b42ca805f02fe012c02786fd0a5a10cc26489f90c26121c0a684e90c2a3cf455985c30d0e2e84ac846158e9a3052309c4c9086614b40bf804b009e1bf42b6859500be27e43868141022604ec30a84e90bf218e490686128e1b10cca77817f009a12f4296804b009e1bf42b68f4b0e1a14547a6470da9de3d0c1e8804f1e6e327400b8ac713d62f6c5e88b41093610ac1048f491e8a2e742748c09028e11dc272838a8c2b27e40bf804b009e1bf42b6859500be050408984e90b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac0a945d1879220e2139c5d104e5203e4078815147e0cd4527484da5aa177a0edc27b0fae3f6c3048843245e477c058874501ae076c1af4843ac661b8499a483fa0b60f9472744a7954e2a7454c8aab094e2a9241acc6f1ac60a3466448339786315a2a6c36d025e15348dd4119823201ac17b8b4890633e4c83482391c9d20962c18696902f021c13b827502de186c90c4815865a0cec523480f86720cfc1998ba890171d1437947fda1520a2c7cf47fb8b461b82169d3b505a60a241418f8287e70fcc79447f78fee0a247d183e91f3d1fde77183e91dbd1f8e85383df20e51f4613d94190fa11f768228ed505123e423ebc8a91f263b5c146906a8fab42447cf907320fe0f249ae47d38bf20d7c18493bd06ad1f4668693b718dd1f2e1f490768f930ba43df87110e4245f23e3c5611c711f06aa081bf0f5d1efe36f82e88f7b078ca5247bb8dbe2aba3dcc3b125191ede089835e80170da4005842d09291e9e0a187a68f6b021ca7a47b1832e0d7a3d6c26d061e1b7c17647ab9fe60d7a37bc42d0ded1ea60b583568bab17542a847a7828a091a3cac46b096d1e4e2a8934123051e3e8f687648ed715a43b5478d8762482a3c5d28727a91e062b5842d0cf51dfe2b4961b2bf21bb4373845c875f0ebc27c84f314dd1df63b284768ef733a48dd47798b0a58d23b9c5d5019119ce339849c8d0f4ebc3439419015a0722346c7450d1a0d423b7cf5721aa3bb486784ed21b11dae26d86048e8317443a0476781e6173a3b2c6cd2a051d8626d86ce8ebf1d1431e475d8ade347c30247598bfe17bc36f4753885a4e82346c501078a1a347344741862e09ca39fc14b028a065a39cc40d0f5d1cbe3878b3a8e5b140c1e2472b8aba0872393c71906260bb2391c6df06a10ab61b782ad2336014c3864589802a162238fc50307811c7656a8ab7159a367c563471584f60d7a386c3670445162600685888e07302c34885508dfb1cc43c846f788b2125236fc6930d1e1542369c6e506a11b0664782ac8d6f1a4c347869b8b921542147c577051d1a662bb82d08d0f0c5404381828ce70c540e446718dce1bb41a843cf879e19c473683c91cd519c61ea83e121d119ae35e86f6817f020c05f465fa5da1082311c6230cbe441435190fc8cbf1a843529100820f4a74083464789aa054a313c0931491188e86490c70d3e430a30fc58f1d19181e103801b073a0b8426d85508bb3081c00d81c9024e0ff22c4c017243115eeac8844113bd11b6283846d1491141e19d833914b913be55f83390676287a14ec5690539139e2bb845a85870b0c2a843cfa1e239bc1e790ea897b1ba42164471847e4cba236c33f177d116e2ac94e088ab4ebc08ec08302390a3e2ac828f19950d1e0a4813703910b3675c86a11d7507c690a81c882ff03bc011408d8096549a038c45509cd000e0f880ff0d0e000c038817f011a0b3403a80010b4a0bbc2b6803b068e489c30d91a124b206e40d881bf01063fac23c80fd08b61524161827688b72e9c211443395ce3c04575434783e201c40bf808d00ea13241138433068e0b5e22d82d688673f6c9768422859b02340bf822703e20b341c043f39f323e847ce84ed1d490e061a3837bab86425a1a3d0971f36424c76d8d13030e187c3d1423d88fe423a04ec05509dd0236264808d0bf2586c2c195790d0e0e0420d817f044e01c40f894ef13f208f404e867104e34c1c322423d8fca323ca0c86c306a21bb49cb408d80e215b40ff81f1000601c40bf8381047a000420d82270d0e15b401d85eb0c7218dc2d2818f099201b412b834704e2007492c837b03760714a0c808c86f703fc21684590922052409b809d0fca1b8428742718c8e106c07f803b00463654238837b085a0e7424880fd013a06e40b7827086f707141b594191b96320c6f18d171bd209c4335423d8ada498c0ffd5f90b5107f60d98606831f16940af417f82fe01a40bf804b031e13242b68071002a1a1c37e8627009a000c17781f101fe017c27481fd02a6007c0e581e3083616542d885f906f61f9432a41fd8ada1a1c00182ef09d205fc02584c900e2005437e86270b2a017c2d88615047a0d1c3f2418f886601c40bf80150d0e012c37e862729de013425e8003031e3f6c83e8fff22e23e6a0c7c4c900e205fc00a868700961bf431394ef009a12f40c78fdb08b60fca0c7c2cd099200ec2b6868700060bbc0bf801503fe18541a34071831e11e40fe8687071a01c4a3b8423052e52f49eb84ef28961c6c63d438d8846022c14b407180e2063c0fe800305de1a1c2b6803b03fe13240a482cd294a0d1a0c7c18f070301d4219418f83fa01c416695f10992000c177868703e203fc2b685950076017c000838102fe15ec2748017009a1604339925902a6063c0e581d906f50e060008071059a132400186870ada16949318257068d0b3626489f9059a10ca1a3c38d1382113c4fd868905e61a12109c45509d507fe000812705d603d40b8c7110e421902038c1fd04f6000c177868703e203fc2b6803b052e0a6cac1865f297a1624045807107020d1c242847927ae07fca25817124b21c6c333862282e305c428391ff037e084a1c0c30f27110d1e0fe82970cbe52f4ac1868703e203fc2b6803b068e11fc34d93d70b02512c1589259037e141a1a3c65f0ada07f414b8589297a) (ReplayFast.packedGroup 6 0xd2413c42c3852a0b0c19340f781ee0722070c8ad158e038455b40cd81aa1c0c41c850b0199233650b8acd067a2ada465d05507be411a451c73726a2228a464c3e3207d0b0e13382c3064923167ad8b50917b116410948b39b1a12e22f2c5e5249d175672485d4841b131c1064209968608245cd48b19cba40141158fa090c3569c06647fbab6a238a3c9ca3116b20cf45b7405d9b1a12a402e47038c22033230fcb1b16120bcc57e40cd819a187c03a9561254e02b4057903301211aee35e83508c671c0c1a840cd819a187c11f80d483b7460c06740cd8c66076c93180cd150118ce0f082ef03b618cc30f824505fa445496c859500d62bcc5768aeb03ae2b9c35d95048c67187c03a824a8c3f03340ed8a808bb72be44598aea8a370cdc28d45c198b607842e043098f2607ec19441bb83762c2a066c0cd01a9069e58b885b161103e630d92ea819b0784113806900de176c18492910bb6089c0ed80f91706069c066872123fa08a421988bd105503e611385db107201a40f0931f24ca033439086171189033606680f88bb703e43a282270bb61a1c32145e58e321c0a2edc0f90e8a076c808814d27c2562432187210b8a09c207cc06f00d2078411385db01f20c2614c96332c4a4c2405888170b6503e618482270bb64fe40fb806f00d21794091861f01f24c2405885a3010e2e243fd816702f2060c07b93dd05d103e62f285db03ee0c24113932f0a8214dc3dd861f028612fc343920303c201a40378b8303b64cd411381f7015a460c458835701f218ca30fc5e502460c2411385db27f207dc037806903c2187c98480b10b46021c40a461f844e176c0f0806f0bca048c184815303ee4cbc29b85410f7603bc8c194770b65179611385db0d0e480c0f0806910c20c245c181db0446206c2f2858f026e09c4828430983b6176c09a85e5029a4f846eb8069044e187c0f0886104e207dc184863290c34c7cb1b45e5844e4fe40378069044608742a09309102e168a2edc22703b64a442f288390bb61c8430b86190b8a23145c191fd10c20f2441548c583b6053441793e10792191438ad0731c7e3e7a2edc5db27c2053443045db8e2a176c430c5e5034e2e0c94881db118a20ac40d88610451231609b82270bca13a4175856902e1218611388bc8bb71c542ed85e500d2069c93282272c6649d40ed864504e21c448be80c8909f1344353471583b605342f2822703c201a498f926510720f2457645e583b6179439086170c3240440a6882f1b2e4f8432245e5a0221c549af85e48e2b1c5c32145e5829a480c0ed95890c8a1c540a69589026a01bc03481e10a8e1a4425c846b2306008c0e48173109e059c2f28fe48e2b07840ed814d2b12191498f8c9f105d0f2638a886120fe0f24839482b95fa2b8c4158b0891873ca41168f3691833e4c45fd1cd20b505ae0b6816a917b20e4a7788bba08e0f2482448b9866e2c0245bc2f700d522d6514833d16710cbe1978b0691670cf4510476190b62cca0ddd533166905ae0dd898302d61d82455cb1d067a288a42fce7121fa0fb487943758e7a0dd23b9c7190ee518ce319806a909b556c6554271897e09c2421d61906bd206e7218b0d05e22bfa3fdc36b11551fde25f84c310de2a323f4d215109913c6103821f06cf006c1b340ed81da315a14ec22b1fed079e80b90611fee4174040905e83b7035442f81db03ce0b4c304827b053a13c40ed81e705a617243e8939104f64e5caac94772bfa1fec3fb44f183b617e40ed81e705a6182413d84f1053b0a7442144f184f6079c16981db0b9222cca3b90610c520304834872f0fd241741e9881b20b6106c96c906709e218c240dc3d30aee3e4c76b802f0d3a116c3f882370f121ddc3ee81411e7e230c83347e983ce41a413d82d303b6172445994772ab241843e886090c5203042e292030fd20fa483287fb8ff60d1a3f4d06920c23e4c3f4905b08364a5c8338fe511591fa634e88550fd23fdc40d94892c6d22ce60286e124b922c610e82bd0045229e4538631a90a18c452e84f517c922b65668ac709f2285a455c60d068d066e14a819b033a00e490a408f8376023a453cfb71ce608e4881489984fe391a449ceb705063e32448c28904fa3b42447ca2f067628f2442d0271dfa09fc7db487f86da049c01181c901ee0bb243bcf8110ee3b3c13e8eb490ef0a0c1448f8a90e7556432847358e6a4b2a438c3ef1ca5079e0f380d486170c2c9e647d3897e484456a446188c258d42a847958d22164a094c1290f291a1e30d902283cf1f4ca3b806f03b64bd496c827b2ab207843e885a30d0e4cd42f585f903ce54b49af86150c2e55941ae911112ae1e4a3e9c27b03b6079c39787d290d73b9c433cfa704fe4082432cedb20e242647a390391132424a431d44f1d491c5683e907107964242114cf9b1ffe08a482641e784f6076caac8715245e079c34386390c1218dc06a8db510c61c6430a93e1260e1514888471583fa556406a86090e2a49d42db486383b6182431c81fd0f711c5642f871490c30f741e8906e90874a44421485f8bf2076e0ed863e90bb287450982f31429016602c8125078d215601b8579045a116a427c06902ce2136306835a80ab022402a84188f1f009c5fa45c18b464ac228bc78f27ad02062e08081085651a428b4839909a000a40acd950046)) (q (ReplayFast.packedGroup 6 0x284455083390c45072e0aa81130242197c3e4835f09de072c311806a839704840aa811306be0a5407f865f0f92347c2b795ad2742122c3dd86af201a046438e41218f922a040aa81130e82078c0908749241904863de80ff2bf24f6c19581e302ae0484909865f0f921f4c38383c51d0103fe0aa811301fd0636137903281ff1d04488886f065620ac32f87c902aa03fc5488a951526283c5438995115e494427a835513b62a3a07fc91110560554437832b0cbe28543e480ff2486184c08c85b30396246456c8abd143a2b6c4d3860b0e864eb448680930fc206940c64919a7921a949e249119056197c50a87c9254e078c906874915022cbc56c8a1d15b6269c90e8adc90df1f243eb8a808d171a2c563482b8cbe18fa410c125223e58d411147f7878a0444a4b465f8b62197c50a87c9019a4b9c3fb886f14322b5488847f7819a20843e487f70232287a3fbc7f70c6e18e42b4812524221de40d980cd0002057c2f2c5eb0bc91fde2d8865f142a1f2431492e710563f6c5488a950fee406c8548f9f12323b7a415c8210cbe1f244158910923316ec41b491192222a4454a8a8715062a3417984c320a1244608c92989057197c50a92e7232e20840928779105616bc2b688f08cbf197c2d84741942a4a9a32fca150f92033432f8569251a506431c92870b0616141d891a1260e1d0456a89111431197e3e4865f12322b549e28a80923345a406688210f9246ec5058a91152a2a244ca84c71cf1197e50a80cd123204943bc85af0ada05c425d917b2342197a50fd0511c9a3b5482680c52931246641087c9123228665488a95151a26542618e788bcb11642f2482183c6208250ac1b1259926664cc89a68f931f2418549d7916e2d6248cc1190c251f260aa85b1045e161c62d8157036207640f1928d13ae49d4b198171142a1f240778a0b0c8a09c44378115252e016c48c92e6942b16c41178587251a05c462d815703c64a1c2b689d722f62ffc1388b910c2528165028e1a942722dc5754a0b8fae25a41aa4a059dea08e475449d793ae4142500c43d017606824ffcf9b1cae08d482649fba4a641324fac3b10aa127ce36f82ea93cf54041df8e7b0b1a0baa383cac9133a2b1c45687071599277e4f5809314ad19d62b69280825704ac8cb466f91b60f947308e37051a3862295c6750a5619ba4edc48327ad275e72d82351f3d275627b8a04938f271c57b49d3819a27124e3d1b122f612d425b858f2a150f2e1f283cb1ccd04b6437821d29aa087c0969634937f03dc16549bda3e610da305cad908a6269a191c323064a09ac30549bb81c6039485e492f8a9224ba4d9cbbd0b322eea4bbd3f316dd146628a851926b118ae87f862b21f921fe4bb887e8c5718ac87943318d3e0cc24d8c22d220525de00e89770391264e2b28094931f1ba437187228a2706dc289498396621104590497fa12a0f5c83e497d8dca0ec244ac89529a925ee457806a929714dc95648df99ce237a07bc0f301ed107620e843d1ac9146e54f851b1555247e48f894a92f32a2458d85991631136e2b784db0dc618124a9c29712a60a6a4bbc2ed02e652ea4b9cb6910b62d624b8c2af29d525ae035896b154616645b5496b8b3a54524b4cfdb061e1f5a4b3cf9327da416a3f1c603052e0a6c1a4944a8f971f2c3f1493992721a724b1d2ed0682512a4b0c2e70859257e4cb8aad08a62aaa4add1f30e4524de13d8936924b249401a80311d25146e558851b14212566a53942b0c4210c24aac22d2015254e12f835892a35624adf47cb92a21f2c838495187ba25361f190948c6b0cfc19c8b6088c318d4230491f8b3a247c5e4494b923e2aea4a4c8ab16111c8e1b68722928f43d478781851ed525166f893b892873c740c28f709283214c92f86fa926b0fa449a431f863e3d1a49ecf851f4924ee8c18e0e9273473ca644937a5da3f6a49ac3d1210524ce3e8867105a524c680290ad045a3e82497c53b0c09245648a9076925b24b450743f187e229e42ce8a1a915f22bcad890550d3e4162496ca91152e146c5424929a21a38fc7ea4927a3e610f2492ced9005a3d02491cee31f460a2483444e389c6107a48fc59b0b2e2af248ecf931c7e416a48cc08b004524567fc822d1f290abe9fc804f27ee02c41574913a05a204c78649119f3e3b7c1449064921f05ac18c4513835e06521d7c513075d16fe2ab85be921b0ce499e490b83624d52423c295108d042e0ec810a8ecf07043b345ab889e16aa0c7c861031d0ace2b082b2920f4fac92c48ff8a72314a47ec8f91bb51b260e892408afb1b242be45df8bbe000a208c1750821168e1b785a28a4b1d24292415f82be2186430800091f354ec0004367840e0d9a47bc33922e50fd622683f4906f0a3441b48f58d2a5422479c1d92c1923c6aed95c891df411c71f8f9091db3ca479c827f1d250cc62bc83308ffb1ff483248eb916a2c3246dcf9520f20a3476c48d99e523d441468e928587316c1c9835e82df05bc16148d79f2e3e647bc8f9b01023e0a2eac0cd000217521dbc083010e0eda46ac011079920ae559929910562a2245dc8bb209909660078258867b2e2c5ae833d146d049e174954b024d1efe3df81f705c91e2e3c585ae91a70a5c467827891a305cc8c248cf852e0c3c14d460987b2432a066c60901991c0e22c84b88a17) (ReplayFast.packedGroup 6 0x3de034806f27f2087415382a501ee098490c494d929a045c301856f02820534614494d822e1df41778163022e180c13d8141029a0bf454287148ee328a43b88fbf0aae3eea494c1b9087a0152487d07727da3e8a3bec117029a1df2409cf0f1fae204c817489b9136272c2278b869137114422689c88f973e846ee90748e7f0dac162434d8cb2045c290814104f61cfc48a9431069a47349578f9c8e7f09ec49447158e7e1c5239cc02314a61ce23bec11700a2180c3be93a112961abc1e2477d822e1d960a084968e3f1f2c38f473f8e7e01ac34f907b1c7e3e9a39fd0771e9e42d40de903e8e3f42444a69070894b156ca4543c1a74e1c7a155c9612475094608f9436822f045c12882aa869b3ca48e68f408627090494042abab9e045a128c5692bfd064e246837d08ed047e429811e8223044405c80bd0781047e15596370a6e543208bc11709aa064a08bc193261603543018193022e094414885690b52150c29393a1113615a42d485850a8616c4000835906fa12340f282fd0192047c3be4251822e15a40c986032c4248cc13d84a504a103260649306853b004c4e74193822e53c406a8603022e064c3a8856904f616c42d495790a86160c1a683b1053a0a44487873f05de0d641898a6e853b089c13d8abc84a33e4c727829d12cd064e0c985b1022d064e301811714ce09443b288f303264bd23b2c2fd04f6180c113825105220d642468a7723da1d943184a678ad2252c2d44251a5f2089c301827b04a1279e0c4818b1d311e3637186e90f190e5e37186e908b90df6ac78496869b34d448493ed1991045e08b81eb022e481c08b82ff05f62a1c1be829106d20d344fc8a6710a64b04a6a872b25d6279a1a6c117150e0d341a0834f0656175c5b78b6914620e5c5a94a87822e481c5434a9b84723e6a543c1170c06175c4e292f918662da45b78b6b12d628c427c8b7c947328dc4c3845314711f4e3e98c20822f132408b44a58f2625dc0ef933e822f035408b42518f26259a08bca870522094408b8abf0c060bbc54d92c104f64be43c984a495372adc564899d270e2a6a55ecabd12cd2afe13d8a870522089c4b38603157b4be43c941178c062a1c12f829104f625dc48e410f822e043a55dc79312391296a6a84a4952b2bdc8d89436894b3e4c727802909492a3612582fd286d12967c990691c9e129482e46df8dbe291a543c0d5150d088621c843701760882155c8532c6e23f4afd82aa83eb01140fa4a878c060bbc1498a8725ea05b4522d58d14892a1e13d83592b1627e4994863114da29da0cac1b903620652537ca6f06b12a16ad691ed09252a0e3578d4c94f33e6c84a82391cad2386470919a94ef3e849f6907494df1d943188a4494db3e8485682391cb9277e927872513bd28b64b58a2c94d32d8c4e28b5917f62daa516cfb91c7e43ba4b7d4d5043a4bac029843e918b25bc4628a2c94cf26745648453158d29864b58a5f8a8a4512529c0b72551293e029843c8f2b47cc3ca4a4b8e264c92523d5ef06011e561dc8794948b2da45b589c516b2114c8d94a43924212e251fc9c508a62da251dcda712ed28d61d892ba945f06147914a298ee215942ad9112942746c418049df824a12e4319c7110e321c84319411fa2ea0b2408f81508ecf45d43b381509253257c56a892892431c6439087250c652336089926c8477385411d8eb890bb284c5404661843e0d9c36182070036087c10e872b06ce005400b866086670ccc19f8bae849b266c126445b802a060a1f0ca5708922942126c24d07c2573a126c3e10c220932070c8cd01c109361f080cd000218fc2fa85eb10560f8422d83e1049a1ef406686291c66217475f8ed91dc6215475241bb924206ea42ec60b1332024c42e492192422f1c19f8a4a92430cec19c8a7682bb07540ae46278c4e24844ef41cb83962a2250fd1fd02310de655b8acd158e26745448379158128760358b5d05e62d3203fd057208e3e4403f8ed492fb25f49804a1983ca58120e4c50303920b6405b8022933707644cd4a0f9dae41840628e4e8cd71d14335482b8dbe47f21f0c7bd07c247f4347858302be05c21f0c24702320f847c890471c9a52d47fa433d867a113c41549e7837210f2287c0830a1d276e0358b4b05e62d624d4c6e10ce5266e08992cf029d2526077845e8f1f1a842ab878e88db11b44a4437783a60dda335c0cd000219aa4c2c6bd23ad246672486408c4f189c4ee49119522216c543433794460cdc58147018e0222720f9ce571f3642540f990708fbb3a4c0628f4687c3411c1f08e4c88b73dec31487dd08b521be4cd89a3130a26a2415d59513850f861f0904c90372a24548844f13291f768238ff5196e415222dc45b1de91a2e4d6885b13691a163428bb88af3170c345445b9c363bac0158ec10af23bd422d8eea8e0346fc38047d389ee305a28ec4f90a391f2633b86790aa11c0e3bc855101921c0a304c56d250d0f2e1e586091cc9043e0878b548e83186c483471da50e13a2383c9d71545118e2b084630401197ea3981a28c17206c8b5426f8b362cda07fd63b01fd072e4ce8093142d0486b1b89e681ff03fc3e48a8081ff03fc0e5812102aa044c6ef865f12f5072e0aa81130242197c3e4826f052a072c09080ff0dd21b8c2b786770fba04642f785510dbe0d9c8fe426f80d6))) (q (q (ReplayFast.packedGroup 6 0x16c44b58a371ee6061c78f42b988fe51dc2f340db83c21214627867708fe122c06683a905720bec17f94f101b60aea252c2fb09490aee066896b00d63dd48a98fe722b203945b884c30f06208c25294072181036e066848b08fe121433b81e1189e0ea415c94f105fe0bec4b5806b01b6131c5b384f51461036e9158f7322a23f8c0728b710f06036c41184a5217e194c15d94d128f20c0c89984f50836497c7908a20894b387416342b983c203344da813500d201d441c830114260b3c252896b0a8a3dcc8a88fe3217e26ec5b887c305711296180836d019a07ec16d82dd0d5606e48c180b101660f0415e87e30dde180c2f7870b0dc22994169864509491f8e06084230fc6497c49b827112a11aae1b6887e87ef11342cb83f70d5526d699b92a6936306fc07e8a5293132a3c54884f3152d261ea188f950ab641da4b8d5551f45223e00e846b11651cfe10792e08c6b18d444745cf8e7e173a4b7d08d216213648514961946628dc22489868ecf3b6c8428f470ece424a1dbc3b7105523fe84a8f9b046e413247cc5fd00a905be00e816f04f1112e08b9092876f112c3dd42a5876e40ca05fc2a5017d239e80789b11f6d10ee21d8cca894b129487947698ed2001c03343438e660d0a41ac9212a851f463e8883490c323e447f45cd8b9a2582143c089050d05fe0fd817e8d3707e434d47ad80020334473425790c2095a02ec00d00b90c260dc83088ee71c843b9400b8e9a002a303c1f90f591156a0c84548bb307dc2ec444b83f6181a1a1c44b0685058e0b18e7691572ae455a45078a0e22aa449cb35165613dc51347d38fa629d453e84f314e122466909529136a112c58f48859122224c4424967949655320c5c3310316062474a49479c6a38ea42dcae110b62b923e9c7d309f213d460d43238646251a198cf55218a061c77442838662424213ec28304fa3be24b0c2a90dc12246448888484fb0a2413e8eca85073ac47c482831f65256e93e8da2929b30f43f349218e22248221dc0310875247686b90db0d461a948a748d583aa262245ec711228d226e4ba872285eb0bdc17a89d087d70fac42f44a59ed244ec0728fd51e1a12948a243eb87d20fac73a489580262dfa047c543011e22f2393c72700d51df63d784390c420f1232ac89b147e2daa18fcce5211d03de07b805504f61df420d831f028e0534291865513f202349bd4751809e4dea393d0f321ee1a7c87c431f80aa106c3be80f704f616c432a831f261627e411092c112bd0c7e26480550836180c44a835904f603dc2b8877d063e0c0432a81390be200043a889f904421b7c39382bf12b50c7e44a82910c06015420d877d01ee00042b8827b281e4cdcb1d88f30ea20c041ac812311aa0c7c95d926b0e4e0ec218fc9f9063d235611087af2aa247ca18fc31f2122425472b82db07de0cc2423ced71e7e417c83384ed20c51bee8bd86fb12dd1df607b800100aa09ec17788470836180c44a877d0076051c03684c9262a0d649938655113629123bec24b2c3655e42c284370ef9225607b819d0c06132444a870b14710cf619e8792912b1c2c83086511479211e07b805504f6106c238877d899227e432a4471848208fc17e919d151a11c2110d19d29aa08823b3c4ed211d195632a8f468ecb294c8f987ae8e2b53ec0cb4651a1321b648494471886e10e4029956c88c347ac81c434da132395c7cd8fff0aca070a198cf4721323e6c84a83311ffd0c7e643831e8683156c0c395348647279c4f041179cba031477040f78226045c07b85b0854f02ac3d7411780aa132430180f7090e1204509814105de0c0415392c115aa045a153c0550992106c07b81410902121c00082db112a0a9a08bce7910dd03de02a80010ae2045c12284870836180c09e82fd2c761d4424085a92af2150c2c28767063227e407b4319815610f2153c0f713f202ac21c411780aa120402a841b090e050413d824b054e58ec7028545022d0b9e1088b54854f58dc8ce8a94822f396c853907f1f3e39e461640f79cae3e6c83e90932072421476d908f00520114a744055822e53e408b8603028204d40a382a700de0154ad693a10a9e19643284055822e05343be95b5022e2534153805505f60da40a68147026a05043be860304f603dc148837f068225c438a957f058e13749d382e681ef01a4037827b052a48cc91187110e1e4c1c18c82af01ee0874191884727de28b2153c94d022e015417d8369029a04d43be860300020a9c1bf84710ade347c9d0894b08c229ecada834c88e3045c0a6877d2b6a045c4a6814700aa0da417d82a7068211c40a6814104f61c52238d57f11aa0b12153c117129a1df40a68055028e0e1c388930724660bec15395b506332a8c2a29588854f013c10e93b913f2298202ac1170c06253415383190eca01542b78cf706024e843478a4680ab0a4409a81f7055e01542384765822e0c64034806f029a051c0a0877d0c0609ecada884715750c66153856f129a180c18c85f119ee00042b786df8dbe0c0218cc7650632045c1538603123a11c64a58470923b0a4419585d710a629a23b2c117029a1df4ada4319822e051c0a0860304f61d9448e416786da0c0202ac29100d201bc0588d370b46214c0b3831900aa0d644958d9323090a9e15381168ecb28ec3c942a7829a1d92130cfe512cd) (ReplayFast.packedGroup 6 0x2b40a9903302fe07e44214209841a08220fec0d500ea01a4a3b81310026078406684d1026e16c42d1821d084e404406b81fd015a0f049d79161156649bc54442ab92c60a5a0f4c4d503d109be53f8a8b151253cc3ff4261a9be25e4a9e826e83371c445234131802603340988055038d04c6155819b01aa033409894f105f6053400981e126c24a7c3ae894b1a3e1c3c38987d714f631eca3b80d7235a55f437095b5064e4fbc13042ab82620da41bf819b019a48bc8d682ab038f004c213419b826203540a680cd29e201d446f8527026203540a08013029a0334a78807500de24ec8d68cd512d6111c52f413183360a5406a8135028205340f0813106da51dc2d993a7015a004c247830712d9066e00980d5029a05041af9333084d059e999835e8263059c06a40db89ea2c5206cc94d1b61034638c870f09b5004e06681e10026034406c8075033601bc034811311be4c5206cc113141211ba068c0cd01a201d40cd801303c203640f480db021a120406b94fd016607dc2539011089a381456a40db838e036600980d101b6134426a84bf019a01d40cd81e1026207ec06b94fd016202cc1fa85d70c06130406c82bd0a350fd621188cf2b3d04c600980d101b6134426a8137074e033403a819b03c204c420d85f112b21efc89280d728ee07f4058872b0577404406c413181a2036c243847900de0784ac1887281b7033406880750336036c26483a700be0aec098848108d235dc702871107560fdc67388e511c61eb446388e903a20fd2234c2bb021a033406880750336036c264806f03c2035c8c1895716da11a2226c96b088e451215dc0db038f004c32440db8992034400980db09a2121c23c947703c204dc0fe83c101ae02cc05880ad019a01d40cd82bb275e11340e384c1888e23fa226c4470fc90aee0f080d70162033403a819b08464bb44b582bb24722bd4579844d15d9129ea5394e70d2235da068c1e10026034423744a583f207ec4218294893f4f5c4ae446f82ae121c0a7446b916a0cec19c8a7c80272604009446999ce2372009c01302820352191c7c71f4a15547d143119cbe0f6484140138026053406a41c7a9be53cc0e342bba29a453c89f8fd91eda579481841db923e26ca06cc4a71545004e0f08013266e03620e3d12722423d844508fc6833715b40e3416780ea0c02053d41f08dd01067cf903b28263d2a009c0db092201d40378069026a078406680c11072066c14a804106d20bec293830723da25ac03580130a8a11ac8c19185019e01e404380a702ce292c9158739088e05ce191827d1441059e31884c703d9029e8818f751fce45744c98f2280270aec00983108083066c14a807501b6124409a82ef0602059c1678173014e01020b9c07500de0784235911f230646140678173010e047c47a404181b6124414a830700ea07a406680410949066e03a883901b6124403781e1019a066c3688c4f03b60da4292922106221514233846b0a0a4dac8c19477019d0c464b5915b1ee63f8c85f849f02b1076e0cd807501b6124403781350602059c16780a708d211ac88f869503b603b462b85a303ee162c8c28671176605cc1aa41db83c207ec165831103b5029e0f08c4f0da201d441c80db09220334237896b0a8a456c7b98fe3014e42fa252c0cd0985066e03a883901b612440f080cd03360bec29384a508ce481428287d3098218c2282c96b215913060f68013098e562455844a58a4e01d4066854512d6429a0cdc0751072036c248806f026a0bbc0f0830102ce0d6416784c10a6e14fc0f484a508d6066c88f44c181b612441ac82cf00ea20e40f484a508d653f42a381f70a96354a252c491094a03342378041207912969b4830688df07eca54830783c211bc8c69184833723440e440db8916121406d8307094a03342b984850916036c0aa8075038e11fc1cd92c703c2054c0aa807503d204940e081b700de017c33480cd129619ec2e091ff098613040cd8f7f1556147455844c38a8a0aea252c0cd0ae6121424580db02aa01d40e381e9094913060928957057210446ca44a583c2054c091812502aa01d4066811912d6151487241c7abd2177a06dc4850916071c47981c701b6122c0f0806900de545c98a4499944a224a020c1ed0c62225402083af098256ca1fbcd77098638120e3c4850916071c06d85730cf61abc242847f091607a406685730cf6195c2a782ef0cd20e6c4da805f00d201bc04e854503350ae631887d3278e13146088a6b180d066e15d86310fa607b41fb83ae81b7121423f848b03c2313c06d819b00ea23ca0cdd22d29da078406685b10602284c091815100d2066c37782b906da255c2db42b99aa216dc0fc8ce71e42237206dc4850916036c0e3c075266e495a0c0c0e52815036e15c80db03c21214627847f019a16c40c081c71426429424c90ac838f060406681e1090a313c33b847f091612940e382ba89332b5432985990bdd071e2d8896b0a8a3dd48a98fe72182126407281c716e10aee2d8896b22b1060615c80db03c21214627847f09160aec50985450cd203342d8896b00d62e1c5558a3716ba3dcc0c095d6857715cc245847f090a078462782b901b61d2406685050575194e5f38c0f098a30722f7c59b17d114160f089170a8a35dc702812527be130e521869129ce014420585048577)) (q (ReplayFast.packedGroup 6 0x1daa135c26b16c22be41968b5684d71b44574833506762d42119c1112771082621b85cd087104ee38882dd0b9d02e69b688a4810f1cf417b86ac80f306c40df830c80cb17f431b813b00f201941208c8f048a0334000808704d6468405c83fc810f04ec2d28637041218e42b480790d361164032842d0b924ebc370808706c2124203cd63d046604ec03282450b4a089c31b80cd0bf20db41b788f1083601e432f843686db191416982ff07ea0d7a143d3110c8908ce09d82090c7218dc2b480cd000217940c740658bfa01920facaf727720c22032d63d046604ec10486390c6e15a40668001031e17ac22c80650c6616cc25a4065846604ec2d286370cbe37ec11380cd00ca15143ea80798006444473c82d70781019609d818f0c6e08cc2b48639019a000404785a50cbe37ec104839d08b2089c1438079083e000c2a28dfb1cf20194786911b22563a2489d90bb228600940fa4065819a18a45e9910f1f3e396c84384c100c90a1e11993af0276169431b865f1bf618e4104818f085a1164066841f0006091c10880010bc108ce2b4813b041218dc31c80cd000216942e3855108b210b4949413b8bfa04ea0f3c1b1037e054a09dc233041218e431b85f906da04ec27180390a3a0f2209dc0cd06da096417282090bd60a142fc8637000213ec0a08039022604ec819838f0f7a1474afb846d06be013c40b828703cd13ee10485f9046618e431b84e38ea6125a1fac11311e50db6604815f0b0e033400085eb046636a45ff8209050a1c6431c86370ad20db48f883f52c7a09c4064815f0b0e03342fc86390c6e175c56a86f509c62fa45ef8beb0e621e4452b816b25e9138e907851511610fd673c95dd13390dbe73c9111135d0db62f585f9041218e431b86cf09c61e04246406f80de0d7416983f4846758f411942858c721ee2119c5fd019a13ec6d482331cf20e6c2b4859501fe0bbc1b692872bba106c4ce89a11346269c6fd85c30e760a144cf436d819a36a42b480012c660322119c0cd0ad200042f58da901921512104cd470b6e18e40d985e31aa2006c0e0836d06de18dc9468db50ef234ec56a83d1041208ca2dbc6390366178c2fe818f038235443e8951b0c8916ce2c2865f0f821c0a2d6c2410ce9168e2c284ca8b430f949ae45558312040a2a7c5b1250e09322a5c565005208d4101453f8dde1d72292c0010631147600995f48a37013c03b450587aa3a3a27dd28f0bbd0d1e044834689bb1574b1240d781ae1d7a26dc60306a60a6a193d5f1101508ae021822b064d131638a819c89871ed40cb4201805e50cc10044c1805e00a470c44bda8224e04a3a44a593562bb40308a80892b0b4c3858a2088df21dc06d430d8072054a0eac1d522fd094e129830c88d7030431140db833a036c51044698e8a15ac37185e90c6e12f44fa444da3da4f5c9c443fda0664cda1fbd2e12c4d0fd650789ae820f1934071810685033b1c2e8828087af0a44a6943c7852e0a6c13283588783244c7ea43ada08e37747c8433f8e264e6a03bc01300ed0cde83991cd1f3d0a162628681075a0a12199c35105ba1372100c02f04010c9e014943c862327bc0498a5a861350dc5278224860f2c644d78453162d0b96008801700ed0b5681f8e4b04723e3a160c1b9136101068018041214d0aee1dc8834851321e44a3828911310abe71f8fa281b7036c515894281b73d7477d818721f5027e04f80da855711ac5e5833f149909be2b8805481b709bc58b80db144509be58b929516110836289849d0a260e420fec761161907a618883d710e1078688190fb07de39ca0e3c8b9161d069e258858d0cba1a5a098d03502a5035e389871b0de502ce2b093431a2502c662b93d5078d02be1f88a1714b6166452c40ad8dd61b4a053c2070036581493c83fc813f18c444240958c3e069a009c981002501d641f906480d3134409281528027004c0f080cd026201a414a9335037e02b405780b1016640cc945925502a6461426884d5294e027c4ba820d014e0af403a9461275e035c1698095265e15bcad68541131d01d614d85b122c201d43eb8978813f033499a81bf026201a414a80af015a40cc92a81e102a64a2c05984d1294e13ec058801327ee109c06b827b0232027a06bc5b1275e0b4c8b0901104c2243a060c6350bb5025606685b101821dc4035896b013e111c7ec90311e2243dc7b6807b0129027e2d8896b1b8101d67a790771dc642cc84f809f20d101be037833314ba0cd4520406f866e2c72034c1e901aa01d403481310026078406680d7038e4cd40df80ad016601bc0a990330a8e07dc29f95630b5a40443fd406f816602c405681bf00ea01bc034801303c213440a181fd05820834053923b0929083617282e90b1e4ac20fec0cd0b620a4415782ba83f30aac21040d7841a07f406a806f00d204c40f092c71c62035caac870f015a054c819835d03f2151c2a5853f061108360fe836901aa01d4037806900be51dc098801303c2033406084bf09a204dc1a383c10b62168c9d380ad258e38c4388870f0e26083410e8427275e40442d087e504c209ba106c0ad05aa47f48c1936f12560d720fec0d500ea51dc098801303c207f41b681230b66168c9d380ad084e25b420f840f06be048c37686e70bfe129444d41fd83fa0354037806928ee04c40f080d72ab2) (q (ReplayFast.packedGroup 6 0x7720e2ccc9032232742b281c51aba07760ee80c3095a352ca0f84ab1a4d07766a08227107224220e2ccc903223274019801b045a21643d084ad10ea352ca11941f1a4d06462f08d6719921f440c88d5d18de034c69694351a4e19340a28d510d3e07720c8c0d31a5a06440e28245187507166a084871aa231bc00d871703661c94240848b1aee352c2f18d670c9615940ee8b7b0455064606994511a59034e6a082ef01a635740c88839072e17920c8cd410ada006c1038729038a1c5c1238003082206422f2c2ef1a8207040d98839029d17862458d4081a73504069848b0bc1034e2f082ef1a8207040d980d28bc3515c6b345bb80da01cc01140b38b7602ca095c5870255177e52984388bb73b9406290968bb3248445945d18f12040a2e7d60f213117362e68189030e3bfa2e6ca2f2205170632692b28b7b06747158a208b6f16644f645b380ca16c2106c19504190a8e1518f2f004e38f2176cd9b05d91636270867a8abf08844fc4025808a009228dc03b0a35142e00b801100ed13ee01980c328061da43d144c1846a500a256c7a300661e1a00cc0150031128e008888e892f002c335413b8e96468a05fc7210275014e02980be84df17dc13741d783ae004c46a441d8372107224ac27b14150176375897c8033006402e445992663f6a220c5850cbd1046321800b0c810d7626a8fea83f32da45b184470892274a0f5c50f04e907a6af980cd00021d143788677107503e60f48e80811f023c31f9263011e1d34320861723be4e5407c85af0ada07e207cc08f24c61d340f580f923be0f3a1a1c7f129461e947c7904129423b4a0f5c06b1bae2b9c06689ab24c62a0457680a903d62bca08bd55b0c8103e6604874d019a00042b68918811f17f49ca87bd24c60d0c1b482850dce01940a2928d011e0d746e99234811f498c07c939506860da414286e700d615a494380650c2a483c25f874d011e36d42eb832b019a45dc36684112b8a106c96d8dfb022d10465b789c514622bb437e8b668687023c9af40f9811e1ef493182ef0e9a375c06686430b2a4b6c551806b132e2a74acb8aaa811f18dc0f585fd0c2e057c1a18dd724c603e430c861b0e3617e43de93950e9a078c31484411ffe42547cd8411011e215483844118836544484989890fca104422a813900b204cc3b3909112fe19641a64441819a15e21a1cdd724c603e430c86170e421ef41a186152b1258f4417854486871d346eb9263258203e432141cd951207341a1873315122b0490e8791158e4934562443b895a0442218c8c511810cc6b01824e8317062c1988ef3030a3d62208c5c9052220b44d442738bf6002c31b9419251a0a142c386c30d8209ca1ffc80113050f3e49b8420876f12e425b858d07850dae0ec9314854700a40198e2e84d7074431093370f5d07b60f6873b0e7a2ee20f6cbe90e862ef20e8c6210f5e02dc21b83b90b1a0ef42c28591086246742a385430a6e10a426481ed03a209ac0a682a31fb61914ac4836a854705340a081bf036206e4151822706d6191449982d308e61eaa1b5d1111dbe429c8438f9f203600bc7f6880309450a8e0a68141251e1c7c15191112b1256ea151c645126619ec24b426b8c4210dc2c28591086209241354225938a024c51841ed8c4210dc218822503da09ae947841e844b188421b83b90992053421887af016e0ef42c2919d04d60a8c31f8224854717f42a1853700aa4dec17f867b01ed09ae2a086030536142c14b42258caa1c220fac24900ed07b62c8858504910746310854125da1b843d74009805a0e8c3f8878908760024080402580fa009406282a30ec5063e03292ba811f190c30c85bc80df067424a400fa0e20d8c7cd400b80ca12fc2b486370c72175c06680010982002c0078015003a17e40c7873924ca01bc243841b08f207b419581f50002023c3b3811780062f4c33f81d10c62045c84483ff210107461128441089e157c0e8898c844b0894222899109ee42242159080844b298c4fb84f7089507d60b492f483db1d9c385819d12c101be032800b002a0334000801d001e18dc39c818f0bd6169431c81ed08b210440fa88e100de1e9c37b41f5a97a107a0f6c5f90bfa0dac1b4826b06ae34c2037c5692c420edc112400b831e17e427d85fd0c6e18e40f6806f00161bdc1af80c11a6101be2d285fd09f607b42fc85eb0ad218dc31c8065019a000420f85b3113e40cc0a1813f022a05143d3835f01820edc57b81f50422014c2ec83cf2c2a4ebc0bb806e8b6703342f58569000220d21f9d07506c63e820f6c5f909f613042d2856900ca089c0668001090e121423c841b042607b42d983f31e9a4274a0290b08b6718c43b3844f053907b62b485a508360334000806508f2084c2fc84fb098207b42fe85f909f6130431c80cd2126227c1af833d20cd157e35984f30e6913ee2fe86390bf2044c0ce92f5113e1ea2271c6db088a113c5b944c18c724b6a08bc41f0006045a248c19d14410ed62b4871c85471fcc3aa804508560a8c1da43af875e29ca1fec4f913a901d67fb8e4f0086393c835905b00ea157c75e43c18dae415a1cec4b914261c4494f4397838206cca0a438f9f423b8414690ae856f1ae415b89cc86df154410b882a86db038c0c4803528dd0cd62b78469072d07fe2b481fe865b1ca438987210c6e) (ReplayFast.packedGroup 6 0xb4c7ce80e31f1e47b433282fb098a059a03dc3e3005a0e8c3f5886d0fda20f43f887770fce1ecc057807b1fb624f4004825b28820264051859925121332058c39710c600b405680af1262061c0588fdb0cda5042058c863072e24c40c392c10076089c28e80ad015e01ec0169011029a5624a2283e90836235c13f822d28223feca358ffc815f3fbc1168f82815b006c1cb8863005a4b04808814d2b1202b406f811d015e02fc0818cbf0522066c0c183030162528c464891482074b04808814d2b120e5c05680df281a3e8c8599025207d037e7d38955216902fe00d88632582404408e8397028e05047f28185017e0a6c3eb8a21032a4a9498d40bf8162218c1cb8fe5030a02b49609011029a562448a87710a12040c1f191a9216a3e8c49187a110f902c611392c120220534ac48013007614749bd841b288a0234264893503f102be43180ad072e089c9609011029a56240588fe5030a037c05f80ae81bf006c009811d028e050400080fb24420c6c952838b004600ec0ee8a30817f006c09a8147029a0504009839d017e0c6c1c593a2817f006c2e48013023a060c13c82e5058a02fc16582fb0cc6151442480f68163006c9609011023a159c18780af0522060a057c39710c600b405692c120220534ac48323016202bc85a909f27922282057c22d201602bc80040b19f463e9c7ce80af8d3e2fd2056c397015a00cc06f40ad803602c40568fe52582404408e8397028e050405793af10c608340c288a91441059601d851c815f02b414d92c1202202c47d180ad1fca0e5c11381470282218c4ad81850bfa02ba06fc01b02ca02c40568fe5044e4b04808811d029a56240a38141045a069c0c48987038a00ec28e8455288a148c4ad89310e1624d406f41a784f60a2c9d790b2831302b47f28189072d059600d80b1015a3f949609011023a0e5c7bc90070066156c0b28189840a1e8c91e85551261059613d828b275e402205cc8c501720302058c0ad072e24c47f2818910c602c448a89872996058e2e887f081634b041139011028e004c000803b0ae60b9448381650e421c4c32d8387148d02b611392c120220534ac48013034e09b4970825f015a0b94a5d80b10076147449a94448163089c9609011026a08c40b1805101620894180426d8036069c431829104f6404411392c1002604741cb813504620004498826d1a3e478c46983010dbe154c2b9891500120bb40b1426d834e218c1cb8931030e4b04808829104f604d40a381410dd60d24a76944b23ca18f4136867d211509b611380ae834f006c80882272582004c08e8397026a051c0d38cbf04ea127429c8d1f069607a44988863030e28849e483f104a9069e9609011028e04d414192e1034e09b4157822506a90abe0dc92c12022051c0a08196834f006c80882272582047413b830f055e069c388837f148d0abe00d82272582004c808811d04ee0c3c9708147026a0a0c025823100020d1418086df016215cc0b180ac834f006c9609011026a051c408811d27260d442168283029a0504118867b0ae6123c154835f05f602b40d38162855306e40cb4283803620441588672815b4b840568225a582023c808814d0026149c4fc9444815b066c0568227258240441808a470e221c84347923b0c7a0894483803b122a0a0c9e482ae8507089c4b54225a582089c0cd80ad2022291c3908589060204d49ea868f072e037411286070aa615cc5828914844b037400892c1202205040098001044a0dac1aa88610f9102b600d92c12022051c32d830f058e26fc16582fb05ba0aa406e80ad044b0e5c33d83590aa615cc0bd87851229066e11392c120220534ac4813500260b940cd80bf0ace12e426485448337218c9708227258240440a68141044a0a0c148819a8507089c9608013138a0e5c8088135028e55ac5768811191e4dec04983230a122452112c01304be0c5457692f50449066e141863f03350e5e96090110282230c7a7419b802627e4293819b0a410e460f2864686d3023c1804009830e0022104d3b925da082219cc619277228020b7c2950aa209e4363816e86430c1ca8c89b686230f4c21589e51622024c528422b95da2d6419c8a3083d7006c0f541df8c3211046fd40878b3a021a097cfdb212e3b6c7cd9019005e158425e40838b2a573c18880d501060c8411540838b2a573c18880d50106166c96083691cae38dc1e98e53252e58dc1d08af729aa45ec20d812f257e39841c8828d03be0e5c4db436987da2a6a041c5952b9e0da41f683db20fa09841bd93970fca15c420d83d7252e0d2c0c1891b2ad6020c6e7436986d2395c228844f26162b5a1b4c0d506d108ae2ca80d504550c861e983ed1ca638dc19092c1252e106c730828d04c10e5e2278b3086430c841b4c9a50b2e269a190c4511436024c54943119db60fb470c425584c202bc04981cb0b6e0c42115cedb212a3e6c72b80af04c208e404989a5134e165c0e541ddab9e053438f40b984be0c840dc80b8838b15842ad90b283871e8443a811a8383159427d41b3830e040a0c8c5610385006e00d8d671a82070438b81b30e4a01ac2428d5108fe178c25c825481a7091441c401b8322352ca0f801b03ba07146a880d31a5a081c3928369029a092c5234191803633240ee8d5d045a0644a028c9c83bb33240c88c9d0aca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec08e82538dde4be20c4c6eb0dca0622100cfa50e023e5208ec113023a01ec097c485084d049e211925f126e04ba083c17f024d01ee083807b01bf044c0ec8197141206e406f927883cb186c2084107820e4be41a9811300f6004c0ec8001032e53dc11f821106d60ea401f41078026080497c8353020e4c2c0f28423126e05420f2c10725f20d2c089807b044e1b440bd831f244207920a8c321060e113c2288b30820f080497c834b06a6044c03d8013261605ec0838252823b28240ec8151032e06e406f41078dce1bb4390832f020e19544324107844e00043688571083609fc32a81070d6e0472129d2f905ba55e41008013022601ec98586d102f6195417e8106840317e403d80130002556c4c2875e81af125c06b41e59f3640e47a387c72215041e18f909521323e6c7a391ed0aae00cc0839038825f2244097411d8fca42647cd8edb210a1594100407b822601ec08e816d8e8a16c208ec11d09b6117422986f114123f6c0ec838a823b01ec22986ed0dce069c95d807b08a61b9c142407b88a601ec376845d0e8a25ac9e4407b80f605b4229834b09b60764091838b03c901ee08e816d08ba114c1a5930b10d625c4129945724de05348888ad500f623d2129c45d11da21ac1678e2708a60d2c195922d26161b440bd8aa115562a7c9d687d90f9e094c2e082ac823b05b4167845d08a60d2c26d817b00120474955886b12e223b415a8e270b820c2c16d82d4856b1a1c4b5411d88ba05b4004845309b6047438c82df05c601ac0ec8441069607961ae81830de1047626d8453069611740b6800903ca1b440bd82dd03121164504832322da236435f827705d20474713838683cb0b840f2818908b2007498642ada0863cec7c78565018633d43d082b72379094e1a58a9f06560ad491091f51a0e2aa20b6c4db08a6094c38d845d06961b440bd816d06ca09d49558e27002e21ac4b888ed058a155c0838e0882db1174229834b09b648b4985800903b2065c0b694f708bd094e22e84530696136c009930b0c86094c15686bf08b5117e5508aab153e2aa49898a9888b7117422984db1fb6076426142ada616004c26d84530696117432186f104a7175c37382dd055a00243608aab132e2ab454f825315310ab6278858f0446116c156445d89b6004c91689ab26162bcc22e844f15d91176035885d15e62bac3cb8aec88a7136c916845d10ba117426d86f90bae004c916930b15d626ac5408af323f21f7c43d85f915ea114c3178aec88bb136c37c81d90a260b4c95285c906ba09da22ac5f913f10c7e7cd8f47063e4262220d26f12e21a8443395b8839f106c31d41a58afa24820aec2d7019a2412052c1cf0c4e4a6c5df89dd2632057442881a526fd028623680cd0c6211045f589eb14ae2ee458b80930e6e4d2405080a525722f42220c63108da033451884f9163a27c45df80930e864d2405080a525722f5a1f1cbeb13d6295c5dc8b170e6e24340d288f686770cec0b341c78ad6071c2a843a3853628821a3c4b5117a12da0fec1a70b5d02a61f185590745028e0058284812b211427e4085810a0d1a030c60b012a1a2c488885b03fa01840518b5f15f602a458541598daa056221ad337087910b61e28435019d04c60ec8013000206fc02580b70261037e009800100e601b406f430d824a076406f830d24210fc61b08bcc810f074c043425b84b609d206dc27101b50f46377829500350f362c2827087633ea47d684d91f5d0e7675d81871fd10e5e3a3955b18f10e4e726905507b641221c5c35d27250e1e08382d487033d4c3508f4e86e31f94a47837a866b0744a158dfa8037006c19a4361803615fa1a3c01b068d0d7600d850e86a3006c234428580360a12199c01b09b90cbe00d8332854b006c152431b803628d2176c01b0f190b9e00d894880bb006c02e41c980360722068c01b01a10b7600d867085b3006c40a42af80361cb2141c01b0ea509fe00d877e84f3006c346427580361c32136c01b0e55096e00d855c8463006c16c422d8036140a112c01b0a01047600d811c841b006c2704205803612820f8c01b0939079600d845e83b7006c22e41c7803610b20e2c01b0799033e00d80ce834f006c1d8419b80360d82075c01b01d5062600d8350830b006c066800123ae0dc43e4416782ce15ec34241678d0a113cac84147901e288419781c6826b076c48f8ab682071d3420840ad815a0d6206fc01b03b207c205fc1e506b902c61738906815f048c1c940ad803617ec3a286bb0c790206040800b090a58f423f80ad0c8a05c46bb40ad801602bc7ed40818036002c0b880cd000216942b6858d015e121400595f10916089c32d8677015a11bc9e7874d010102be0058171090a11fc0668001084602bc9eb925e815f0ea4211808b297a4bb44598111041102b680f9263279d02663eb870b0921020606691a30a420b5c1c08f4680f7047c88f4009815a002403d8fa3247202048e6891481030024056807b2472089c9609011029a562401d851d0102511400989350c7e58ec183408180f602b414b407b815a002480e9007044e4b04808814d2b1201ec83b803b0a3a420ca2283d10102106c845407b80123e8c05689712399002696080b12022017c0a69589072e02b44318915130e01ec1f180af028e0504498818700124ff43c2827b04fe) (ReplayFast.packedGroup 6 0x6604d80691cba01a404d844b0016108caf88171014e169c2d28227019a0e3c0629265077e55f4b139637002a00642428127099e0a5c16b8812818b0e3c22582271f42424c8408561008a1412053c00b215e026e23c81690016026c09d85db0daa108c053816d004e03340008669130a089c3148151018a14d42948869104646bc26b94bd052e2c7459184451f35031609d809b1dba0314847416d8276026c24387dc82d304ec04d84850b9d04ee2438069090a11e47318e59044e38a471b812f806604ba058c3b31975026e242800b00d2026c73080b100d2026c36a8e62816301a423c809b0016033400089850162395c72c867f23462e3c50384d9014e3952058c0cd0e9604ec98884111cc212142678e630dfe1b544fe8e52813b029c211409b82d2027424284870016089c05886d51ea645b4773809b1f4d02c600580cd000212144c284790b4e0334000841123be06642119107126e26e41c688d2813b0ea42428479090e002c211809d014f1034053409d8e961c4c38787110016033400089850b4e1694058809d02da0dac1fd40b18a6a005400b89ab052e02c4093416988f2121c242800b044e3d44850802702d105b61fe8a0709ea28320b4cf51216e04bc7d2415181861e7c436812f1dba42841468d42825f030c3d1923d0f36208c36291af09ee46d2012c3d50049029e23c800b23461d143a6813b0c3257c40b8848700d2169c2d280cd000212140978853052e3f6c4d580a705fa108c40e840b0896154424c8667033a55fc97a40a7848e029c0ec835f0182283a097c12f27721344088412f8016169c2d295f102e2108c093d2ed174e174c09340698b4e002c2d28243003605c4af88069029204dc14b835d010211e4001842308164b845d3812791a6199a06bc9db1382113c50e4069801605c4121949f00d102b682383631f2101a62ca800b097e091400d80ad01ae0cac93180cd00d601a457589ab06ee2b9a034c06924c6002c00d8243019a049c07992e1079d049e985839706bd035e93180cd01ae1f5c0358aeb135610cc57c95a907824112056d263048a002c056904d1f36425c830828b086502b605980698292050c931806d00e6006c122800b0b4a0334000800300d2186419a840b130a50ac1af892925e901fe207821280af015c2d396210486081c0058227019a0004093812f24862854047811302a205a414d80ad00fe122c24090511c8a127cb1e89850572414a0b4c2430b4e588402b8127025e03344fd89ae82a30334314829725ce26bc584822b15c6494c1b98305298e3e4482b860f106d04be09380570b4e588400585a5019a0004047811313b62bb410a82972066099413483c70aa21eec3a2955d05cd049e02b85a72c42002c066800104f6184c3eb8fdb011e044c24a89db06aa1eec10a818c80af090c00580cd0002015c13d93c50fae19bc2458985021f023c3db40ad819a000457b963700b618640939437021e098c12f89210159049e8d885672375015e2d39621048616940668001142a015c819812715ee58dcab28c8b1069049e09380cd0002015c81981130486023c00581712c7a2ffc138848b130a0f1a093c0cd0002015c8198243001603ec04582971cf226aa07dc00b084502fe462904480af090c2d39621019a000400a805700b602fc07d90510796120425b854481f7033400085a72c42005405f82150486023c50e89c11cf2131c03540f389c607e2059c227001d020600584268037006c005812e803715ac604801b0cf501768e69046803705342b5911d09d212240668001003601749828119008214440c583a280f7158c1d2401180261bbc213848500f6020437586e5065e533c0aa865b00f60b1c040818905c21bac372832f01660b2c00b801103e9020632d807b059600746fa8080816702cc2b986eb0dca076a059c65b00f615cc375804103f639240c482c70d2607ec72480b30c7a06ac2d740b386aa18f493185ae80f701ec15e80b30cb615cc0fd8e49031203ec0798017061e1bac37284850ebe069c0e38825024e1752059c0b3031201ec07d80f3002e0d241878573090a207c0fd842302d23f6c0a884fe82d32484093c40b076d02ce32d94fb00f603ec2f3801d010315cc0fd91f30b96108a03dc65b069215cc37586e503f6108c03d8e49039e069c04085ae80f7196c1648423016653ec093807b08fe179a093c65b0592108c9888349061e15cc37586e503f606243918695081612144fc8ec709fd02ce2b9865b0dd61b940fd80b306ce049a059c349061e15cc37586e50cb607ec0b481a7044a1a4c2c98e4923e600247ed86d12622224476d90971f3602cc80c41698cb615cc0fd81278aa2104c211411d87c2262a03dc65b03f6109c2e5857323e5010603d811300821b940ce404183b2044c972807b0cee094c08e84db245a4c2c0b6812702f64be40c482a925ea007c262816906020b7c98d86950c9e01020bdc16d04a601ec2428ce109a211ec33c81e90226136c009930b02f607c4088894113f245848478f4727fa41c20f8c11303b2136c0fe8a0903e107f6129807b0cf205b40f4811d09b6004c9858fdb04c2054484a412784a601ec33c81e90cee136c009800126161b440bd9513238647cc093416d83fa04740b641fd80f619e408e81fc84a7094c03d427f8dc61ba41a8831a823b)) (q (ReplayFast.packedGroup 6 0x19464f872f2c762e8c08984810bfa106c06084b9021e13ac42f82b903c101fe01e808f028a01940a0807f022617f4060835f07d6418203fc03d011e0514032963b027a05040098aa314f201fc195833d24c225da03fc03d011e051418080652c762a8c00482db0282573464f8013000204f40998545097620cc4818a1301da4a5c2c88853021610b42728dc3114d00f60098001028a58ec0a0803d00aa09bc2458481083603dc2f894f105fe277c041807f1545020e004855f14f101fe4af8ad3038d00f6afc81f101061d740a28141007a0514b1d80130caa41843288b6e807b57e44978013000258ec5d185710902106c01e8113021a1814a69876500fe0b4c1ff849914f2112c8178fd71e1e4eec8a44083828a58ec09e81410026175c089835f29e20dfc8fb82ff03ea257c0538083212907d60048a79025227e20f8c56902fd07a69d88bec815f02bc94041db8b0e05fa0e7c56d02fd073629e91808393150429c817e838f25ac2d89144834f069c0bf417d85360262033c03323c2019a024c04907b205f466e41b793de27c44f589dd248e262a0d7cef31dde3bdc0978ea88357423c84c8f9b025e3d1a0d4cf6b21b244f474591490f1e452a0d2c1870eb5067e15588ea833711ac0354199a4de0eb20c6c569049d062e27794d8830b555c4d6417b93320bd40bd417f8b5e002c2d441578ada56140cf85a8817f177421b4081890e00042b6800306c2102c1cc80810d4e1492057c00b015d02d6181892512d2236c46c916d06860e92025c00b009603fc057c83900ca109a025c17f0e8a1d3438880650c36033400080b504322abc05781570096079c0c240b5801605fc3a6811902fe1d143a6800b0c3602d40c58a152486468499d833303b20d6405f418b8c3603340008589292a0ac491382a503cd02d613d80b50016055c41c9047209a0f74477404b8072012a0abc61b0432033400080af02fe1d143a68065031502d6828817f0e8a1d3438880650016186c066800102ae162450f9495016a02bc1af87fd10b902d630d81570b120334000818d016a40cc0f3418d8c36055c2c480cd00025254057817f04f6002c41c87450e9a4cec46283591f6a4734876415782fe1d143a680650016186c50a91a10b0e316c0ab81d901fe062e50a8185a67636fa0bfc06523bd05ee4d389e305e227620bcc3d909bd05b62c2816082d354fc3df41618996002c98041538d820c74523413b82760c9a0a8c091090e093209dc5f304e64a1c60488fc825304ec8bd8129128104ee09d80410cc104a637d83450252214c09dc21f04da36ec27841298ba61ed418b825a824f04ac00b82ca81f7087c00440ef801618fa062c1ad23d1029e5648acd133a285c0e581cc8137155c11c84fa80eb002c1254071a56e15ac3a283511231018e4a2821c80af17244a78276809703bc5aa4019802600040929211249e054c028825917990036025843e80170064113800b001a41cc1b18f9e801b0064b1e800b019a003430c8074801b006400683f500c6169c2d2809b22f2049c03880192c7a002c066916300ae3d2c76f8e79214a061c1fd409b803258f400580cd00eb03cc84840718016026a031c00b0032026c99b4059863210d2006c019019a0004122800300ea0312005c0190016076408992cf284d002e00687450016169c2d280cd000205c4208955d0419003607d85a5014e018c1df85a7019a000441a857d0786005c00a86af2c6e016400680750032002c9318071297a095c0b882c9097212049258329052e0d6404c4063801a0ea405380750032169cb1e85a5024e077c1e28af70812005c15c800b0e82112c8579005126e3e840318e5c824f03340008835120618742059033266e101a03ac5a50032002c06680012856000c03680730b8a01d439c40c58c32448c296843c814f006400580a702e24c1a053c0192c7a1512006c0192c7a169c2d2801900161514006806d00e60334000883500ea008c209842480eb033400081290946539c38891a2801b151493185a70b4a00640058227001a458c0aa82410352492c06680010d5e20d42da80a71a3e01d4249827b23da1b2c1ac843080eb0d7c0608074814f249406680010c521b441068201091e0d8c2588ff920f239445ff8190813b0d64467835e80af033400086bd001616944c281850cee2092006c00d00ae151404dc0190016089c31490a91f3e4f1472d83370052122c85584632149015e006801900ae002c2d28227019a0004122942b013a42a4801905120fe026c2dc908706c201b401c817f179a40ec3e2909a813b002c066800100da0a9414b864e813718a48548f9f278a31a2040c039072a17640288bcc801b020404e800d002a499405b8406801b0204005809b013a169400580190102029c25c871123460f0c00b800d00ae53bcabe85a7019a00044908773034a0fd412380c5035a066a062c0cd000207240bc8267062a1f5c9c193750932030483340a7836e06bc0df840704610276092800b0032020425b809b89021092040c5a70b4a03340008081106a026c00a841724c9026e2d280cd0002002c00c90330776026c0b895408137119c240896c810300642d380cd000202042e980c8810300640058227019a00047ed8297022604947028483090205843e58985093101a60088cf68033020400c800b0139) (q (ReplayFast.packedGroup 6 0x3e6c2ad9403001e4264008909308fe423c021865b006e0084015909111fe29e4004816505b652040278821290641f4031844d003a150424d841916f213648424043a07200a47a38f9b01c600dc008800f213200ac848847f211e010c0b2907d18da524c5b840439f36008484a80291e8e29e48d540379f36089c01090950ab600a47a3800f2132004423f8109211d00860079099002200a47a38037044e002c0108e57000611fc7cd908f01ca500c2b0813d02ad0086010908f001e426423f80108043017c01b8021048e161c82680291f363d1c07284c10ac207c484b40378052004441c802100560552010c011001e42640148f470056034c7cd82a3006e008433a804300ca40e484b80e30ac20deca1240218022034c72b800f213200dc96a907d008a008401580291e8e3e6c7ff920f0322019c84b827b00ca0bb45d84037805642440148f470022034c72b800f213215cc11382411ffe03b483e80490479008600880d31cae003c84c85730056029c84840119f36003c84c80710ad600dc0148f4720e200d40158011015246a4082924901c6423c81c91ed00420f246cd86a709660bac12180ae804300ac8388011006e01c400790990ad63e6c040935c80233e6c01b80710026000400790990ad600ac01490711e8e091405985332b1640e4008802120c209fc44b40b381da0f22054c7a12026020611380af045101c6015871f005241c47a38f9b00e214cc81c40718052043c7cd9071005642447a38035212a02a43f887a5006e003c84c865b00e2002442c4071847e142ca40403783e600ac84880291e8e395c4789071001e42647cd94b50a663ffc81c8043006e4132021c65b03ee15ac12080712501003e0148f4700563e6c2b2804320e2020400780b311e2037490740b3801e020402190711f3615940148f47005602cc38f800901bb06f4957903907ce423a059c00f044e010c83880291e8e02ccac581bd207209ec009825906e24e5a059c00f044e010c8388f9b00560f242c291cd031e0dea007c043001d0206021800f209a3e6c01590910d46010c83880371cae043c1149495059e51ec3f887cd116e0be2021c02b2122010c04080d3281a4252040c0431f3615940148f47006600ac8488669209a25ec35188390ada14345fa800b048603d40854043805200ac0aa802b212200a47a38f9b1cae010c84a856d0cd202041a680a787b202ca040c02b212200a47a38f9b008642540198587048219d40328081059e0b6c2304081843e2404180404387de026a014c029008600ac8489095281a4262021c48b1f3600a4021802b0e3e4d74838404394f2050447f403787ca4712014d093006e423c7cd802b005241c40218081028223c434e935d1c7e029c11390610b66225a053c7e7104615ac0159091002240e463680b2810300a48388f9b239a0dec0158065008615ac01490711f36029c1b14043805600dc2468029806e423c7cd802b21220374032848b213202043258e57005203dc82685ad1ffe483c021810d20fa0f6492d84de821b16140f840f78aca1a8c9ff854a81bb0374245909881bb3e6c84b8561006e423c36a80dd1112577a06ec7f9006e423c7cd90970daa020472b81ef209a00a42b680dd0c520dec2319621241d037601b908f1f3600ac0408e5703de41342b690910b5a3ffc0bc80b381da41f2040c0131072000c04080838016055a01bcf9b005642448498083212e02cc826848321321a8c36a852b11121fbc01b848120e100de01b889c81673e6c0418483213205042408e570052424c84b86d5005641c4478869d0fe21fb43f587a510ea21b48ee81590566418481c85672031020e7cd802b212215a40328083028212041898e5720e2483c2d04083890200ac83880650ad23e6c053935d0026020a053c227250208a2041c00111e20f2402894ef0732242c1f887ae805700ac23c80b3004d01ee350951e804f009c7a3847d0055009e041802b004e11e40f9402780f600ac0418e57004e029c8d4810501c640e433281fb01ba04347cd802b010611e407b410d8b0a12a4af4855108ee068c20a81de80f7020c72b8027014e46a47cd807b020a038c81c9099005604cc23c9071021a486c907836282673e6c01580831cae41f409990950ada03de83895c501ee4d72099c3db013503de8f6920f05b627fa053c02b014e11ec84c40a79f361fb43d080831cae009c01580c314f2483c3049071269e5234ae2407b88f600ae041802b213212140f9802b213212242428f4702da03da015c08300563e6c03d84871e8e030c1138a790c12483a03dc02b0cd201ec0538f4680f7020c72b8f9b0a9604ca015d08f0f4200ac2438f47212603940418e57004e069476d402b8f461fbc0418e5720e200ac03d413d8836425a099c1452099020e0a68143010612140998839044e11e40d590928267020c24290991f3615940a18f47209a425447d86a10f4221d408d8479211d020e83880830736043e47f800e821b003c47f942d13fd042e63f908e81ef020cae280a70ad641c407b8f9a8023004401040a7814e423a07bd35d044e4a1c90740ed8b0a05fa053d099036a41c2041d071029a3e6c00782290b0e07c41bd91cc80ff0d84819403d828a00f4b1d81330282004c047807f05fa020c0898793138a112c507863106b2370c28b4083811e) (ReplayFast.packedGroup 6 0x1f5c1968639026205ac0a2819504090266977809881734c2c03287d701334ddc17780cd00ab2bac03589ab15e63ddc576403580aa00d4032809880ab186c01a80650c821d1405c800b27724b8495f92d52436459c02a4035817200d204cc7d7013102e630d800b0e9a24040858cbc806b186c00580350fae0b4c051810b0262054a01ac00b001e033401a92d50c124ee48d082d70362463a01ac00b0b2a00d409d814d017216141fb805b09a20f1205cc00f019a4ee4ae282d7135e2c249778507141d0266066800f02e257c442482d680ab1f5c05c88c0804b00943a2939c806b009402a80cb05361f5c04c9383028a120c19b8161006a16141a3828681971d142b586e5034d015695b800b181100d61e68160804b034c02a8025028a17e409b4025806a032c0128134806b032c81f802520ee42b437793a10cb2427c0748137028a3d3c01a813d0fe21e245d28100827b41dca3d8fa2826f00942b7803d1851032e2b780550bf233da02ac02500aa032c29f80251246574209ad0ad20ee41a481f8f4f130e0db204ac0e509b2082c04a4025804a034c20d908b09163d3c771847f09da427a069c16107a2252a012d0ad021a420400780d31cba15bcb10841b116242240128ee08267412482388bb127104c62c181f0824b08ec11b82351c45043e17f8062821715a49434109a6c6210414f410595220424082899482132a44066950f152504162278a8881ef05844a585830b02062206dc35501b60d7a040c08101fd03d632a897281c7023c05340379d6e3c9474f8f17046e00da06dd27f073d008e0118211120d032e1e881fe816704c450a406f80160ce202bc0cb00ad01262a3804880c311c4110405d852601ba02bc2fd06dd012629b8794803705340098143026e02bc059801b0ea2009c1c8901112bd006e05980af00ba004c12c8057029a012400d84bf01b645ec03584d52022029c4af92e1275e110403040db816602bc02e8057003613540a18013029a009c8b0895f1722036a059c4d5015e004c0a680b308364a3c3a88dfb004e40442bc40b389a202bc02e801304b2050c02b814d0092006c25f80b301b657544658111275e49bc03040dba08e416479e8771037a4abc81b91ed209d02ce02e8057023102be26a802700ba004c057894501e502be2d885f90092009c9468585181215a402b8143002609640008149275e02cc056c01301e501760a683b50026000409b8057029a01742f585f513e61d443dd85f92892480c024814304b2052401380ad0a86086c2c893af22c202bc059c92703721ec403740af8af2059ca3280f505ad02b6009815f265e0afc95f80f280bb012402b814d0036050c02e8013008202cc3a880ad00d602bc06d90550b3a095206dc38105ee04d483b90b5215a2e940b191b6815b010403580af015a0fcc1c08187142102ce00980010eb247f202ec013029a02cc808805c81670124afc814d002609640a4932f09aa029c42980bd030615341194057809212fc0a6808f07124f6c60a80130dda2ec438895f904b2029c05991fd265e015c42940b380260e2404780a700be49cc80892e1132e01ac54c8aab1546113c635918703a901260a68149009248343a794a5002619540134049802600040a68049016615c43a885f110560462059c5fd002602cc02e80490756053400989d7023201ac45b945b1386134c2d58b5c816716c4059804922c2275a059c01300bb009c264895e809301240a6827b00ba3e42024c13702860534009841b0bfa4dec23c808d072227e43b7401b89aa00ac00d80b3002600244af80268037033412c80010bd605342b780b3105617f400d848509a203340048027011e15e411993af00920662059c0e30ade013c0a680b301b64e8207ac2f724dd038e301856f009e05349d080b383ee150c059822281bb51c445186810d062e7a06dc04f02861b8c374827506ce1bbc14a856f029a02cc34d806e8167152432d87ba815f56e476a40ab833a05ca054c35700820d52053c9f9001d0206005824e80ff257c969857880e307441e2406381820d7c014404d988a4ada024c8ab00922aca022c04520c900a6014800e8093113c0bd4029809a000c014863f009101361d3804d090e01c2026c03b00c61024014829500fe20e40b2807704ba013402787130c320cfc8f9951b0a42029c97c8080814f43ec4738ad481030ebc15c862a80ff018c14a807100db01b403f4071805205f2031c4230053018c014841b0ae200ec8ce85f1052a07441498d4d0d5e50ac891816f0bbd0046046801124121ebc3be951b23e5018e01485fd20c201262648446805300a423c84870836211a014c4c900520124033814100c500a6024802900cf106c0ab800280531324024841b0ae20a54031848b0c46259c01482a71405018e832800f033a1c2c83390690a2a0fa452b404980ca0124832800f0bd658f4066841b0ae20a540318545057603ca031cc9f033a03346fd80db1246417476b831120bd01260a084810916003c2fc80652c7a106c2eb86230e5e0e142759069009243ec00f87d280930fa45f78be9177a14645f14045a08a1a948344043937a10e432c865b058100de0e180c28057006c2d84021833e11b426381ba801b01440064019824a006425d40118156079a007c0291e8e003c84c801108fe423c0728021212a)))) (q (q (ReplayFast.packedGroup 6 0x1a407e402b805615ac24285b10a9e018607b8024807f161c0bf802304820182011c03f044e008c2b6827b075900fe2d8803f0ad214ec9cc8171024e0682011c073069e00fc2b480230e0e15a429d800b0486276c04494cd24fe2aba044c0131432032a039c5690df100fe2b483490535008e2c381cf00c20234107805d17aa022408f96010a760b1cb1b919d0116189457b8241048607dc039803f004636340aa9279291a03f2039c061048602240469637233a189408f808b017a07dc08a802300e623c2046c08915ee01841208243286e017406a81cd0195022603082432b8901ce09f80ea80c316c402ec5f90e8a190430b81610e8a045a013c2ff0b76053a010ce131c3e38940978e14802b0054013814100ba008403a80cd000207640399314802f172497686e1080d00560138075004200540668001002e16ea02ec0750bfa01d42fc808900ba03041af802100ea002c3148227001e416c8348ed700c200c41ef823f19663fda044c027021e0082013c02700e9021e4628028808700ec2b7848b000202340e8804315060f1203ac0130992032a033d0691c9e416c06c905c8093150c10b804880bb0bfc010c4c90041014e5848b1d26b22c5201eca4914ba4d6452a4021801e014c02e8021029a17e4033803d083617d4abb406d8d122e62033c06d0026019c2bc805d00a60024009841f0ea20082036c06700a617ac2fc805d0026186411084070a3e4d7c00480b70176206c03681b10372004c0008ff280db0d7c169406780ba16c4032814d00410176137801311f217f420d89f912be0884033800880a7132406940418ada03b2013c5fd004317e401380530372010495c8020808310bc02980890836171c036924b037201d4020808f05de004c0008419010e186401f843d00ba1fa402d81dd0012037202ec41b007e02242e38419097e0bbc02e81470306572c04f405d8372186421e860d12060ef43fb805c804f014c0dc8407004e00860298041011e05dc1ad8021085e014c0ba81770306023c020835b00da492c25f80750bae004c04d8379125a170c13e409b811e01040a3835b1061009e0298075004e021e0e48c09014635a4010402780a601b49258075004e004c177808f00ea0104217805302b601b492584bf0372101c04d85c302ce4eac536829d09a2111422780870d022fca04dc09b06f2057431881ed02ce06dc07388f714ad026e23680a107c64bf405291b31491014e04d80cf011e0104029846d06be20c2029c42f019e026c03a801301c2081453c800903ba0e8420d8dfb27560b5c029859d12e1038603a8ba30836002494b80f8819f010403a806d011e0bbc06780dd8026285c55b8acd039624fc562842f01c215e44568ac72572039c25f9336819f010403a808f013601b400980dd097e052c06740dd80264cdc5d1841b001e58f42038578819f062c177918f10de02ae1af8a0e81370104047835f004101fe116842c80eb0184020c1d900da023c02085fd032e1ea40ce40618bf2002c036808f0026026c3a5800f067a02ac03f809b001e1d2c00580132b9e01d4079841b00c102ae04d874b0e260bf400980010ade252c68f8835006a08cc18480748137002c17e85d7011e0bbc009809b0cd20a0c2b7894b0c32559400783bf0156033cb1e80f2819f1e4c00984bf09aa27140b393ab03a61aa438280dc8157573c24280f88137033c2fe80aa80ff01fc8368e4f20d23cfc04d8f92815701b404780c106be3cfc0f2800b0bd6038c0a5813903d602ac07485bd14420fb42e640e985120fb4ae940e387d61c9a067c22700da023c3c985fd06be41b47278f3f03823e4a036c14500ca01b45d1848b109a00f2036c5f900d901fe2fe835e80db17f4047811306be1e4c0098a0f1389019e2ba80be8023023c0084019988a04344de4011801a004c00887490c06149c17f936105f6078ca7880a70252002403f4011801a006447c841b0026149c053815700260bfc17d803d04d6004200cc00d0026149cafc80e905fe0bec053801180fe251407d400d9c8201b400c800d0c32040a006c1e3241a1c441c180190262038c036801100ce553430285c7001a534c429892f03e24f2c0398101124e0b64a159507019d04060f380b7020e566200cc0e300da46b40f1920d0e221c4c00c8101087a06e450a81e7022a0712080d42b24860aba071c10101c617f44a585b112f5040600880e3811e57e2064c013014d01b6009852701c5019e2b8856f0ad217d4009852702010046098801100ce4f2c3008603083e01b4abb401182624f6c03393cb052218042fe8527083600ec008844708364824239848b0215019e2fe813100ce18042fe8c45026204344b280b90be24a8c064870f06fa16ec91481928263063444f874d0661040638f8100821724740354101801e22bc0f489ee81d301940ff40d380261952065c655001d02e600583d1009902667c881331fe901fe03f800e806b03cc007402580420a6c2fe8021819a009403287d7006a00843a291a305ae003a010c0350132009403287d7001600847c9906502e209c496a88be8043019417780cd001e0b5c8d1874d004202e201ad63d004b165401a85f9004a0c9a01ac14b027200d40e481eb05a6002c047814d0132033406084a51c9d02e651081bb08da113c0c24099817201040058c090132) (ReplayFast.packedGroup 6 0x541c4846d019a25b40148085015500be001800f083e089c00f85f9019a00bc20480f2805f00348b086290c6200ba019c46d018e00f40498052805f41d477090ad051e4202001c00f001a106c6fd8003003e033400a824f085e0c2c2bc401f8bea003c00680cd002a002c31c80af003e106c05f9287045e4b6c2bc401f801617d400a854e802f00cc33f400d801a002c01a400d806e043400b801b005e17e40668015008611e424396370242007c719842f089a15e400681a8806f00bc00b8015006e006c2428043ac6e093201bc017004e00d601780152c6e0922017c017006a00ba001c01b044e017c001402f805e005c00d800b006d00d62688af6805f00bc0058060805f043400b8015005e5354126848708360244203402f802e005421d811125c212bc1dc917b05d2184495f82bf02bd005e2fe802f00ca033400a801701fe57d41c28039246e00d4021819b0d5e4e82021c5fd002a005c07f80cd2bea00e42e2816500a200040214035802a03342fe801701fe57d401c81e705ca17140b28035294d010e69e8278806b45e467e403386760b5a00bc01715ee00ca00bc0150086048403285fd0e7e005c01780cd000201248d891bb0ef6199401a85510b8e101c0dc8881059500d600a861908221d140328c9f1cfe0e1406680010ade00d40cd4043805e17f4019859115ee58dca1b8251017a172420392bf0116019464f872f249e033400080150bea057ca9f8475064a16ec9214037802a0922017c0650c2200bc00a80ff02ca00dc03280cd0002327c007871f2c7a023c021800923fa011c12c881b156632fc9374047819a4b842bc404381fe01442c882c329a900de03280150dde25ea017c06500662bdc0178c9f249d00d6059830c806700540328248805f12c42598065019a000400a859100b658dc30c82dd020600bc485830d06bd00be00a85f7005e17b40b4402f802a09241488250805b412482a84e7208d007e03a842f00ea033401a8005083637ec203801f08f201c200fc0150121001620d80cd002a0014032810b01e6079c203400d95622aac2798aa8800b00142428010800b00343778005002a12142fe801f06bd0036002819d0bf2121400a83850bfa018c0404005802a12140068033033a004c242802d0196148c290802f035a1c3c00240338066011c016848501a200449e740338836004c01780430992029a017c485002a0552016c4850026207c0654029931627744f8810913d1008600980ca8007121400140198ada076a003c95306bd00161928359010d000e20d80150042006c24384790032000c002807d000e00bc0148565005a3cf4101879b0fe600cc7b78f6d1eea1364200842b00e23d82019c56504061e743ab87a110ea1e6c3f98d570d4214c4297864b26e2167c20184431ecd00b601080070052121c23c80190836006c0018005005e01f400a80c30f361e8c3d0879d0fe648f443a8757280a06cc2b29153227a43846ab86a10a6214bc9b8859f0886100a014c48708f2006420d801b000600147a98029229613b48a04029890e11e400c841b0036000c002800712de121c7a9802f00fa106c00d800308f20054014915521c6455c0c388fb0f361e8c3f9877510965242014c4871ea601f420d801b00060054014915d21ce23ec3cd87f31046101429892848053121c2768f52800f006424384790836006c0018005000e3fa47a98fe1073a00b40728456800f01f420d801b000611e424380291e663cbc7988f3509b200cc404880510521fd4316800700e23cb4215888c8067121c79984791e621364797841b080210ac0388f2c805301f420d801b000611e400a80331fce3ebc7eb8fdd0d42155c08d88830fe600a40388fc4806700b403e8479083600540c380331f563eb41d8809501ca46bc10588270eda201c04b8449080100ce0c3807d0836006c001847909da3f7c35080330ba22032019c4790836006c0018fdf1fa600a40388fc280530f4c0394005802a001475c8ea91d220b3475b8ebb1d66155c08d864b016100160028f531e3606047934005802a15940148ea11e7a3a7c74d86a10c96136408d88831116208c3d28465000a2162014c565002a06bc0148f230d4200da014c0c30f3a1d5c3d088750f361fcc0198571025e3c2c78c86a11aae14ac29786d10db216fc9b880290c52110c1eb8fed1d99000e0418002803311e4243841b00323c247838eaf1e0a04bc74b40198ae211e4243801b0836005403c801300020164001800b00310166044802f011a016479e8f5f1ec601ec7b240598aca030c3d0887500b244b486991350d42046a02cc12f00b2434488b912900f70f4c03d408d9ea644dc89c8341226102267e58fa91f823f347e88fcf0c961a841e9869880f311e420d807180a2129c26880708043121c71b80211cc6106c23c80791cba38a42768e5880f33a1c716812f1d0901ce2bb842b05420b42010c4871c4211e40104061802a093a02cd1391eca04bc8974057824a2812026c0132bee01e421e402b8ad601840098001004e05fc2d8804d2a8e1614122931100b20322013c4d50056002c00980270852029a013c00f02c211ec015800b0b4612242c38013000215acaa38c450392121405c84bf13f2448c40c8927083a06c40df8057004e01cc0a795c505de03d2039c24501ae0262013c0271866)) (q (ReplayFast.packedGroup 5 0x4003400d811e006c008830b0019004600b80010032109a006c017085e000c03580150066414408c8aab001a00a439d81d70022055400e911f0042012c0028024803b000ca6a858b00b62bdc4e384b100390086740800c8023000c00b80150066414408c8029001a146c008802f29aa56d200ac00301fe00540104033800610bc56a812d0096002200bc01700110086001842f020a003a00bc017085e006c019824d039e010430b843d0075005e00b800900260174047802106bd005e047800900060724000805d002e4b8401b8421081a00d44698a46806f000c1b48013024600240108001039e02749ea402595322a9c55287991555004e004842f000600043eb829b004a0e1442e80128063006c01b402f800200e2016c031005e00b201dc0ad001d00be17b802e807331844a940378016266a011c56b004500d600081708067054450a402180164c2c010400b80164c2c019863e8017002c1b4811303b22824005930b00663024262878b0ada109a019c0010041007608a8b55003a041a009c01300a900c600993aa805f004c0b3402d802615e2014c1230036233200fc0012345006e001842f001e000406680f3084e186401d95f6802b00240668001001620e412c81c9002a013c2c3928700ee05842a9803904f63f6c05a8276802b002c41c80150002108400b801f0c32002c06695f70072003c21780c5009a51542c2807f03c6006a00fc001001620e413d8017003e213c1048280803f00543de800c803705ec455844f0019005e00780cd085e03ca00ac0010c2500460258298801b000c3834009800218fa002c06f0b61000e0778001802a000c032800f0002003430c843d29c602cc6fd85fd0c861d1420d916107f24d7c06685d7081218c401480331dc10006001963d00060054032800f0bfa033400085eb08aa4eac2fa8011115e005c0228069000a1eec0044005801e17d406685fd0006019400a93ab115e11540088017008a01a4006916109160012004c009044e033400785fd0006019400a93ab115e19a422a8011002e059c33f8731001a18a42eb806d05e60dd43ed88870dba1acc35a8bd30d624c9c20d802c8013003c2fa80cd0bfa000c0328015275622bc22a8011002e011403485eb000203fc2bc87bb0012252c93940038bfa007c00184bf005e006c018808f001a45842fc846d085e00d4214835f00cd00d600780cd002a047416b867f0af2059c9b187e110ae1b244f5809300ad00c600a802f0036266a017c02f002a037a016ced5208e00c4016402f803e17d40668001005e1d2c8c781ad006a47fc0784035805e000c20f83f9001a58e42fc801f22c2) (q (ReplayFast.packedGroup 2 0x5c0048003085e5354002803a8003023c00d8017085e000c0008011001a535400f80090032003cae283cf005a23ba006c61b0022004c018800d002e000c00092b5250e009c003802301b50046009803100021d141af895300621d140098003002e5354388801b00020274557812b02320c2c1c98aa2800f) (ReplayFast.packedGroup 1 0x3c26480d30002005c004802b0016023c001836905be004c002861b000e0e7c01f80a8800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33145 : (runProg 6 (evenMask 217) (s33145,get4 s33145 0) p33145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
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
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h76 h82 h88 h90 h100 h102 h104 h106 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R (R Z7314 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z887,(R Z4892 u124 124),Z887,Z887⟩,⟨(R Z1893 u38 38),(R Z5833 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),(R Z6675 u110 110),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3832,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u1 Z213 1)⟩,⟨Z1083,(R (R Z5194 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u106 Z2171 106),(R Z6072 u70 70),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),Z6851,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4302,Z7726,(R (R Z481 u12 12) u42 42)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5352,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z6999 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z684,(R Z4722 u124 124),Z684,Z684⟩,⟨Z1648,(R (R Z5577 u26 26) u90 90),Z1648,Z1648⟩,⟨(R u113 Z2621 113),Z6460,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,(R Z7185 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R (R Z7410 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z966,(R (R Z5074 u26 26) u90 90),Z966,Z966⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z5871 u124 124),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6727 u70 70) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3880,(R (R Z7555 u24 24) u88 88),Z300⟩,⟨(R Z1153 u24 24),(R (R Z5224 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2204,(R (R Z6116 u24 24) u88 88),Z2204,Z2204⟩,⟨Z3086,(R Z6898 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4416 u26 26) u90 90) u124 124),Z7784,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1494,Z5394,Z1494,Z1494⟩,⟨(R (R Z2501 u104 104) u110 110),Z6343,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3257 127),(R Z7029 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4778,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1735 u38 38),(R Z5648 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2670,Z6548,Z2670,Z2670⟩,⟨Z3493,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R (R Z7499 u24 24) u88 88),Z88⟩,⟨Z1005,(R Z5128 u100 100),Z1005,Z1005⟩,⟨Z2035,Z5980,Z2035,Z2035⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6765 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z4034,(R Z7627 u110 110),Z353⟩,⟨Z1277,(R Z5269 u100 100),Z1277,Z1277⟩,⟨Z2247,Z6164,Z2247,Z2247⟩,⟨(R u127 Z3153 127),(R Z6920 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4506 u124 124),(R Z7822 u104 104),(R u76 Z605 76)⟩,⟨Z1528,(R Z5469 u100 100),Z1528,Z1528⟩,⟨(R u113 Z2530 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4813 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),Z5728,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z6591,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,(R Z7257 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z160,Z3773,(R (R (R Z7515 u24 24) u88 88) u104 104),Z160⟩,⟨Z1052,Z5167,Z1052,Z1052⟩,⟨(R Z2104 u42 42),(R Z6031 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4206,(R Z7674 u110 110),(R u1 Z411 1)⟩,⟨Z1382,Z5316,Z1382,Z1382⟩,⟨Z2319,(R Z6215 u82 82),Z2319,Z2319⟩,⟨Z3201,(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z630 15),Z4630,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5541 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3328,Z7142,Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4855,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1831,(R Z5780 u100 100),Z1831,Z1831⟩,⟨(R Z2776 u38 38),Z6628,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3618,(R Z7282 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R (R Z7318 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z922,Z4898,Z922,Z922⟩,⟨(R u102 Z1899 102),Z5854,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2811 63),Z6683,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u65 Z238 65)⟩,⟨Z1093,(R Z5198 u100 100),Z1093,Z1093⟩,⟨(R u106 Z2178 106),(R Z6080 u70 70),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3036 63),(R Z6864 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R (R Z4314 u26 26) u90 90),Z7736,(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1465,(R Z5363 u100 100),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6288,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7015 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z690,Z4757,Z690,Z690⟩,⟨(R Z1657 u88 88),(R (R (R Z5582 u26 26) u90 90) u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),Z6476,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R (R Z7195 u82 82) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,Z7451,(R u1 Z38 1)⟩,⟨Z972,(R Z5086 u124 124),Z972,Z972⟩,⟨Z1977,Z5947,Z1977,Z1977⟩,⟨Z2859,(R (R Z6734 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z3886,(R (R Z7559 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1171,(R (R Z5230 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2217,Z6136,Z2217,Z2217⟩,⟨Z3094,(R (R Z6905 u70 70) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z551 79),(R Z4430 u100 100),(R Z7797 u104 104),(R u79 Z551 79)⟩,⟨Z1499,(R Z5406 u124 124),Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4783,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5662,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6559,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3500,(R Z7230 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R (R Z7503 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5138 u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2039,Z5996,Z2039,Z2039⟩,⟨(R u49 Z2914 49),(R Z6786 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z374 u24 24),Z4126,Z7642,(R Z374 u24 24)⟩,⟨(R Z1285 u90 90),(R Z5274 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2263 u42 42),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3164 127),(R Z6937 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4530,(R (R Z7827 u104 104) u110 110),(R u76 Z609 76)⟩,⟨Z1535,(R (R Z5510 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u113 Z2534 113),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4822 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1819,(R Z5750 u124 124),Z1819,Z1819⟩,⟨(R u113 Z2733 113),Z6600,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,(R Z7263 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3810,(R (R Z7519 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1059,Z5178,Z1059,Z1059⟩,⟨(R u106 Z2112 106),(R Z6042 u70 70),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2965,Z6826,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R Z4246 u124 124),Z7688,(R u1 Z426 1)⟩,⟨Z1390,(R (R Z5328 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2341,(R Z6227 u82 82),Z2341,Z2341⟩,⟨Z3214,(R Z6971 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),Z4646,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,(R Z7153 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z793 79),(R Z4863 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1835,(R (R Z5784 u100 100) u124 124),Z1835,Z1835⟩,⟨Z2781,(R (R Z6638 u104 104) u110 110),Z2781,Z2781⟩,⟨Z3633,(R (R Z7289 u82 82) u110 110),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7389,(R u65 Z21 65)⟩,⟨Z949,(R (R Z5059 u26 26) u90 90),Z949,Z949⟩,⟨(R u102 Z1906 102),Z5859,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2824 63),Z6712,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z258,Z3861,(R (R (R Z7547 u24 24) u88 88) u104 104),Z258⟩,⟨Z1111,Z5204,Z1111,Z1111⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6088 u70 70) u110 110),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u127 Z3061 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4382 u26 26) u90 90) u100 100),Z7766,(R u76 Z496 76)⟩,⟨Z1479,(R Z5374 u100 100),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6312,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7019 u70 70) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,Z4764,Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5598 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6512,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R Z7471 u104 104),(R u1 Z42 1)⟩,⟨Z979,(R (R (R Z5105 u26 26) u90 90) u100 100),Z979,Z979⟩,⟨Z2001,(R Z5962 u82 82),Z2001,Z2001⟩,⟨(R Z2883 u24 24),(R Z6744 u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3986,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R (R Z5234 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2229,(R Z6144 u104 104),Z2229,Z2229⟩,⟨Z3124,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z593 76),Z4458,Z7807,(R u76 Z593 76)⟩,⟨Z1504,Z5412,Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z7047 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4791,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1786,Z5694,Z1786,Z1786⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6574 u104 104),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3510,(R Z7235 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R (R Z7507 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1023,(R Z5149 u100 100),Z1023,Z1023⟩,⟨Z2049,Z6008,Z2049,Z2049⟩,⟨(R u49 Z2930 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4150 u100 100),Z7661,(R (R Z400 u70 70) u88 88)⟩,⟨Z1343,Z5289,Z1343,Z1343⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z6188 u82 82),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3177,(R (R Z6942 u70 70) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z613 76),(R Z4546 u124 124),Z7834,(R u76 Z613 76)⟩,⟨Z1542,(R (R Z5521 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2540 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3316 u124 124),(R (R Z7093 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z762 15),Z4827,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1823,(R Z5764 u100 100),Z1823,Z1823⟩,⟨(R u113 Z2744 113),Z6608,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R Z7271 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z179,Z3816,(R (R (R Z7524 u24 24) u88 88) u104 104),Z179⟩,⟨Z1070,(R Z5185 u124 124),Z1070,Z1070⟩,⟨(R u106 Z2119 106),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6834,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4266,(R Z7698 u104 104),(R u65 Z441 65)⟩,⟨Z1399,(R (R Z5334 u26 26) u90 90),Z1399,Z1399⟩,⟨(R Z2345 u110 110),(R (R Z6238 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3224 u110 110),(R Z6977 u70 70),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4686 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,(R (R Z5561 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z6416,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R Z7163 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4867 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1839,Z5823,Z1839,Z1839⟩,⟨(R u102 Z2789 102),Z6655,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3641,Z7296,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z960,Z5068,Z960,Z960⟩,⟨Z1923,Z5867,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z270 u38 38)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z5208 u26 26) u90 90),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2189,Z6108,Z2189,Z2189⟩,⟨Z3073,(R (R Z6894 u70 70) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z512,(R (R Z4410 u26 26) u90 90),Z7771,Z512⟩,⟨Z1483,(R Z5379 u100 100),Z1483,Z1483⟩,⟨Z2472,(R Z6324 u104 104),Z2472,Z2472⟩,⟨(R u127 Z3253 127),(R Z7024 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4771,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5613 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,Z6536,Z2665,Z2665⟩,⟨Z3467,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z986,(R (R Z5112 u26 26) u90 90),Z986,Z986⟩,⟨(R Z2025 u104 104),Z5970,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2896,(R Z6752 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z343 79),(R Z4010 u100 100),(R Z7571 u104 104),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),Z5264,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2238,Z6152,Z2238,Z2238⟩,⟨(R u63 Z3137 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4490,Z7816,(R u76 Z601 76)⟩,⟨Z1514,(R Z5417 u124 124),Z1514,Z1514⟩,⟨(R u113 Z2526 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4798,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z5713 u100 100),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6582,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7245 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R (R Z7511 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1038,(R Z5154 u100 100),Z1038,Z1038⟩,⟨(R Z2053 u38 38),Z6019,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4174,(R (R Z7669 u104 104) u110 110),(R (R Z404 u88 88) u104 104)⟩,⟨Z1364,(R Z5308 u124 124),Z1364,Z1364⟩,⟨Z2300,(R Z6204 u82 82),Z2300,Z2300⟩,⟨Z3196,(R (R (R Z6949 u24 24) u70 70) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z617 76),(R Z4574 u100 100),(R Z7843 u110 110),(R u76 Z617 76)⟩,⟨(R Z1549 u90 90),(R (R (R Z5532 u26 26) u90 90) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2544 49),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z7114 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4836 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1827,(R Z5774 u100 100),Z1827,Z1827⟩,⟨Z2755,(R Z6616 u110 110),Z2755,Z2755⟩,⟨Z3614,(R (R Z7275 u82 82) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3827,(R (R Z7529 u24 24) u88 88),Z194⟩,⟨Z1075,(R Z5190 u124 124),Z1075,Z1075⟩,⟨(R u106 Z2164 106),(R Z6059 u70 70),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z3008 106),(R Z6841 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4282,(R Z7717 u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1417 u12 12) u26 26),(R (R Z5339 u26 26) u90 90),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2364,Z6256,Z2364,Z2364⟩,⟨(R Z3228 u110 110),(R (R Z6985 u70 70) u104 104),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z669,Z4706,Z669,Z669⟩,⟨(R Z1630 u24 24),(R (R Z5572 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z6443,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4880,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5828,Z1871,Z1871⟩,⟨(R u102 Z2793 102),Z6663,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3649,(R (R Z7310 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R (R Z7315 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),Z4893,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1894 u38 38),Z5834,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),(R Z6676 u110 110),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R (R Z7536 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1084,Z5195,Z1084,Z1084⟩,⟨(R u106 Z2172 106),(R (R Z6074 u70 70) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),Z6853,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z4306 u124 124),(R Z7727 u110 110),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1447,(R Z5353 u100 100),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6276,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7007 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z686,Z4726,Z686,Z686⟩,⟨(R Z1653 u88 88),(R (R (R Z5579 u26 26) u90 90) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2622 113),Z6464,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R Z7437 u104 104),(R u65 Z34 65)⟩,⟨Z967,(R Z5078 u100 100),Z967,Z967⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),Z5874,(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,⟨(R u127 Z2850 127),(R Z6728 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R (R Z7556 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),(R (R (R Z5225 u26 26) u90 90) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨Z3087,(R (R Z6901 u70 70) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4418 u26 26) u90 90),(R Z7787 u110 110),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1495,Z5396,Z1495,Z1495⟩,⟨(R (R Z2502 u104 104) u110 110),Z6344,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3258 127),(R (R Z7031 u70 70) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4780,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1736 u42 42),(R Z5653 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2671,Z6551,Z2671,Z2671⟩,⟨Z3495,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R (R Z7500 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1006,Z5134,Z1006,Z1006⟩,⟨Z2036,Z5984,Z2036,Z2036⟩,⟨(R (R Z2910 u88 88) u104 104),Z6767,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z357,Z4038,Z7638,Z357⟩,⟨Z1280,(R Z5271 u100 100),Z1280,Z1280⟩,⟨Z2248,Z6168,Z2248,Z2248⟩,⟨(R u127 Z3154 127),(R Z6921 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4510,(R (R Z7823 u104 104) u110 110),(R u76 Z606 76)⟩,⟨Z1529,(R (R Z5471 u100 100) u124 124),Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4815 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),Z5738,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),Z6595,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R Z7259 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3774,(R (R Z7516 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1053,Z5168,Z1053,Z1053⟩,⟨(R Z2107 u42 42),(R Z6032 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2956 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4214 u100 100),Z7677,(R u1 Z414 1)⟩,⟨Z1387,(R Z5317 u100 100),Z1387,Z1387⟩,⟨Z2338,(R Z6216 u82 82),Z2338,Z2338⟩,⟨Z3208,(R (R (R Z6956 u24 24) u70 70) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z631 15),Z4634,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R Z7145 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4857 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1832,(R (R Z5781 u100 100) u124 124),Z1832,Z1832⟩,⟨(R Z2777 u38 38),(R Z6630 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3619,(R Z7284 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R (R Z7319 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z940,(R Z4899 u124 124),Z940,Z940⟩,⟨(R u102 Z1900 102),(R Z5855 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2814 63),Z6684,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R (R Z7543 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1094,Z5200,Z1094,Z1094⟩,⟨(R u106 Z2182 106),(R Z6083 u70 70),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3037 63),(R (R Z6865 u104 104) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4370 u26 26) u90 90),Z7738,(R u76 Z486 76)⟩,⟨Z1470,Z5369,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6292,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z7016 u70 70) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,(R Z4758 u100 100),Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5583 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6479 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R Z7197 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,Z7459,(R u1 Z39 1)⟩,⟨Z973,Z5087,Z973,Z973⟩,⟨Z1978,(R Z5956 u70 70),Z1978,Z1978⟩,⟨Z2871,Z6737,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z320 15),Z3907,(R (R Z7560 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R Z5231 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2218,Z6139,Z2218,Z2218⟩,⟨Z3095,(R (R Z6907 u70 70) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z555 79),Z4438,(R Z7798 u104 104),(R u79 Z555 79)⟩,⟨Z1500,Z5408,Z1500,Z1500⟩,⟨(R u49 Z2511 49),(R (R Z6353 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),(R Z7041 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4785 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R Z5664 u100 100),Z1765,Z1765⟩,⟨(R Z2695 u124 124),Z6564,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3503,(R (R Z7231 u82 82) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R (R Z7504 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5144,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2040,Z6000,Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4134 u26 26) u90 90),Z7643,(R Z377 u24 24)⟩,⟨(R Z1286 u90 90),(R (R Z5275 u100 100) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R (R Z6179 u24 24) u82 82) u88 88),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z6939 u70 70) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4534,(R (R Z7829 u104 104) u110 110),(R u76 Z610 76)⟩,⟨Z1536,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2536 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),(R (R Z7090 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z758,(R (R Z4823 u26 26) u90 90),Z758,Z758⟩,⟨Z1820,(R Z5752 u124 124),Z1820,Z1820⟩,⟨(R u113 Z2738 113),(R Z6602 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R (R Z7265 u82 82) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z173,Z3811,(R (R Z7520 u24 24) u88 88),Z173⟩,⟨Z1063,Z5179,Z1063,Z1063⟩,⟨(R u106 Z2113 106),(R Z6043 u70 70),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2966,Z6829,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),Z4250,(R Z7690 u104 104),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z5329 u26 26) u90 90),Z1392,Z1392⟩,⟨(R Z2342 u110 110),(R Z6228 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3216,(R Z6972 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z647 79),Z4678,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R (R Z7154 u104 104) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z794 79),(R Z4864 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1836,(R Z5785 u100 100),Z1836,Z1836⟩,⟨(R u102 Z2782 102),(R (R Z6640 u104 104) u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3635,(R Z7290 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R (R Z7398 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z950,Z5060,Z950,Z950⟩,⟨(R u102 Z1907 102),(R Z5862 u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2826 63),(R Z6713 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z261,Z3862,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z261⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5205,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u106 Z2186 106),(R Z6096 u70 70),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3062 127),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z4390 u26 26) u90 90),Z7767,(R u106 (R u76 Z498 76) 106)⟩,⟨Z1480,(R Z5376 u100 100),Z1480,Z1480⟩,⟨Z2454,Z6314,Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R (R Z7020 u70 70) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,Z4767,Z703,Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6523,Z2645,Z2645⟩,⟨Z3463,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R Z7472 u104 104),(R u1 Z43 1)⟩,⟨Z980,(R (R Z5107 u26 26) u90 90),Z980,Z980⟩,⟨Z2002,(R Z5963 u82 82),Z2002,Z2002⟩,⟨(R Z2884 u24 24),(R Z6748 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3994 u26 26) u90 90),(R (R Z7564 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1181,(R Z5237 u100 100),Z1181,Z1181⟩,⟨Z2230,Z6147,Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R (R Z6911 u70 70) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4470,Z7809,(R u76 Z594 76)⟩,⟨Z1508,(R Z5413 u124 124),Z1508,Z1508⟩,⟨(R u49 Z2520 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3266 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4793,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,Z5704,Z1787,Z1787⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6576 u104 104),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3517,(R (R Z7241 u82 82) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R (R (R Z7508 u24 24) u88 88) u110 110),(R u65 Z126 65)⟩,⟨Z1025,(R Z5151 u100 100),Z1025,Z1025⟩,⟨Z2050,Z6011,Z2050,Z2050⟩,⟨(R u49 Z2932 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4158,(R Z7663 u110 110),(R (R Z401 u70 70) u104 104)⟩,⟨Z1355,Z5299,Z1355,Z1355⟩,⟨(R u76 Z2275 76),(R Z6196 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3185,(R (R (R Z6946 u24 24) u70 70) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u76 Z614 76),Z4550,(R Z7837 u110 110),(R u76 Z614 76)⟩,⟨Z1546,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1546,Z1546⟩,⟨Z2541,(R (R Z6383 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3317,(R (R Z7094 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),(R Z4828 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1824,(R Z5765 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2745 113),Z6611,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3594,(R (R Z7272 u82 82) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3817,(R (R Z7526 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1071,Z5187,Z1071,Z1071⟩,⟨Z2121,(R (R (R Z6048 u24 24) u70 70) u88 88),Z2121,Z2121⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6835 u110 110),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4270,(R Z7713 u104 104),(R u65 Z446 65)⟩,⟨Z1401,(R (R Z5336 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2351,(R (R Z6240 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3225,(R (R Z6978 u70 70) u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z658 79),Z4694,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),(R (R Z5562 u26 26) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),Z6428,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3376,Z7164,Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4877,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1842,Z5824,Z1842,Z1842⟩,⟨Z2790,Z6656,Z2790,Z2790⟩,⟨Z3642,(R (R Z7307 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R (R Z7406 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z961,Z5070,Z961,Z961⟩,⟨(R u102 Z1956 102),(R Z5868 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2841 127),(R Z6719 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3874,(R (R Z7552 u24 24) u88 88),(R Z271 u38 38)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5212 u100 100),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2191,Z6112,Z2191,Z2191⟩,⟨Z3079,(R Z6895 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4413 u26 26) u90 90) u124 124),(R Z7777 u104 104),(R u15 Z525 15)⟩,⟨Z1490,(R (R Z5380 u100 100) u124 124),Z1490,Z1490⟩,⟨Z2477,Z6328,Z2477,Z2477⟩,⟨(R u127 Z3254 127),(R Z7026 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4773,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1712,(R (R Z5615 u100 100) u124 124),Z1712,Z1712⟩,⟨Z2666,Z6539,Z2666,Z2666⟩,⟨Z3488,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3727,(R (R Z7496 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z990,(R (R (R Z5113 u26 26) u90 90) u124 124),Z990,Z990⟩,⟨(R Z2027 u104 104),(R (R Z5974 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2906 u104 104),(R Z6753 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z4018,(R Z7613 u104 104),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),Z5265,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2240,(R Z6156 u110 110),Z2240,Z2240⟩,⟨(R u63 Z3140 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4494,(R Z7818 u104 104),(R u76 Z602 76)⟩,⟨Z1515,(R (R (R Z5429 u26 26) u90 90) u124 124),Z1515,Z1515⟩,⟨(R u113 Z2527 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4803 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,(R Z5714 u100 100),Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z6583,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z7254 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R (R Z7512 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1046,(R (R Z5155 u100 100) u124 124),Z1046,Z1046⟩,⟨Z2083,Z6023,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4186,(R Z7670 u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1369,(R Z5310 u124 124),Z1369,Z1369⟩,⟨Z2303,(R (R Z6208 u82 82) u104 104),Z2303,Z2303⟩,⟨Z3197,(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z618,(R Z4578 u100 100),Z7847,Z618⟩,⟨Z1550,(R (R Z5537 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u49 Z2545 49),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z7121 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z786 79),(R Z4839 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,(R Z5775 u100 100),Z1828,Z1828⟩,⟨Z2764,Z6619,Z2764,Z2764⟩,⟨Z3615,(R (R Z7276 u82 82) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,(R (R Z7530 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1076,Z5191,Z1076,Z1076⟩,⟨(R u106 Z2165 106),(R Z6067 u70 70),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6843,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4290,(R Z7723 u110 110),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),Z5341,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6260,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3229 u110 110),(R Z6987 u70 70),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z671,Z4710,Z671,Z671⟩,⟨(R Z1631 u24 24),(R (R Z5573 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2608 49),Z6444,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3393,(R Z7176 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4881 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5830 u124 124),Z1885,Z1885⟩,⟨Z2794,Z6667,Z2794,Z2794⟩,⟨Z3651,(R (R Z7311 u24 24) u88 88),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u1 Z5 1)⟩,⟨(R Z889 u26 26),Z4894,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1896 u38 38),(R Z5835 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2801,Z6679,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z233 65),Z3845,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z1085,Z5196,Z1085,Z1085⟩,⟨(R u106 Z2176 106),(R (R Z6076 u70 70) u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3030 63),Z6857,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R Z4308 u124 124),Z7731,(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1452,(R Z5361 u124 124),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6280 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7010 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,Z4751,Z688,Z688⟩,⟨(R Z1654 u88 88),(R (R Z5580 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2623 113),(R Z6468 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R Z7192 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,Z7439,(R u1 Z36 1)⟩,⟨Z969,Z5083,Z969,Z969⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5882,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u127 Z2852 127),(R Z6730 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u15 Z309 15)⟩,⟨Z1167,(R (R Z5227 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2212,Z6124,Z2212,Z2212⟩,⟨Z3091,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4422,Z7788,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1496,Z5404,Z1496,Z1496⟩,⟨(R (R Z2504 u104 104) u110 110),Z6348,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3259 127),(R (R Z7033 u70 70) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4781,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5659,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2680,Z6552,Z2680,Z2680⟩,⟨Z3496,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,(R (R Z7501 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1016,(R Z5136 u124 124),Z1016,Z1016⟩,⟨Z2037,Z5991,Z2037,Z2037⟩,⟨(R (R Z2911 u88 88) u104 104),Z6776,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z366,Z4046,(R Z7639 u110 110),Z366⟩,⟨(R Z1282 u90 90),(R Z5272 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,(R Z6172 u82 82),Z2250,Z2250⟩,⟨(R u127 Z3162 127),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4514 u100 100),(R Z7824 u104 104),(R u76 Z607 76)⟩,⟨Z1530,Z5484,Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R Z5748 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),Z6596,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3555,(R (R Z7261 u82 82) u110 110),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z164,Z3794,(R (R Z7517 u24 24) u88 88),Z164⟩,⟨Z1057,Z5169,Z1057,Z1057⟩,⟨(R Z2108 u42 42),(R (R Z6036 u70 70) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2958 113),Z6819,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4238,Z7679,(R u1 Z415 1)⟩,⟨Z1388,Z5323,Z1388,Z1388⟩,⟨Z2339,(R (R Z6220 u82 82) u110 110),Z2339,Z2339⟩,⟨Z3210,(R (R (R Z6957 u24 24) u70 70) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z634 15),Z4636,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,Z7149,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4860 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1833,(R Z5782 u100 100),Z1833,Z1833⟩,⟨(R Z2778 u38 38),(R Z6632 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3620,(R Z7285 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z7340,(R u65 Z19 65)⟩,⟨Z941,Z4900,Z941,Z941⟩,⟨(R u102 Z1901 102),Z5856,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2815 63),Z6688,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z244 u70 70),Z3854,(R (R Z7545 u24 24) u88 88),(R Z244 u70 70)⟩,⟨Z1095,Z5202,Z1095,Z1095⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6084 u70 70),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u127 Z3056 127),(R Z6866 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R (R Z4374 u26 26) u90 90),(R Z7749 u104 104),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1471,(R Z5371 u124 124),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6294 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7017 u70 70) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,Z4760,Z692,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5584 u26 26) u90 90) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6488,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,(R (R Z7198 u82 82) u110 110),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R Z7469 u104 104),(R u1 Z40 1)⟩,⟨Z974,(R (R Z5103 u26 26) u90 90),Z974,Z974⟩,⟨Z1990,Z5959,Z1990,Z1990⟩,⟨(R Z2881 u24 24),Z6740,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3978,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R (R Z5232 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2223,Z6140,Z2223,Z2223⟩,⟨Z3096,(R (R Z6908 u70 70) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z556 79),Z4446,(R Z7804 u110 110),(R u79 Z556 79)⟩,⟨Z1502,Z5409,Z1502,Z1502⟩,⟨(R u49 Z2514 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z7044 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4788,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,(R Z5668 u100 100),Z1770,Z1770⟩,⟨(R Z2696 u100 100),Z6568,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3505,(R Z7232 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u65 Z116 65)⟩,⟨(R Z1021 u88 88),(R Z5146 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2047,(R Z6004 u104 104),Z2047,Z2047⟩,⟨(R u49 Z2921 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z378 u24 24),Z4142,Z7649,(R Z378 u24 24)⟩,⟨Z1287,(R Z5276 u100 100),Z1287,Z1287⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u127 Z3166 127),(R Z6940 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4538,(R Z7830 u104 104),(R u76 Z611 76)⟩,⟨Z1540,(R (R Z5517 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u113 Z2537 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,(R Z5762 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2739 113),(R Z6604 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3587,(R Z7266 u82 82),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3813,(R (R Z7521 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1064,Z5182,Z1064,Z1064⟩,⟨(R u106 Z2115 106),(R Z6044 u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2986 u42 42),Z6830,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4258 u26 26) u90 90),Z7692,(R u65 Z437 65)⟩,⟨Z1393,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1393,Z1393⟩,⟨(R Z2343 u110 110),(R Z6232 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3218,(R (R Z6975 u70 70) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z648 79),Z4680,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6404,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R Z7155 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z811,(R Z4865 u100 100),Z811,Z811⟩,⟨Z1837,(R (R Z5786 u100 100) u124 124),Z1837,Z1837⟩,⟨Z2783,(R Z6648 u104 104),Z2783,Z2783⟩,⟨Z3637,(R Z7291 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R (R Z7399 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z951,Z5062,Z951,Z951⟩,⟨Z1911,Z5863,Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R (R Z6714 u70 70) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z268,Z3864,(R (R (R Z7549 u24 24) u88 88) u104 104),Z268⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5206 u124 124),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6100 u70 70),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3063 127),(R Z6889 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R Z4402 u26 26) u90 90),Z7768,(R u106 (R u76 Z500 76) 106)⟩,⟨Z1481,(R Z5377 u100 100),Z1481,Z1481⟩,⟨Z2465,Z6316,Z2465,Z2465⟩,⟨(R u127 Z3251 127),(R (R Z7021 u70 70) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4768,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5609 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6527,Z2647,Z2647⟩,⟨Z3464,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7481,(R u1 Z44 1)⟩,⟨Z984,(R (R Z5110 u26 26) u90 90),Z984,Z984⟩,⟨Z2016,(R Z5964 u82 82),Z2016,Z2016⟩,⟨(R Z2885 u24 24),(R Z6749 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R (R Z7565 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1235,Z5243,Z1235,Z1235⟩,⟨Z2236,Z6148,Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R (R Z6912 u70 70) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4474 u100 100),(R Z7812 u110 110),(R u76 Z599 76)⟩,⟨Z1509,Z5414,Z1509,Z1509⟩,⟨(R u49 Z2524 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7050 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4795,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,(R Z5709 u100 100),Z1788,Z1788⟩,⟨Z2700,Z6579,Z2700,Z2700⟩,⟨Z3524,(R Z7243 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R (R Z7509 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1026,(R Z5152 u100 100),Z1026,Z1026⟩,⟨(R Z2051 u38 38),Z6012,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2940 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4166,(R Z7667 u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1356,(R Z5301 u124 124),Z1356,Z1356⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6199 u82 82),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3194,(R (R (R Z6947 u24 24) u70 70) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z615 76),(R Z4558 u100 100),(R Z7839 u110 110),(R u76 Z615 76)⟩,⟨(R Z1547 u90 90),(R (R (R Z5530 u26 26) u90 90) u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2542 49),(R (R Z6384 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z7107,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),Z4830,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1825,(R (R Z5766 u100 100) u124 124),Z1825,Z1825⟩,⟨Z2750,Z6612,Z2750,Z2750⟩,⟨Z3595,(R (R Z7273 u82 82) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3823,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u76 Z184 76)⟩,⟨Z1072,(R Z5188 u124 124),Z1072,Z1072⟩,⟨Z2125,(R Z6052 u70 70),Z2125,Z2125⟩,⟨(R (R Z2991 u26 26) u42 42),Z6836,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4274 u100 100),(R (R Z7714 u104 104) u110 110),(R u65 Z447 65)⟩,⟨Z1403,(R (R Z5337 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2352,Z6244,Z2352,Z2352⟩,⟨(R Z3226 u110 110),(R Z6979 u70 70),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4696,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R (R Z5563 u26 26) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6432,Z2594,Z2594⟩,⟨Z3378,(R Z7167 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4878,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1843,Z5825,Z1843,Z1843⟩,⟨(R u102 Z2791 102),(R Z6659 u110 110),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3644,(R (R Z7308 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R (R Z7408 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z964,(R Z5071 u124 124),Z964,Z964⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5869 u124 124),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 Z2846 127),(R Z6720 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3875,(R (R (R Z7553 u24 24) u88 88) u110 110),(R Z272 u38 38)⟩,⟨Z1129,(R (R Z5222 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2197,(R (R Z6114 u24 24) u88 88),Z2197,Z2197⟩,⟨Z3082,(R Z6896 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4414 u26 26) u90 90) u124 124),(R Z7779 u104 104),(R u15 Z531 15)⟩,⟨Z1491,(R Z5381 u100 100),Z1491,Z1491⟩,⟨Z2478,Z6332,Z2478,Z2478⟩,⟨(R u127 Z3255 127),(R (R Z7027 u70 70) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4774 u100 100),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5628,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2667,Z6540,Z2667,Z2667⟩,⟨Z3489,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u65 Z70 65)⟩,⟨(R Z995 u24 24),(R (R Z5114 u26 26) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z5975 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2907 u88 88),(R (R Z6757 u82 82) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),Z4026,Z7618,(R u79 Z346 79)⟩,⟨Z1273,(R Z5266 u124 124),Z1273,Z1273⟩,⟨Z2241,Z6159,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6917 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4498,(R (R Z7819 u104 104) u110 110),(R u76 Z603 76)⟩,⟨Z1516,(R Z5465 u100 100),Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4805,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1810,(R (R Z5715 u100 100) u124 124),Z1810,Z1810⟩,⟨(R u49 Z2712 49),Z6584,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3540,(R Z7255 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R (R Z7513 u24 24) u88 88),Z139⟩,⟨Z1048,(R Z5156 u100 100),Z1048,Z1048⟩,⟨Z2095,Z6024,Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4190,(R Z7671 u104 104),Z406⟩,⟨Z1371,(R Z5312 u124 124),Z1371,Z1371⟩,⟨Z2304,(R Z6211 u82 82),Z2304,Z2304⟩,⟨Z3199,(R (R (R Z6953 u24 24) u70 70) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4582 u100 100) u124 124),(R Z7850 u110 110),(R u15 Z621 15)⟩,⟨(R Z1551 u90 90),(R (R Z5538 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7123,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),(R Z4849 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1829,(R Z5778 u100 100),Z1829,Z1829⟩,⟨Z2768,Z6623,Z2768,Z2768⟩,⟨Z3616,(R (R Z7279 u82 82) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1081,(R Z5192 u124 124),Z1081,Z1081⟩,⟨(R u106 Z2166 106),(R Z6068 u70 70),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3018,Z6845,Z3018,Z3018⟩⟩,⟨⟨Z455,Z4294,Z7724,Z455⟩,⟨(R u76 Z1428 76),(R Z5342 u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6264,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z6988 u70 70) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z678,(R Z4714 u124 124),Z678,Z678⟩,⟨Z1644,(R (R (R Z5575 u26 26) u90 90) u124 124),Z1644,Z1644⟩,⟨(R u49 Z2609 49),Z6448,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3395,(R Z7177 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z885 u26 26),Z4882,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1886,Z5831,Z1886,Z1886⟩,⟨(R u102 Z2795 102),Z6668,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3652,(R (R Z7312 u24 24) u88 88),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R (R Z7317 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z917,Z4897,Z917,Z917⟩,⟨Z1897,Z5853,Z1897,Z1897⟩,⟨Z2806,Z6680,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R (R Z7541 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1086,Z5197,Z1086,Z1086⟩,⟨(R u106 Z2177 106),(R Z6079 u70 70),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3031 63),(R Z6859 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4310,(R Z7734 u104 104),(R (R Z484 u26 26) u42 42)⟩,⟨Z1464,Z5362,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6284,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7012 u70 70) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,(R (R Z4754 u26 26) u90 90),Z689,Z689⟩,⟨(R Z1656 u88 88),(R (R Z5581 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2624 113),Z6472,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,(R Z7193 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R Z7440 u110 110),(R u1 Z37 1)⟩,⟨Z970,Z5084,Z970,Z970⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),Z5943,(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,⟨Z2855,(R Z6731 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R (R Z7558 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1168,(R (R Z5229 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2214,Z6132,Z2214,Z2214⟩,⟨Z3093,(R (R Z6904 u70 70) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z550 79),Z4426,Z7795,(R u79 Z550 79)⟩,⟨Z1497,Z5405,Z1497,Z1497⟩,⟨(R Z2505 u104 104),(R (R Z6350 u24 24) u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3260 127),(R Z7035 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4782 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5661 u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2686,(R Z6555 u110 110),Z2686,Z2686⟩,⟨Z3498,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,(R (R Z7502 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5137,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2038,Z5992,Z2038,Z2038⟩,⟨Z2912,Z6782,Z2912,Z2912⟩⟩,⟨⟨Z368,Z4122,Z7640,Z368⟩,⟨(R Z1283 u90 90),(R Z5273 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2259,(R Z6176 u82 82),Z2259,Z2259⟩,⟨(R u127 Z3163 127),(R Z6936 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4522,(R Z7826 u104 104),(R u76 Z608 76)⟩,⟨Z1534,Z5495,Z1534,Z1534⟩,⟨(R u113 Z2533 113),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4818 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z5749,Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6598,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,(R Z7262 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3797,(R (R (R Z7518 u24 24) u88 88) u110 110),(R Z165 u12 12)⟩,⟨Z1058,Z5171,Z1058,Z1058⟩,⟨(R u106 Z2110 106),(R Z6040 u70 70),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2961,Z6820,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z423 1),Z4242,(R Z7684 u110 110),(R u1 Z423 1)⟩,⟨Z1389,(R (R Z5327 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2340,(R Z6223 u82 82),Z2340,Z2340⟩,⟨Z3212,(R (R (R Z6958 u24 24) u70 70) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z645 79),Z4638,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3355,(R Z7152 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z792 79),(R Z4862 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1834,(R Z5783 u100 100),Z1834,Z1834⟩,⟨(R Z2779 u38 38),(R Z6636 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3632,(R (R Z7287 u82 82) u110 110),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7349 u110 110),(R u65 Z20 65)⟩,⟨Z948,Z5057,Z948,Z948⟩,⟨(R u102 Z1905 102),Z5857,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2821 63),(R Z6696 u110 110),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z250,Z3860,(R (R (R Z7546 u24 24) u88 88) u104 104),Z250⟩,⟨Z1096,Z5203,Z1096,Z1096⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6087 u70 70) u110 110),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u127 Z3057 127),Z6875,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4378 u26 26) u90 90),(R Z7751 u104 104),(R u106 Z492 106)⟩,⟨Z1478,Z5372,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6296 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z7018 u70 70) u104 104) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,Z4763,Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5586 u26 26) u90 90) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6492,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R (R Z7470 u104 104) u110 110),(R u1 Z41 1)⟩,⟨Z978,(R (R Z5104 u26 26) u90 90),Z978,Z978⟩,⟨Z1998,Z5960,Z1998,Z1998⟩,⟨(R Z2882 u24 24),(R Z6741 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3982,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R (R (R Z5233 u26 26) u90 90) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2224,(R Z6142 u104 104),Z2224,Z2224⟩,⟨Z3097,(R (R Z6909 u70 70) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z557 79),Z4454,Z7805,(R u79 Z557 79)⟩,⟨Z1503,Z5411,Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R (R Z7046 u82 82) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R Z4789 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R Z5671 u100 100),Z1783,Z1783⟩,⟨(R (R Z2697 u100 100) u124 124),Z6572,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3506,(R (R Z7234 u82 82) u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R (R Z7506 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5147,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2048,Z6007,Z2048,Z2048⟩,⟨(R u49 Z2927 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z379 u24 24),Z4146,(R Z7660 u104 104),(R Z379 u24 24)⟩,⟨Z1341,Z5288,Z1341,Z1341⟩,⟨(R u106 Z2269 106),(R Z6184 u82 82),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3175,(R Z6941 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z612 76),Z4542,(R Z7831 u104 104),(R u76 Z612 76)⟩,⟨Z1541,(R (R (R Z5519 u26 26) u90 90) u124 124),Z1541,Z1541⟩,⟨(R u113 Z2538 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4825 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,(R Z5763 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2743 113),Z6607,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R Z7269 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3814,(R (R Z7522 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1069,Z5184,Z1069,Z1069⟩,⟨(R u106 Z2116 106),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6832 u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4262,Z7694,(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5332 u26 26) u90 90),Z1394,Z1394⟩,⟨(R Z2344 u110 110),Z6236,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3221,(R Z6976 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z656 79),Z4682,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6412,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3373,Z7160,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4866 u100 100) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1838,(R (R Z5788 u100 100) u124 124),Z1838,Z1838⟩,⟨(R u102 Z2787 102),(R Z6652 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3639,(R (R Z7293 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R (R Z7400 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z952,(R Z5063 u100 100),Z952,Z952⟩,⟨Z1913,(R Z5864 u124 124),Z1913,Z1913⟩,⟨(R u127 Z2837 127),(R Z6716 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3866,(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z269 u38 38)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z5207,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6104 u82 82),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3068 u124 124),(R Z6893 u70 70),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4406 u26 26) u90 90),Z7770,(R u106 Z503 106)⟩,⟨Z1482,(R Z5378 u100 100),Z1482,Z1482⟩,⟨Z2470,(R Z6322 u104 104),Z2470,Z2470⟩,⟨(R u127 Z3252 127),(R (R Z7023 u70 70) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4770 u26 26) u90 90),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5611 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,Z6535,Z2664,Z2664⟩,⟨Z3465,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,(R (R Z7489 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z985,(R (R Z5111 u26 26) u90 90),Z985,Z985⟩,⟨(R Z2024 u104 104),Z5968,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2886,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R (R Z7566 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1254,(R Z5258 u100 100),Z1254,Z1254⟩,⟨Z2237,Z6151,Z2237,Z2237⟩,⟨(R u63 Z3136 63),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4482,(R Z7814 u110 110),(R u76 Z600 76)⟩,⟨Z1510,(R Z5415 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4796,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,(R Z5711 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2701 49),Z6580,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3525,(R (R Z7244 u82 82) u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R (R Z7510 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1027,(R Z5153 u100 100),Z1027,Z1027⟩,⟨(R Z2052 u38 38),(R Z6015 u110 110),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2943 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z4170,(R Z7668 u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1361,Z5307,Z1361,Z1361⟩,⟨Z2295,(R Z6200 u82 82),Z2295,Z2295⟩,⟨Z3195,(R (R (R Z6948 u24 24) u70 70) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z616 76),(R Z4566 u100 100),Z7841,(R u76 Z616 76)⟩,⟨(R Z1548 u90 90),(R (R Z5531 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2543 49),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z7111 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z768 15),Z4834,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1826,(R Z5767 u100 100),Z1826,Z1826⟩,⟨Z2753,(R Z6615 u110 110),Z2753,Z2753⟩,⟨Z3613,(R (R (R Z7274 u82 82) u104 104) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3826,(R (R Z7528 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1074,Z5189,Z1074,Z1074⟩,⟨Z2135,(R Z6056 u70 70),Z2135,Z2135⟩,⟨(R u106 Z2997 106),Z6839,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4276 u100 100),(R Z7715 u104 104),(R u65 Z449 65)⟩,⟨Z1412,(R (R (R Z5338 u26 26) u90 90) u124 124),Z1412,Z1412⟩,⟨Z2358,Z6248,Z2358,Z2358⟩,⟨(R Z3227 u110 110),(R Z6981 u70 70),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),Z4698,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R (R (R Z5564 u26 26) u90 90) u124 124),Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6439,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z7173 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4879,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1844,Z5827,Z1844,Z1844⟩,⟨Z2792,(R Z6660 u110 110),Z2792,Z2792⟩,⟨Z3645,(R (R Z7309 u24 24) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3692,(R (R Z7409 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z965,Z5072,Z965,Z965⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),Z5870,(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,⟨(R u127 Z2847 127),(R Z6725 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3879,(R (R Z7554 u24 24) u88 88),(R Z273 u38 38)⟩,⟨(R Z1151 u24 24),(R (R Z5223 u26 26) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2198,(R (R Z6115 u24 24) u88 88),Z2198,Z2198⟩,⟨Z3085,(R (R Z6897 u70 70) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4415 u26 26) u90 90) u124 124),Z7782,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1492,Z5393,Z1492,Z1492⟩,⟨Z2479,Z6339,Z2479,Z2479⟩,⟨(R u127 Z3256 127),(R Z7028 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4776,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5642,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2669,Z6547,Z2669,Z2669⟩,⟨Z3491,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3733,(R (R Z7498 u24 24) u88 88),(R (R Z87 u70 70) u82 82)⟩,⟨Z1004,Z5127,Z1004,Z1004⟩,⟨Z2029,(R (R Z5976 u24 24) u88 88),Z2029,Z2029⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6761 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z349,Z4030,Z7624,Z349⟩,⟨Z1274,Z5267,Z1274,Z1274⟩,⟨Z2242,Z6163,Z2242,Z2242⟩,⟨(R u127 Z3152 127),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4502,(R Z7820 u104 104),(R u76 Z604 76)⟩,⟨Z1520,(R Z5467 u100 100),Z1520,Z1520⟩,⟨(R u113 Z2529 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4809,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R Z5716 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2717 49),(R Z6587 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3542,(R Z7256 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R (R Z7514 u24 24) u88 88),Z141⟩,⟨Z1051,Z5166,Z1051,Z1051⟩,⟨Z2099,Z6028,Z2099,Z2099⟩,⟨(R u113 Z2953 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4198 u26 26) u90 90),(R Z7672 u104 104),(R u1 Z408 1)⟩,⟨Z1376,(R (R Z5313 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2318,(R Z6212 u82 82),Z2318,Z2318⟩,⟨Z3200,(R (R (R Z6954 u24 24) u70 70) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R Z4586 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1552 u90 90),(R (R (R Z5540 u26 26) u90 90) u124 124),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2547 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7137,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z788 79),Z4851,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1830,(R Z5779 u100 100),Z1830,Z1830⟩,⟨(R Z2774 u38 38),Z6624,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3617,(R Z7280 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3831,(R (R Z7534 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1082,Z5193,Z1082,Z1082⟩,⟨(R u106 Z2170 106),(R Z6071 u70 70),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3019 63),(R Z6849 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,Z4298,Z7725,Z459⟩,⟨(R u76 Z1437 76),(R Z5350 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6268 u104 104),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),(R Z6989 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z680,Z4718,Z680,Z680⟩,⟨Z1645,(R (R Z5576 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u49 Z2610 49),Z6456,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R Z7183 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z886 u26 26),Z4890,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1892 u38 38),Z5832,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2796 102),Z6672,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3654,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33145 ok33145)
