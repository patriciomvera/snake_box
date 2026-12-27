import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s18520 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043483056850111528976) (lf 90117) (lf 90117)) (node (lf 96218878664843) (lf 828753594659684364) (lf 96218878664843) (lf 96218878664843)) (lf 68725718605853) (lf 8658067553)) (node (node (lf 5301985295) (lf 94568469331996) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 1098981670956531748) (lf 101717107957927) (lf 101717107957927)) (lf 7315742763) (lf 3309867)) (node (node (lf 10330320810210796666888) (lf 131952938975276) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738221912093) (lf 15838576708) (lf 35738221912093) (lf 35738221912093)) (lf 17181843692) (lf 3244397)) (node (node (lf 8191210140627507527822) (lf 1080983764853276756) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 15839494346) (lf 8389615707) (lf 774711505823563816))) (node (node (node (lf 872488965) (lf 774698307187736592) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 5369266188) (lf 59926403964941) (lf 59926403964941)) (lf 12987084341976450695200) (lf 3219847)) (node (node (lf 10738606222) (lf 7600833269868454576168) (lf 10738606222) (lf 10738606222)) (node (lf 66524816023607) (lf 103365233573926) (lf 66524816023607) (lf 66524816023607)) (lf 13429734148749317144620) (lf 3359035)) (node (node (lf 6107389979) (lf 12214599734) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 8117414170323392626744) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 2007157) (lf 3449251)) (node (node (lf 864779649611399312) (lf 14966636582) (lf 864779649611399312) (lf 864779649611399312)) (lf 102158438002440724053245970) (lf 70926889558125) (lf 94568939520044))) (node (node (node (lf 1237127) (lf 9150404794865009737744) (lf 1237127) (lf 1237127)) (node (lf 61026049777679) (lf 134150351650836) (lf 61026049777679) (lf 61026049777679)) (lf 1990891) (lf 3178773)) (node (node (lf 14161240211) (lf 136350717116456) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184537) (lf 11409358890) (lf 136902151184537) (lf 136902151184537)) (lf 7584211047) (lf 3293509)) (node (node (lf 85837127663781805736280076) (lf 131955220676686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 1098999263142838340) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8121147507) (lf 3473791)) (node (node (lf 127005338443943) (lf 9932275720) (lf 127005338443943) (lf 127005338443943)) (lf 64327135043605) (lf 141304224653501) (lf 16643981379))) (node (node (node (lf 13624500363) (lf 95667712540696) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 12348489764) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7449944167) (lf 3490079)) (node (node (lf 85772108734596) (lf 1116985074618368040) (lf 85772108734596) (lf 85772108734596)) (node (lf 103916399583387) (lf 111063023042616) (lf 103916399583387) (lf 103916399583387)) (lf 1974385) (lf 3440987)) (node (node (lf 221207) (lf 16912449632) (lf 221207) (lf 221207)) (lf 11953940565910645915652) (lf 16577650871) (lf 89619862126608)) (node (node (lf 31338833158153) (lf 655368) (lf 31338833158153) (lf 31338833158153)) (lf 104575551798932480008470554) (lf 1007727) (lf 1135012670153392192)))) (node (node (node (node (lf 155659) (lf 92368640737296) (lf 155659) (lf 155659)) (node (lf 102816082649227) (lf 12616957964) (lf 102816082649227) (lf 102816082649227)) (lf 16980353243) (lf 8658034753)) (node (node (lf 11745222795) (lf 10469769244) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 6979878948) (lf 135802102669479) (lf 135802102669479)) (lf 15906726091) (lf 3408175)) (node (node (lf 10268893333) (lf 819749696624312364) (lf 10268893333) (lf 10268893333)) (node (lf 106115557187757) (lf 852048) (lf 106115557187757) (lf 106115557187757)) (lf 7986896947) (lf 3285391)) (node (node (lf 6509830173) (lf 1564680) (lf 6509830173) (lf 6509830173)) (lf 100949364644900102929465358) (lf 16980599027) (lf 837761900606865448))) (node (node (node (lf 1409392645) (lf 102264245534736) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723149) (lf 9932406804) (lf 59927477723149) (lf 59927477723149)) (lf 942181) (lf 3350935)) (node (node (lf 1310865) (lf 9150359772062875484200) (lf 1310865) (lf 1310865)) (node (lf 35737953443865) (lf 6936804525309719674918) (lf 35737953443865) (lf 35737953443865)) (lf 16980484331) (lf 3350935)) (node (node (lf 14698127515) (lf 12482936890) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 1098979471933636664) (lf 516155) (lf 516155)) (lf 13724936103172250681428) (lf 3187075)) (node (node (lf 352291) (lf 1826920) (lf 352291) (lf 352291)) (lf 119861130453138) (lf 114852675792889672658419804) (lf 12483584058))) (node (node (node (lf 22541666230281) (lf 9150449830861283524624) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594819598) (lf 1098959680724041748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1876069) (lf 3375385)) (node (node (lf 46731190542357) (lf 8855256902879259574312) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116994424628641944) (lf 846770193803214890) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 7449731119) (lf 3359055)) (node (node (lf 121506572230805) (lf 16107044948) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194305118368) (lf 9003002015344788996178) (lf 869299194305118368) (lf 869299194305118368)) (lf 7986896951) (lf 1335363)) (node (node (lf 6715398561535624495238) (lf 103358119837704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12618104422856248672278) (lf 139104664395965) (lf 981884785264377910))) (node (node (node (lf 24740957888517) (lf 119856968712216) (lf 24740957888517) (lf 24740957888517)) (node (lf 837769598262853778) (lf 14093533220) (lf 837769598262853778) (lf 837769598262853778)) (lf 1958119) (lf 3227941)) (node (node (lf 3691175955) (lf 1134999473396383784) (lf 3691175955) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 12348883000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 62129722695761) (lf 3408225)) (node (node (lf 188431) (lf 864791189650931766) (lf 188431) (lf 188431)) (lf 1892567) (lf 13872528070710259515496) (lf 10939990040)) (node (node (lf 10920724715757726105608) (lf 16375513096) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 138003542139091) (lf 2105591) (lf 1135020366734786638)))) (node (node (node (node (lf 1204357) (lf 7600815242275805528080) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 851980) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 138553297944732) (lf 17249050873)) (node (node (lf 13892968591) (lf 927827291588378652) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 120952453726244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16846250155) (lf 3522863)) (node (node (lf 12416458905) (lf 1080958476085887020) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021037) (lf 134154512400466) (lf 139100906021037) (lf 139100906021037)) (lf 16443662547) (lf 3506545)) (node (node (lf 4362346513) (lf 105015708942348) (lf 4362346513) (lf 4362346513)) (lf 16040714383) (lf 16846315739) (lf 1080956280485314600))) (node (node (node (lf 4630683653) (lf 117657408552976) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884139) (lf 101165002326036) (lf 130304812884139) (lf 130304812884139)) (lf 106994141370981130044981282) (lf 3178765)) (node (node (lf 5570453523) (lf 100066832859176) (lf 5570453523) (lf 5570453523)) (node (lf 11511308769138242289688) (lf 91264834371622) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16980517101) (lf 3473729)) (node (node (lf 14698373275) (lf 138550948364346) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 1098981670956695612) (lf 1564859) (lf 1564859)) (lf 139104933028083) (lf 3416479)) (node (node (lf 1466531) (lf 134148203774015) (lf 1466531) (lf 1466531)) (lf 64327672045651) (lf 139105067245789) (lf 14631067738))) (node (node (node (lf 5033271307) (lf 79171280338960) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 11140382756) (lf 131403384938639) (lf 131403384938639)) (lf 7047258149) (lf 3391773)) (node (node (lf 10182981046450943836164) (lf 864783493874843688) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 101167015591986) (lf 32439015923739) (lf 32439015923739)) (lf 16175194319) (lf 3293523)) (node (node (lf 121508719763613) (lf 131955757547606) (lf 121508719763613) (lf 121508719763613)) (lf 1153027620231119008) (lf 16712130803) (lf 9663963152)) (node (node (lf 8486322024707295297670) (lf 11140382728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 2023639) (lf 9445872513900345000124) (lf 102265520816186))) (node (node (node (lf 9887652997285959254020) (lf 1134990677303263256) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929061901273685835922) (lf 16375513124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1892519) (lf 3162407)) (node (node (lf 12282175639) (lf 783720899605282860) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 12617121852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13577380161132323242064) (lf 3514795)) (node (node (lf 1319063) (lf 981890277923520576) (lf 1319063) (lf 1319063)) (lf 12175328513094792527882) (lf 16712130805) (lf 10940022812)) (node (node (lf 12349415590) (lf 5369266184) (lf 12349415590) (lf 12349415590)) (lf 9224371956933029609626) (lf 2056431) (lf 138549404860512)))) (node (node (node (node (lf 1335435) (lf 9150341744470226436112) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 101162049536012) (lf 24741897609229) (lf 24741897609229)) (lf 778319) (lf 17249018049)) (node (node (lf 10035172900632860393480) (lf 6420241649148895789096) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 1098993765584617508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 68727060930661) (lf 3424567)) (node (node (lf 1946378251) (lf 131953073193006) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472861) (lf 15838576744) (lf 139101174472861) (lf 139101174472861)) (lf 16846315731) (lf 3309941)) (node (node (lf 10805813393) (lf 778276) (lf 10805813393) (lf 10805813393)) (lf 62127843434513) (lf 2072701) (lf 837764099630121004))) (node (node (node (lf 2617319431) (lf 136349106503696) (lf 2617319431) (lf 2617319431)) (node (lf 129754989961386) (lf 115458653700116) (lf 129754989961386) (lf 129754989961386)) (lf 1876131) (lf 3408145)) (node (node (lf 14161191059) (lf 117659019165736) (lf 14161191059) (lf 14161191059)) (node (lf 101717107875993) (lf 103365502009386) (lf 101717107875993) (lf 101717107875993)) (lf 15906676909) (lf 3178821)) (node (node (lf 51131384569877) (lf 136352327729216) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 6979977284) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 136355885498596) (lf 3359103)) (node (node (lf 1368103) (lf 98312) (lf 1368103) (lf 1368103)) (lf 64327135158293) (lf 139105067049149) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 92369177608216) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 91266444738596) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7852564549) (lf 3522845)) (node (node (lf 702645114753925252) (lf 8855364989270316662824) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550600218) (lf 11946229810) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040911055) (lf 3473751)) (node (node (lf 990895282853224602) (lf 136354072559706) (lf 990895282853224602) (lf 990895282853224602)) (lf 1459221260487139394) (lf 16577880279) (lf 864780748316999696)) (node (node (lf 57727112241189) (lf 11945787400) (lf 57727112241189) (lf 57727112241189)) (lf 1761433) (lf 1056891) (lf 963875884313002048))) (node (node (node (lf 3154255887) (lf 756690504942682140) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 1098979471933243428) (lf 65424633159703) (lf 65424633159703)) (lf 13282196226605860044840) (lf 3375401)) (node (node (lf 14429905047) (lf 113261241024556) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 655428) (lf 68723839311931) (lf 68723839311931)) (lf 140753663541484) (lf 3342691)) (node (node (lf 1269903) (lf 113256140800078) (lf 1269903) (lf 1269903)) (lf 1053962173398212746) (lf 16712114361) (lf 927831143905607708)) (node (node (lf 58827831894059) (lf 1098959680723648524) (lf 58827831894059) (lf 58827831894059)) (lf 68725987057755) (lf 9445859000902036996286) (lf 8855121781696298680336))))) (node (node (node (node (node (lf 155653) (lf 702640713149677584) (lf 155653) (lf 155653)) (node (lf 129204361732267) (lf 11408850956) (lf 129204361732267) (lf 129204361732267)) (lf 68725987057749) (lf 8658067521)) (node (node (lf 9731956875) (lf 102265050841116) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 5369266212) (lf 101717107957911) (lf 101717107957911)) (lf 7181262891) (lf 3391789)) (node (node (lf 10330428900450345598996) (lf 136350985551916) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311917) (lf 16375513156) (lf 68723839311917) (lf 68723839311917)) (lf 1990771) (lf 3309933)) (node (node (lf 2214830105) (lf 131948912312404) (lf 2214830105) (lf 2214830105)) (lf 15839494346) (lf 8389615675) (lf 11274616867))) (node (node (node (lf 1409359877) (lf 8855211853688846254096) (lf 1409359877) (lf 1409359877)) (node (lf 33538124849165) (lf 129749620391948) (lf 33538124849165) (lf 33538124849165)) (lf 106390194929471084095471648) (lf 3285391)) (node (node (lf 1187982) (lf 774711500521963560) (lf 1187982) (lf 1187982)) (node (lf 31339772715033) (lf 11140726822) (lf 31339772715033) (lf 31339772715033)) (lf 13429788191944845590572) (lf 3391803)) (node (node (lf 10537361555) (lf 131953610063926) (lf 10537361555) (lf 10537361555)) (node (lf 1135011022429847708) (lf 846777891995222072) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 68727329415253) (lf 3473785)) (node (node (lf 1335331) (lf 12819185706) (lf 1335331) (lf 1335331)) (lf 133605361377491) (lf 68727329366109) (lf 1135001675037114412))) (node (node (node (lf 1368199) (lf 7600923328666862616592) (lf 1368199) (lf 1368199)) (node (lf 11142112669538808283150) (lf 846758099175309332) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1925283) (lf 3277077)) (node (node (lf 14161436819) (lf 138549740404776) (lf 14161436819) (lf 14161436819)) (node (lf 864792845495894168) (lf 129753781469226) (lf 864792845495894168) (lf 864792845495894168)) (lf 7584211023) (lf 3342661)) (node (node (lf 85837127663780156267462668) (lf 136353267253326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115557171361) (lf 129749620686916) (lf 106115557171361) (lf 106115557171361)) (lf 8121147495) (lf 3506559)) (node (node (lf 127005875314855) (lf 91262015537160) (lf 127005875314855) (lf 127005875314855)) (lf 1761367) (lf 141304224522429) (lf 16912769148))) (node (node (node (lf 15944059559947) (lf 100065759117336) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357025861650) (lf 12616957988) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7986815079) (lf 3522847)) (node (node (lf 1237015) (lf 1134999473396285480) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 12348686392) (lf 138001394393259) (lf 138001394393259)) (lf 62129856946281) (lf 3490139)) (node (node (lf 221199) (lf 136355548954736) (lf 221199) (lf 221199)) (lf 1761487) (lf 9150697582724241866934) (lf 1080953530431176720)) (node (node (lf 57728185999397) (lf 14764703752) (lf 57728185999397) (lf 57728185999397)) (lf 104576584825608357357961242) (lf 974959) (lf 113260637093966)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715371526736136437776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 557068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14832853149) (lf 8657969249)) (node (node (lf 13892706443) (lf 131951865233436) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 129749620391972) (lf 100617327796375) (lf 100617327796375)) (lf 15906726059) (lf 3440943)) (node (node (lf 12416393367) (lf 9150404810258172526636) (lf 12416393367) (lf 12416393367)) (node (lf 106115557187741) (lf 15838576720) (lf 106115557187741) (lf 106115557187741)) (lf 7718199347) (lf 3375473)) (node (node (lf 2214797329) (lf 1826824) (lf 2214797329) (lf 2214797329)) (lf 12322920488879407095822) (lf 16980599019) (lf 864783498371137576))) (node (node (node (lf 2483134469) (lf 105562780467216) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 846758097832935444) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 876647) (lf 3211529)) (node (node (lf 1204243) (lf 95668786282536) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 828753597881057318) (lf 66524816023593) (lf 66524816023593)) (lf 15906726061) (lf 3375425)) (node (node (lf 12550627475) (lf 12483035194) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 9003074058645175894072) (lf 516151) (lf 516151)) (lf 13724918087124272316500) (lf 3219847)) (node (node (lf 417827) (lf 15839256684) (lf 417827) (lf 417827)) (lf 133055269986450) (lf 114852675792889672658288700) (lf 12886237248))) (node (node (node (lf 9740061023700435124228) (lf 927820693713305616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218744414351) (lf 8117513229723985657876) (lf 96218744414351) (lf 96218744414351)) (lf 7315726437) (lf 3424537)) (node (node (lf 10182728842672787832836) (lf 837761895305265192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1116998273120665752) (lf 8707709972986590625834) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 110620845065368920025317422) (lf 3490127)) (node (node (lf 121508719730843) (lf 16643981396) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231151800) (lf 1062964968028962898) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798679) (lf 734172510832263184)) (node (node (lf 8486322024707362447522) (lf 5369004040) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1540295950055694358) (lf 139104127525053) (lf 1080963977066709046))) (node (node (node (lf 9887580933094851559428) (lf 10201333784) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322978) (lf 14764703780) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 16040911015) (lf 3260709)) (node (node (lf 5838921751) (lf 9150666016837537234984) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 129754720993336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 111225898279995991999184976) (lf 3440993)) (node (node (lf 516111) (lf 1116992771199762486) (lf 516111) (lf 516111)) (lf 1761415) (lf 113643749955258445950943288) (lf 981874339165716504)) (node (node (lf 12349415590) (lf 846777889042399240) (lf 12349415590) (lf 12349415590)) (lf 138003407855819) (lf 2105583) (lf 119857706958938)))) (node (node (node (node (lf 1138823) (lf 756683907872915472) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 15838576652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 794719) (lf 17249050865)) (node (node (lf 7600842263877932630150) (lf 8855364982673246896156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 129749620490276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772246187) (lf 3162419)) (node (node (lf 828750302635278484) (lf 105564793733166) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 139100906021021) (lf 14764802140) (lf 139100906021021) (lf 139100906021021)) (lf 16443662515) (lf 3539313)) (node (node (lf 6509830161) (lf 14965833740) (lf 6509830161) (lf 6509830161)) (lf 1071978770998050958) (lf 16846315707) (lf 1134999476013858856))) (node (node (node (lf 4630814725) (lf 119856431841296) (lf 4630814725) (lf 4630814725)) (node (lf 12617883818) (lf 103364025614356) (lf 12617883818) (lf 12617883818)) (lf 1892581) (lf 3293453)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 1098969576328790054) (lf 106115288719529) (lf 106115288719529)) (lf 139104396091565) (lf 3506497)) (node (node (lf 1286173) (lf 12885590080) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 8707854098070271393852) (lf 1564855) (lf 1564855)) (lf 139104933028069) (lf 3441021)) (node (node (lf 88255274378863047984037892) (lf 1098999263142838335) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 51132995624981) (lf 139105067245757) (lf 786467))) (node (node (node (lf 2885804043) (lf 1080943082922999824) (lf 2885804043) (lf 2885804043)) (node (lf 855780147877691534) (lf 828753594659684388) (lf 855780147877691534) (lf 855780147877691534)) (lf 7852630117) (lf 3440925)) (node (node (lf 10182981046451145187332) (lf 8855301938875533361192) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 67623924949035) (lf 11946033202) (lf 67623924949035) (lf 67623924949035)) (lf 16175194287) (lf 3359063)) (node (node (lf 121508719730837) (lf 136353804124246) (lf 121508719730837) (lf 121508719730837)) (lf 565315) (lf 16712130791) (lf 10939924496)) (node (node (lf 1384489) (lf 828753594659684360) (lf 1384489) (lf 1384489)) (lf 1761431) (lf 9445872513899808129212) (lf 102265520914490))) (node (node (node (lf 9887652997286160605188) (lf 92369446043676) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1499191) (lf 846774590507466788) (lf 1499191) (lf 1499191)) (lf 66528037642281) (lf 3227943)) (node (node (lf 14429659287) (lf 100067101294636) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 120958896275516) (lf 1548349) (lf 1548349)) (lf 13577380161132323209296) (lf 3539297)) (node (node (lf 1319055) (lf 1116998268757901376) (lf 1319055) (lf 1319055)) (lf 12175328519691862294538) (lf 136905775554745) (lf 819744752848519196)) (node (node (lf 1507497) (lf 134148203872264) (lf 1507497) (lf 1507497)) (lf 9224371956382669815962) (lf 2023663) (lf 1135039058432458864)))) (node (node (node (node (lf 1335443) (lf 9297915697060171284496) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 1098979471933243404) (lf 59926403964965) (lf 59926403964965)) (lf 1827035) (lf 17248952513)) (node (node (lf 10035389081661512728588) (lf 94569274638376) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 1098999263142838308) (lf 1515577) (lf 1515577)) (lf 62129722662957) (lf 3506487)) (node (node (lf 3959660571) (lf 136351119769646) (lf 3959660571) (lf 3959660571)) (node (lf 139100905906333) (lf 16375513192) (lf 139100905906333) (lf 139100905906333)) (lf 16846315699) (lf 3252619)) (node (node (lf 12953329821) (lf 1826852) (lf 12953329821) (lf 12953329821)) (lf 62128917192721) (lf 68727732084845) (lf 864785697394393132))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961386) (lf 120956211920916) (lf 129754989961386) (lf 129754989961386)) (lf 1925351) (lf 3457297)) (node (node (lf 12013723795) (lf 119858042454056) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 11409063978) (lf 136901614297257) (lf 136901614297257)) (lf 16980484269) (lf 3195205)) (node (node (lf 51131384569869) (lf 138551351017536) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 134148203872324) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 138554908754148) (lf 3383707)) (node (node (lf 30239724216359) (lf 101158827950088) (lf 30239724216359) (lf 30239724216359)) (lf 64327672045637) (lf 141304224719085) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 94568200896536) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 11408850980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7852564517) (lf 3359007)) (node (node (lf 85772108734610) (lf 981877083783987240) (lf 85772108734610) (lf 85772108734610)) (node (lf 103916399648939) (lf 134152364916786) (lf 103916399648939) (lf 103916399648939)) (lf 16040911023) (lf 3490135)) (node (node (lf 990895282651873428) (lf 138553095848026) (lf 990895282651873428) (lf 990895282651873428)) (lf 1459212463387459588) (lf 16577880247) (lf 927831143100301328)) (node (node (lf 31338833174537) (lf 12348489736) (lf 31338833174537) (lf 31338833174537)) (lf 2039961) (lf 1056887) (lf 981890282822516800))) (node (node (node (lf 5301739535) (lf 8855193845887406506012) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 103359462211620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 13282196226605860028456) (lf 3424553)) (node (node (lf 7896026202252887867526) (lf 11543412780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064438813) (lf 14093533252) (lf 33539064438813) (lf 33539064438813)) (lf 16175186156) (lf 3211625)) (node (node (lf 1237135) (lf 1080977167783460942) (lf 1237135) (lf 1237135)) (lf 15906611403) (lf 17249018041) (lf 981874339434151964)) (node (node (lf 90068884478223274941366282) (lf 294924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53332555816989) (lf 2105473) (lf 6198808649475800924176))))) (node (node (node (node (node (lf 90119) (lf 8855139796094808195088) (lf 90119) (lf 90119)) (node (lf 102815948431499) (lf 11945787404) (lf 102815948431499) (lf 102815948431499)) (lf 53332555767837) (lf 8658034801)) (node (node (lf 11745239183) (lf 105563585773596) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 115454224400420) (lf 135802102669491) (lf 135802102669491)) (lf 16040960235) (lf 3457325)) (node (node (lf 10330428900450345598984) (lf 138550008840236) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311901) (lf 14093533264) (lf 68723839311901) (lf 68723839311901)) (lf 7852679251) (lf 3342701)) (node (node (lf 2214830097) (lf 1117024657037197408) (lf 2214830097) (lf 2214830097)) (lf 1933532) (lf 8255332411) (lf 11275624488))) (node (node (node (lf 2483101701) (lf 95667175669776) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 134148203773964) (lf 59927477723173) (lf 59927477723173)) (lf 12987084341976450596896) (lf 3293443)) (node (node (lf 10738606222) (lf 774711501327269928) (lf 10738606222) (lf 10738606222)) (node (lf 66524279136297) (lf 11140923430) (lf 66524279136297) (lf 66524279136297)) (lf 139104396091627) (lf 3440955)) (node (node (lf 10537361547) (lf 136351656640566) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898615964) (lf 101160439021624) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 68727597867093) (lf 3506553)) (node (node (lf 303139) (lf 12617244732) (lf 303139) (lf 303139)) (lf 133605361344659) (lf 68727329366077) (lf 11678277678))) (node (node (node (lf 13745036271623) (lf 864770299735310352) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 945837291111743508) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1990819) (lf 3293461)) (node (node (lf 7748434236364146507923) (lf 819747496795750440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780456) (lf 134151828045866) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 7584210991) (lf 3162443)) (node (node (lf 85837127663781805736230924) (lf 14630469716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 141300197728441) (lf 1099008059235991620) (lf 141300197728441) (lf 141300197728441)) (lf 8121147479) (lf 3539327)) (node (node (lf 100617059360903) (lf 294920) (lf 100617059360903) (lf 100617059360903)) (lf 1540295950055694418) (lf 139104664527069) (lf 837769597188259894))) (node (node (node (lf 15944059559941) (lf 105563317338136) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 557092) (lf 133603213631667) (lf 133603213631667)) (lf 7047274535) (lf 3178789)) (node (node (lf 3691192343) (lf 1080956277062631464) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 115461069619256) (lf 102816351084699) (lf 102816351084699)) (lf 62129856946257) (lf 3318163)) (node (node (lf 516123) (lf 138554572243056) (lf 516123) (lf 516123)) (lf 1892559) (lf 2039929) (lf 1134996725959720976)) (node (node (lf 57727112224777) (lf 851976) (lf 57727112224777) (lf 57727112224777)) (lf 104576584825608357357895706) (lf 115457138689183988937637950) (lf 113260637192270)))) (node (node (node (node (lf 1106053) (lf 6862945479326081286160) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 655372) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 139103053766813) (lf 8657969217)) (node (node (lf 11745222791) (lf 136349911810076) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 134148203773988) (lf 135801968418983) (lf 135801968418983)) (lf 16040943787) (lf 3457327)) (node (node (lf 10805780629) (lf 9150449846254446313516) (lf 10805780629) (lf 10805780629)) (node (lf 139101174472891) (lf 16375513168) (lf 139101174472891) (lf 139101174472891)) (lf 16577896691) (lf 3457393)) (node (node (lf 4362346521) (lf 14965833736) (lf 4362346521) (lf 4362346521)) (lf 16040714443) (lf 16980599003) (lf 981877088682983464))) (node (node (node (lf 4630618117) (lf 113259361976336) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 93468420816916) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 942183) (lf 3293449)) (node (node (lf 3422724115) (lf 7600842277067709333544) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 9002839861568947552294) (lf 66524816023577) (lf 66524816023577)) (lf 139104396091621) (lf 3408193)) (node (node (lf 14698111123) (lf 131953878499386) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 103359462277180) (lf 516143) (lf 516143)) (lf 13724936101522781798484) (lf 3375485)) (node (node (lf 1368227) (lf 105015709335608) (lf 1368227) (lf 1368227)) (lf 133055538421906) (lf 114852675792889672121417788) (lf 13825761358))) (node (node (node (lf 9740061028098481635332) (lf 9150512881256066826256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384971431) (lf 9002956945263654748180) (lf 131403384971431) (lf 131403384971431)) (lf 7852597349) (lf 3490073)) (node (node (lf 10182981046451145187346) (lf 8855274917277769089064) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1531963) (lf 1062942977796112426) (lf 1531963) (lf 1531963)) (lf 16175194347) (lf 3539279)) (node (node (lf 103914654638229) (lf 16912449620) (lf 103914654638229) (lf 103914654638229)) (lf 9445602264933595545760) (lf 7986798647) (lf 756694357259911184)) (node (node (lf 8486285992611741450374) (lf 115454224138248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12618104422856248672278) (lf 9445872513900345131228) (lf 864793393975787578))) (node (node (node (lf 9887652990688889487364) (lf 131951596797976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089971177395601554) (lf 852004) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 2023655) (lf 3309861)) (node (node (lf 10268893331) (lf 9298239969427482083368) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 134152767569976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13577380161132323242088) (lf 3473761)) (node (node (lf 86441664369572614215221262) (lf 927847082797678656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 126458200178822) (lf 13872528070710259515448) (lf 756694358065217564)) (node (node (lf 1384614) (lf 101162049536008) (lf 1384614) (lf 1384614)) (lf 8191345281055680184474) (lf 2105535) (lf 1135026963804553306)))) (node (node (node (node (lf 1204359) (lf 756683908678221840) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 16375513100) (lf 1417261) (lf 1417261)) (lf 778331) (lf 17249050817)) (node (node (lf 44531361898505) (lf 8855419025868775440412) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 134148203872292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1941613) (lf 3227955)) (node (node (lf 1269787) (lf 11677630510) (lf 1269787) (lf 1269787)) (node (lf 106115557073053) (lf 129757136912476) (lf 106115557073053) (lf 106115557073053)) (lf 16577880275) (lf 3178869)) (node (node (lf 6510092321) (lf 516132) (lf 6510092321) (lf 6510092321)) (lf 62128917192783) (lf 16846250203) (lf 11544059948))) (node (node (node (lf 1212549) (lf 9664462864) (lf 1212549) (lf 1212549)) (node (lf 129754989961386) (lf 9932668948) (lf 129754989961386) (lf 129754989961386)) (lf 1925349) (lf 3326221)) (node (node (lf 10403094675) (lf 105564391079976) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719513) (lf 97867943788586) (lf 106115288719513) (lf 106115288719513)) (lf 16175177901) (lf 3522881)) (node (node (lf 33537050976269) (lf 12885688384) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 115454224498756) (lf 1564847) (lf 1564847)) (lf 1135043461982863588) (lf 3506557)) (node (node (lf 10773348921001831055364) (lf 81365202731016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 64327135158341) (lf 139105067180253) (lf 1335392))) (node (node (node (lf 2885902347) (lf 1116971880478933008) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176664260774) (lf 846767993437601828) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7315693637) (lf 3473693)) (node (node (lf 86321931657363) (lf 927833887852838952) (lf 86321931657363) (lf 86321931657363)) (node (lf 67623924949019) (lf 115460666966066) (lf 67623924949019) (lf 67623924949019)) (lf 16040943823) (lf 3408215)) (node (node (lf 846764701413228692) (lf 14630518874) (lf 846764701413228692) (lf 846764701413228692)) (lf 614467) (lf 16712130775) (lf 9664225296)) (node (node (lf 31338833174565) (lf 846767993437601800) (lf 31338833174565) (lf 31338833174565)) (lf 16577650839) (lf 9335178535360133824700) (lf 1135009371618508858))) (node (node (node (lf 1171471) (lf 6715371533333206204444) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 101160438923300) (lf 30239992635415) (lf 30239992635415)) (lf 13282160193960349040680) (lf 3309863)) (node (node (lf 12282159251) (lf 102266124582956) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 12617318460) (lf 35738222026797) (lf 35738222026797)) (lf 13577380161132188991568) (lf 3162467)) (node (node (lf 1564833) (lf 1080969471202164800) (lf 1564833) (lf 1564833)) (lf 14698537163) (lf 16712130745) (lf 837759151358033948)) (node (node (lf 1400875) (lf 81366276538380) (lf 1400875) (lf 1400875)) (lf 1810525) (lf 1958111) (lf 83572547584016)))) (node (node (node (node (lf 729663413244969092) (lf 94567664025616) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 33538124898317) (lf 103359462211596) (lf 33538124898317) (lf 33538124898317)) (lf 1827031) (lf 1157563659344281792)) (node (node (lf 10035389081661512728584) (lf 6715389554328785485864) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558569) (lf 129749620686884) (lf 35737953558569) (lf 35737953558569)) (lf 68727060930605) (lf 3522871)) (node (node (lf 6107144219) (lf 105565330604086) (lf 6107144219) (lf 6107144219)) (node (lf 864795044787617948) (lf 134156257230956) (lf 864795044787617948) (lf 864795044787617948)) (lf 16309182643) (lf 3375481)) (node (node (lf 12953329817) (lf 14965833764) (lf 12953329817) (lf 12953329817)) (lf 1513271052884099088) (lf 68727732019293) (lf 927836092177694764))) (node (node (node (lf 1171591) (lf 7084369458605781860368) (lf 1171591) (lf 1171591)) (node (lf 15839232173) (lf 9932963860) (lf 15839232173) (lf 15839232173)) (lf 1990887) (lf 3490065)) (node (node (lf 14161207443) (lf 11275075624) (lf 14161207443) (lf 14161207443)) (node (lf 106115288604825) (lf 11409162282) (lf 106115288604825) (lf 106115288604825)) (lf 9298240007368016167084) (lf 3227973)) (node (node (lf 85837127537679366701088780) (lf 13825114190) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 990907372917112900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 138555110105316) (lf 3408255)) (node (node (lf 88859811120682653817520134) (lf 4563501064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 51132995510293) (lf 141304224719037) (lf 16107044931))) (node (node (node (lf 11476885643) (lf 7084324427007554584600) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 93463857414180) (lf 1466419) (lf 1466419)) (lf 6778560549) (lf 3408159)) (node (node (lf 83572884127876) (lf 92365419872296) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 103366441533496) (lf 103916399648923) (lf 103916399648923)) (lf 16040714415) (lf 3359067)) (node (node (lf 990895282853224596) (lf 16107044960) (lf 990895282853224596) (lf 990895282853224596)) (lf 1459221259480481796) (lf 16577781975) (lf 89619862028304)) (node (node (lf 57728185999399) (lf 12616957960) (lf 57728185999399) (lf 57728185999399)) (lf 16644751512) (lf 1056879) (lf 105564055797824))) (node (node (node (lf 5301723147) (lf 9150341751067296202780) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 990895278289027108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449976939) (lf 3162411)) (node (node (lf 1253401) (lf 119858310889516) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 14764703812) (lf 68723570860077) (lf 68723570860077)) (lf 140753663541484) (lf 3178861)) (node (node (lf 1564823) (lf 1117005965339394126) (lf 1564823) (lf 1564823)) (lf 1802442) (lf 1153058410315284664) (lf 89620667432988)) (node (node (lf 90068884532266470469812234) (lf 5369004044) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 68725718605909) (lf 8658067577) (lf 85771570872336))))) (node (node (node (node (node (lf 155655) (lf 6346436645261274316816) (lf 155655) (lf 155655)) (node (lf 129205167038635) (lf 12348489740) (lf 129205167038635) (lf 129205167038635)) (lf 68725987057693) (lf 8658034785)) (node (node (lf 13892722831) (lf 10469670940) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 120952453627940) (lf 101717107859607) (lf 101717107859607)) (lf 16846266603) (lf 3359023)) (node (node (lf 101715094462613) (lf 7084369473998944649260) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570745373) (lf 14764703824) (lf 68723570745373) (lf 68723570745373)) (lf 7852679219) (lf 3211631)) (node (node (lf 4362346525) (lf 1135039055815114848) (lf 4362346525) (lf 4362346525)) (lf 1695823) (lf 8255135803) (lf 11274838056))) (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 129749620490252) (lf 59926403915789) (lf 59926403915789)) (lf 843877) (lf 3318163)) (node (node (lf 10738606222) (lf 8855211866882985787432) (lf 10738606222) (lf 10738606222)) (node (lf 66524279136281) (lf 134151559610406) (lf 66524279136281) (lf 66524279136281)) (lf 16175177963) (lf 3506491)) (node (node (lf 12550643867) (lf 105565599039546) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 9003002001051137835064) (lf 532543) (lf 532543)) (lf 68727329300565) (lf 3539321)) (node (node (lf 319523) (lf 1564740) (lf 319523) (lf 319523)) (lf 133055538446547) (lf 68727329235005) (lf 12215148598))) (node (node (node (lf 13745036271621) (lf 8855301925681393827856) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594852366) (lf 990873288056537108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1089999768121016482) (lf 3326229)) (node (node (lf 1220629) (lf 819747497601056808) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 9002839863767970807850) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 7449927727) (lf 3293515)) (node (node (lf 103914386186389) (lf 786516) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197728417) (lf 134148204068944) (lf 141300197728417) (lf 141300197728417)) (lf 8121147447) (lf 92369916026920)) (node (node (lf 127005875364007) (lf 101158828146696) (lf 127005875364007) (lf 127005875364007)) (lf 1540282755446358038) (lf 139104664527037) (lf 864791194952532022))) (node (node (node (lf 24740957921293) (lf 10201235480) (lf 24740957921293) (lf 24740957921293)) (node (lf 133602945163411) (lf 655396) (lf 133602945163411) (lf 133602945163411)) (lf 7986798631) (lf 3195173)) (node (node (lf 5838675991) (lf 1116985074618466344) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 120958627840056) (lf 138001260109995) (lf 138001260109995)) (lf 62129856913489) (lf 3375457)) (node (node (lf 778267) (lf 138555109113976) (lf 778267) (lf 778267)) (lf 1695879) (lf 66528306077753) (lf 734172511369134104)) (node (node (lf 57728185999369) (lf 15838576648) (lf 57728185999369) (lf 57728185999369)) (lf 121510733439179) (lf 2105595) (lf 1080977171206242382)))) (node (node (node (node (lf 1138821) (lf 7084306408210998558736) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 14764703756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16980353181) (lf 8657838145)) (node (node (lf 13892706439) (lf 138548935098396) (lf 13892706439) (lf 13892706439)) (node (lf 135801968320663) (lf 115454224498724) (lf 135801968320663) (lf 135801968320663)) (lf 16846250187) (lf 3506479)) (node (node (lf 12416393365) (lf 8855364991469339918380) (lf 12416393365) (lf 12416393365)) (node (lf 103916399599773) (lf 120960372670546) (lf 103916399599773) (lf 103916399599773)) (lf 16846332147) (lf 3482023)) (node (node (lf 6509830169) (lf 1564684) (lf 6509830169) (lf 6509830169)) (lf 13893197967) (lf 16980598971) (lf 92369916264488))) (node (node (node (lf 2483200005) (lf 9664364560) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 97866467393556) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 942187) (lf 3326217)) (node (node (lf 5570207763) (lf 783718699776720936) (lf 5570207763) (lf 5570207763)) (node (lf 66524279021593) (lf 846767996390572070) (lf 66524279021593) (lf 66524279021593)) (lf 16175177957) (lf 3440961)) (node (node (lf 14698111115) (lf 136351925076026) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 990895278289190972) (lf 1581247) (lf 1581247)) (lf 13724936103172250566740) (lf 3391869)) (node (node (lf 1400995) (lf 14965932100) (lf 1400995) (lf 1400995)) (lf 51132995625029) (lf 139105067245805) (lf 1335380))) (node (node (node (lf 2885787659) (lf 981863889644453904) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 9003001981259928535060) (lf 131403384971407) (lf 131403384971407)) (lf 7047258181) (lf 3375389)) (node (node (lf 10182981044251920580612) (lf 864783493069537320) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064487979) (lf 1062942977796210730) (lf 33539064487979) (lf 33539064487979)) (lf 16175194343) (lf 3244369)) (node (node (lf 121506840682645) (lf 14362083414) (lf 121506840682645) (lf 121506840682645)) (lf 1153027620231151776) (lf 7986667575) (lf 774708755769425936)) (node (node (lf 8486322021408760414342) (lf 6979616776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1761491) (lf 9445872513900345131196) (lf 927843788759089210))) (node (node (node (lf 9887652997286160605194) (lf 136349643374616) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1089973376418857106) (lf 15838576676) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 16577781927) (lf 3326245)) (node (node (lf 10268893319) (lf 95669054717996) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 12617023548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13577312605488510992464) (lf 3490145)) (node (node (lf 1319067) (lf 8855365002464456196160) (lf 1319067) (lf 1319067)) (lf 1663051) (lf 13872528070710259417144) (lf 774708756574732316)) (node (node (lf 12349415590) (lf 103361072824328) (lf 12349415590) (lf 12349415590)) (lf 9224371956933029675162) (lf 2056439) (lf 131952334995552)))) (node (node (node (node (lf 1204363) (lf 8855193839290336739344) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 101159633616908) (lf 33538124898341) (lf 33538124898341)) (lf 778327) (lf 17249018097)) (node (node (lf 44531361882121) (lf 1080949679992864796) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 990907372917112868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 68727060930667) (lf 3309875)) (node (node (lf 1946378259) (lf 11677728814) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472877) (lf 134155183489116) (lf 139101174472877) (lf 139101174472877)) (lf 16577880243) (lf 3277173)) (node (node (lf 10805813401) (lf 1564708) (lf 10805813401) (lf 10805813401)) (lf 53331750412305) (lf 16846119099) (lf 819749701120606252))) (node (node (node (lf 1006706695) (lf 131951059927056) (lf 1006706695) (lf 1006706695)) (node (lf 15839109290) (lf 9932767252) (lf 15839109290) (lf 15839109290)) (lf 1990885) (lf 3375377)) (node (node (lf 12013707411) (lf 11274977320) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 101166478721066) (lf 136902151184567) (lf 136902151184567)) (lf 16980484325) (lf 3547567)) (node (node (lf 51129237020685) (lf 131954281152576) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 120952453726276) (lf 1581121) (lf 1581121)) (lf 138555110105330) (lf 3539325)) (node (node (lf 10773348923200854310916) (lf 2416017416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 46734814781461) (lf 139105067180221) (lf 786499))) (node (node (node (lf 5033517067) (lf 9150666003643397701648) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 91264834125860) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7315693605) (lf 3490077)) (node (node (lf 86321931657349) (lf 927833888658145320) (lf 86321931657349) (lf 86321931657349)) (node (lf 94905178124558541550665754) (lf 120958225186866) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943791) (lf 3424599)) (node (node (lf 990879889489084564) (lf 131956025983066) (lf 990879889489084564) (lf 990879889489084564)) (lf 680003) (lf 16712130743) (lf 837759150552727568)) (node (node (lf 22542605918217) (lf 91266444738568) (lf 22542605918217) (lf 22542605918217)) (lf 2040023) (lf 9445872510601273245884) (lf 927847087293972544))) (node (node (node (lf 1140973575) (lf 7084306414808068325404) (lf 1140973575) (lf 1140973575)) (node (lf 65424633258023) (lf 101162049536036) (lf 65424633258023) (lf 65424633258023)) (lf 13282196222757368004648) (lf 3326247)) (node (node (lf 12282159239) (lf 105564659515436) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 129754989428796) (lf 35738222026781) (lf 35738222026781)) (lf 140753663541484) (lf 3228003)) (node (node (lf 1269911) (lf 981897974504915022) (lf 1269911) (lf 1269911)) (lf 13893197963) (lf 17249018101) (lf 864780749122306076)) (node (node (lf 32438747504683) (lf 9932275724) (lf 32438747504683) (lf 32438747504683)) (lf 53332555817045) (lf 1958079) (lf 684626314640162832)))) (node (node (node (node (lf 1089541) (lf 7084324422609508073488) (lf 1089541) (lf 1089541)) (node (lf 59927477723179) (lf 990895278289027084) (lf 59927477723179) (lf 59927477723179)) (lf 1827023) (lf 3162371)) (node (node (lf 10738606222) (lf 7084324435803647606824) (lf 10738606222) (lf 10738606222)) (node (lf 35737953558553) (lf 101166210285606) (lf 35737953558553) (lf 35737953558553)) (lf 13429788193594314408036) (lf 3178809)) (node (node (lf 3959644179) (lf 12214501430) (lf 3959644179) (lf 3959644179)) (node (lf 1135012671898730668) (lf 846777889579302968) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 9224480056519836713138) (lf 3424633)) (node (node (lf 12953329809) (lf 12819152934) (lf 12953329809) (lf 12953329809)) (lf 50033618231379) (lf 68727732019261) (lf 981879287706239020))) (node (node (node (lf 11208417415) (lf 819734303461523472) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 129752305074196) (lf 1433647) (lf 1433647)) (lf 1892515) (lf 3522833)) (node (node (lf 12013756563) (lf 131952670539816) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184553) (lf 120957688315946) (lf 136902151184553) (lf 136902151184553)) (lf 1957999) (lf 3260741)) (node (node (lf 85837127663781805736280084) (lf 13825212494) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 1098993765584617540) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 2023543) (lf 3441023)) (node (node (lf 100617059377319) (lf 81366276538376) (lf 100617059377319) (lf 100617059377319)) (lf 64327672045589) (lf 141304224653533) (lf 16643981347))) (node (node (node (lf 13624369291) (lf 774702705234247704) (lf 13624369291) (lf 13624369291)) (node (lf 63225878437907) (lf 11945787428) (lf 63225878437907) (lf 63225878437907)) (lf 16443613413) (lf 3440927)) (node (node (lf 85771907383428) (lf 1080956277062533160) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393267) (lf 12348588088) (lf 138001394393267) (lf 138001394393267)) (lf 8855513644349823500462) (lf 3391835)) (node (node (lf 270363) (lf 16643981408) (lf 270363) (lf 270363)) (lf 11953940565910645915652) (lf 16577781943) (lf 981874338628845584)) (node (node (lf 57727112241161) (lf 557064) (lf 57727112241161) (lf 57727112241161)) (lf 104576584825608357357961290) (lf 1007735) (lf 1116998271643877440))) (node (node (node (lf 5301723143) (lf 9297915703657241051164) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 103361072824356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315742795) (lf 3244331)) (node (node (lf 31337759285257) (lf 11543511084) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 852036) (lf 68723570860061) (lf 68723570860061)) (lf 17181843694) (lf 3195245)) (node (node (lf 1564815) (lf 9150666037728258162766) (lf 1564815) (lf 1564815)) (lf 1933514) (lf 2056315) (lf 1134996726765027356)) (node (node (lf 102816082665643) (lf 11140382732) (lf 102816082665643) (lf 102816082665643)) (lf 51133398294557) (lf 8658067569) (lf 7600761199080276983824))))))
set_option maxRecDepth 524288 in
private def p18520 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x722148c33305210a56199829484e306c4138426b836209aa137c1b104dd084e0d7821286970cbc1a5434d865e0d321a4c32f06912d662688b5887e7106c1f943ef88360fba1f6c41b07d90fc620d83f0950306bc5e84a7383362eda515c1b1170d1a4e1998b6c8a47259c29b894b0a4629c20f4c1e910de230434989c48c8302b4130864101a12666064894a8db7040c325c6eb07931c84325435183ee296a0f4c1e9065e06741a881e9056a043c492832b133228a41ec85371296254c1e48a7083d307a434cc93912ce0bcc33c46938092306232ec65d02d919e64a5895f0c8b100c5f2434f828e0602121c43d0a6907a629b896714a2191436d8699065e0d2c34c886f11820b2413982810d262fec197830705fe240c4978bb110720d3c024816f18360ba448d81f5065a01e4121867903d11a4e5408a2b14e602b413086930e521c5429580c917f7302c44646db8c8a303434cc2cb14c119165308c1d181219121e4c3b90a9e03ac13f83c90d361a5e37886da8cf71c8434c4645918224e4162860304e60a0460b832701fa28ac19d8a730d5e02b439082610cf61a5c0f486e5004619145fd80ca983b043c5304c1b83fe0ba25fdc94b17f6257a60cc0a31071305e18282f9111a24bc0cb8c15824e0552609c52b18230d7c38cc6c10e31303e0568bea981b302c0084679974219e2605c19b16c130260ce8b6096b72d6c38c4c07894a12b422342518bf209440c04c05808611c41b64c03811a022400e435f86a60d7a600c4130c1e10825ffca3b15e604d450744f797e613da5fec58d081a17425fdc40517c92fe608d813e967b0ee459e46598d6e19625f2c19517c92fde0908587073e0f8a5fac58f05d51096209842497e7133c266844697e30ccc078829097df1bac38fc7210e3d2d262098189080a10825a0ca4f16820edc5a44bed8bd217bc2e64beb86a600c4067867306bd2f9e28e8be697d32c0c52083b716212f9e06183aa97cb104c3078421171e0cfa1f0c11d073e0f825f1c493088d0bb619882ec97c305bc0bb811297bf02e41d64bdd88de11ac2fc4261835609825edc19702252f6611489fa97af02e41d546878b1e0bb233ec615069918b6372862c8c5319f4343450980f20922233c4670a1209dc21881bd0c521be2177c33105dd2f56198858f05dd2f4e093815897a3124c0308210979f06640524259866a09625e6c32f03360d225e5c44f08ed2f2612a8bc789b6135c223435b86a60d6a5e2c1a9009e07f25e1c9db012e281a5e0cbc117862474156892497870a7c1538938978321bc43182a110c92ef62ff85aa8a1f0cc4287851305e10dc61aa848306e22ef25dfc3310a1e144c1754bbd8352015c0fe436188aa0d82360c6e50d812d6e37286448def172429b467f86a604dc5b58b830ce71b0c323c6a90c8d18ee2388b5a8a9318542e940e98736064c3058413098a0cb403c82cd0dce1bb439d870f0cb61a1c39c863b0e1a2eec124809b013a13c427981f508ca00e402780210902112c0fe86810cfe1b9438d86250dee19cc0058431037a03a42a4816d0bca04542bf82ee977713141968079048d2ee604280a4976f0c6430a8b60976b131424e84f09767104c305839b08452ec60cf8b60975f0d4c22a835c8c8302a43204bad973a18442fc40a98e521a4a051c0a902e6028a5d5c087014109f6195827c8c5718ac35d4b8d864e2e325d4c02706b92e9e01e809106d92e961408b5a84cf007407a826705292e8e3558ba18e761a1a09ec413084604f45cfc6e90ca31cc43284b9d8b1616242234b9b94ce2a8c0eb89e0839b06b40e64b5b835a2d6a5ccc32f06a12e5e0b1809a972b04741f24b93898a13ca5c8c4c5037609221c9c41f01220e4a5c7c6b30ddf1bc43774b8d832a0d025c5c58702420b5a5c4c41b0662165c2fc4b878a3a030c1364b85810a027e0cf809e82bb143422385530a71056e0ad816f02b92e0e1e080ad01a12e0622881b496ff06cc025c04b16fb199c315c72b0c552dee26984fc96f3184c2e64b778e0219a2324c1030da61cec3244b758042025c0364b73834a00ac11381b696e30b840c04b6f8d7a1c0638d87008c47188c38b852c96db158407c829496d7116401883c106c12da628d859704dd1bee1dc80af01a11b1622d81b68c8703442ebc66b0e12190a280c0710d8a1ca431844fb8c9a1bc439240e189a213f206dc4d304b10046070801101b511fe27d85eb0a0102d623f84a2816702d40598180872713741c94257866a095a2eac5d50bce175a33bc41f072518a631486768cfb1cec38546278e5219f2079c0f30301188631086fa86e30dc431386808d8f1b1439486fc84a70cd412946278c4e1b1a338c7290ce11a5634a871b0cfd2d9e3768b658e1e18ea07ac0f701ea00725b1c0ef01da00725b0c32f069d2d7e2c6812907dd2d7603c809c96b7010c0e74b5988360dd41c9416b82d6058c2c182d90b5a1a8439d872c867f0c9c19f453d816e09b229bc53d086e14da5abca03044e2b0a5aac9fb14de088452d4b53844e28525a8c17102ee05625a7c17302f205624fac281058d06ce0d281b2937f06b421e826503a117b62f685e7024e0bb24dbcaf709d22bd24dac03b007e0602014c029136a008401289f4936b00a44df802b136900a60118029005e26da10fc21f044a296a5a6c1950679) (ReplayFast.packedGroup 6 0x16041f24c3b85e630fa04fc2f312c6177404f831906260c6c49c860d12be065419f86b30d561bbc5d08c3b18c320e462fc39b084930ee4b18903125e066461d409f813e316c4af4c5d984a30b262dc88d184a316649c82f317c923061ba83f0813f22342ee82f3062e0c344af809f1182258c497811b1072240c0338c250d09315e48d820d18ab07dc55e468583121a12627c3fb12b1230617988c103d2258c2ee831712060c34497895f184a0624305811b08461ba437786510282089c10c8c4e813f258c4af839b10720e544a18087013d313e34786a70e220b642f08b8509da246c0ec8244983b10241ba83808bbb0bcc4b385dd12be307449c8195189e314e5a68c2c989f258c626c39b072a20e44a18bab83322eaa60ec96312ce17744af82f3062a0c2c394c903125e12746268c1d12361ca441c8b4d189d31461ba8392989f17fc61f8b8a983b160c39584c503ee1c2c5d086a1183a07f2626c19b18970e6c1ca88390e5b2eac4a1416b8b0616b40b5872d174207f22eec96312ce17fc179888d0bba257c2038189084630b461f8939189312745fdcbfb1205311e38884f2988b1cd4621c6ef17a117764b180a3107213d61cd895e89df13d42ee84ee9883061c1174c3f8dd21bb438b870d0b5a1784278422f8c1a0cfa0f4c22f107207a44af8c3714cd08be0f4822f06320c6c481840f12be0c4c4978199187a12c41c08a8116a930f649c82f3032a240c307833f0d562e844b18c3b814a01d4042891b098a07dc0fe4c398c7a1aca613c60f067d08be117888d184a257a117c88d12be07a4051822f10711a165c58b9f028108be0c482f3186e30b449c8317061a240c49780670236050432a865116ca1a14374809b045e2e2c03d8495184d30de1cb839b12c630d64a18c3389620382618c4230dde1a3a617c1410ca21ba45e84c2d8c1e0cfc615cb8f084530a603d8388984f258c0708942984b10144a54c238e3214ba610c6b50e25307e60684248c9b19343594c1d82c60b6260dc11d0b02305e1cf83cc9827108c606c6ef0e21300626e825697f71ba438b86e70d420bcc184892f0236160c16c85ad03ea125411b4bf796ca19525fac58107992f8e5e88bd98b5a2f2638b86e88a472d9c04e41e98a4607a25acc1df14d91a6635986ef176d07a60f486988e7313445ac87390ced2ee60738102976b1acc3778407176d2ea633086e6972b04a44ac467983362e620f4c1e90cf22e0e0ce8b98970305b437a467990de23040f4867917312d7622c8c128cf3067c41c8049138907a64b382f303d219e449c4b4d8806252a39cc95906de1604372435189a213fa0f4c1e90e7223040dc831506160d0c4e28b9b06a220e44ccc09713f50d464978903014e2e14041891b04160d423a2ca650e87116453847418c021cf62038bd08e7322344b38739021e0f6415a895312be249429b894b01d6153c3008189080e2f4437586d70e7a0f2a39fc3b514691cf651483b914e11ce6446886f00221ce239dc4d304a9149e061851d04dd07a614d852703d11ce64cc8a288a4f259c29b894b0a4e29c2398c00d002a037a233c5ab08a616b2074c33101d1094619a825084cf0ccc13341a7834e119a397c335179104f60c4813c87c310541f044218c0e1082395c5ff17691ca60cd8bb88e4310545fb437180ae0dc238dc22517b11426196850886c30d4c1b0470f86a62ea233fc0310cfd1bc630d84fc8dcb10545ca46c5805e1b12371c1a517010d060188b82848f0c9c1a041fd865a091a0d4c1a903f907ee0d481fa8d6f06445ae44238826108a13fc32b04fd06f60d381bc84930cb4124427b865609ea122c32d048906d60d281b4836f06940db42638356098a1d0c32716990cf6193833c86770c9c19d4339864e0ce21aec35306b90d661a9835886af0d5c1d043e5882a0f921c4c41907110f7e20a83de8cb71adc32d46b58d6e1ad234ec6b70d391a4635b86908c7f1adc31f416d8de205b232bc6f10cad1b2e37886ca8d531bc4371463d8de218f2326c6f10c9919be354866e8c6b1aa431a462f8d5218ba005c6e5001518ce37286328da31b94368470d8e1e1c32346c70f0d191a1638786848daf1c8436b47178e621cba36fc7310dbd1a8e39886a28d071cc434146618e76198230fc73b0c3d1b7639d86dc8da71cec36946c98e761b22350c73b0d411c2638487168d9f1c6c36744cb8e56132a218c72908610f8e39483e28bcb1d042f247078e8a179237cc73d0bc91bd63a185e48cc71cfc2f246618e721792265c707099510c637a84308cbf1be4218416d8cc205b232dc66302d9189632f816c8c3f196c0b6400b8c4a002a1f1c61f00150b5e19482d685b30ca416c43cd882a0f8a1e2c41707890f2e20b83cc878f105c1e3438b882e0f2a1b9c41907150d561aa837297a3104c2104bb7832a30025d9c33117e919f6197867c974b06bc5f1468786621a1a5c6c47117492e2e0c98bb2970f183c5c64b6b86a62daa5b9c45716e52da60d88b6896db0ca45c540db866a036a5afc40d16bd095619a825484b70cd412d420b835e082a107c1af041d08360d7820c8a7b06c429e429386660a4a14bc333052d0a66199829885e30cc417842eb86620baa174c33105d1073e0d681ce839706b40e541d1835a0742108c1af042109a60d8826884db06c413641c9835a)) (q (ReplayFast.packedGroup 6 0x72635c12b030131a6094815897ab049c5ea4c4d898a01e436686c90c7e1a443858c4c98cf131403c86e70dda2e845b2870d189b2eec626809a98cb17a42f785d28e0b18d43824c6183fe08ca62ec1f7157115662ac85f898b713241c44c598b260bb428bc5170bf1315e0cd861b16c1314e26481fc989f066c5e94c4d844213c261fc4770c42199a389c19312bd08a639589390c16131461f8903045213c4385871317421ad45dd821d184d08a61148221184e2e8c5dd4c3f8c16018c61d84248e5729cc4b3819b0c16018c5ca8b8b0dda30ec386872b12052e5603183f507f22e540ac4c3b898a1b9c3768ba10e1a2eec27881f5186f125411c4c33860a180c19f4c25830a2f6403bc2ff00ed307e03c809a97b3101c3008422977b185460442ef83fe179c2f582ef02f22e125c9c6ed0e1a2d943738ba100f213145c9850903be0272437cb850be20bba2a6c48b0419018e051806281e71074079406380c6257a266c60316f5018e2668839072e250c031886f12cd018e2a6865909a22fec0318599063e049c5de8c590a9a13445fd893905e60fe45f24bbd8a9a13445fd893905e60fd45f24b7b867e254e2d687178e2e1ab2266c839099a257a492c0d701aa0072266c4cd1272183c0c982f311831ca4613486f8a9a1cb63098c328cbf07dc16c44cd8a9a018c30d83150616240c49784ff09a613322eec6350cbd15364b1895f0c16153403185dd063224e40ca82f3045e1ca6359869f8dde1092325c58d0c3f04a4460454d989a018a082cc1f09e1029e21280878c960412041c60b17b22e2a032c0670e59018e4af806312a6019430f83951286021c053819f18b501960328939111a06241798c5c80cb018c041896300ca0c344978613120612c427e8b7b099b133462b44d784a6096426b8210810722340c482f30106317449c4083911a182c34f861f010615340cf886f17320a6c159892501ca1ca46128b068e5306241fa842312961bac064872892a7258c31bc4b108fd187e4af883900c62ef44b18613186e20e40318bbd12c6184c25880e1128601ec0318bbd12c6184c209888d00ca240c033818501060bcc04d863716ca1a8437686b1184e24e4186854d125e21bc194811b0c3e038c07380e512a62494212856105660a542ec825d05ad2ef644682f300ca240c61284668f8311740198359036a1efe33786c28e5b01e40fb809b17761c565d086368d3f018c2f5861518751a160bd811280cb018c03284b308fd19363268104898303d414b4065814601920f4c08106e501961798963111a018c18b89391072061c4af8c2500c9018e4b3888d12be018c19289030982258c30d81e918310d1e2cb83f283d3101c3008347072e07a21a3c06703120bcc21186e90dda19445b283468a9b067415e8b988983101c17984671072067c26084c7872a1cb2260c2f3080e12743008189187e108a233c1890736019c5c586850dda058c5b2809a80c7018c158c65912c507ee2a780eb071501de2c1811b0652101c300818908261b9c37486a10ca21c5c16c82d7027e05042d685ab08ce013c2408507015a128437e8627015210c40fd82610a9a131c3304063911a259c4af840703120bcc0318939183201961cd8c2c80c73064184892f0b06046c1948337080e18040c484130106074c17987c10f7e0e6c3428b8b00c6019437386e90de61a84328871705b20b5c09f85ad177a119c2408507015a130403b869f0e2a14ac06482b115c5310e0788294898302a421882610a9a130433040778312104c3e087bf057a0acc437892501920394295865b0e2a01dc1f14c3980ce2832614c4c318512f3e19f8c3901352e160ff82568e6f308427847298792040a327c6dd0c9d196625a847e86a3196439b41e986a2250a04fc1210b0e0b62041c09f0106184c0f484b116f6246c5c2888d06260c6c207892f18c21ca44814b8592be0bcc6128b4d0106027c30984b109fa2dec48d84cd03d20c5c1868903041a24bc394c1f716ad020e394895f010624e40ca896705e6314a394cc4312be020c4b38729063e049c0518839072e250c5c283f507f23162394c2f312be020c49c81951886309c3558ba1013e259c25a872910720e5c4a18b8507ea0fe41c0837512b12e160418b848e532f3c042891b0e5207d411b4c4392be020c4b3888d080e2e16179895f169b2f9449c472980ea021c0fe84c91285029607882968107259c627872912be020c5a68b0681070c2c49783151206066c04f861b03d2257c17983f5010620e40c98a0d0432310a041c92f12062e14052891b010607dc1058abc8e53313c4b3888d0e523062630c20d1502129c1c04c438b061804205895902420b6462186a698b325642cb88c0989f027c4af80a310720e5c4a18c3d89a22fee30d84fe972f2f64211472992be064c30082f3080e108c37486ed0ca22d941a3806717f50d1e5cb8140813f0bcc4b187291272257c0ca809f0bf60cfc35986ef18c21ca44af809f068e1874189892f0636066461e4729868e257c04f896305e6185418a830b0e52259a624c12907e10d1e4af809f0bd6258c1a38c3b85e6223449c818918ba22341cd83951072250c62c80870cee0dd46274347911a257c04f861512ce101c0c485fb12c60d1c2118c4918750d1e04f834712be312c4b14c63892a0e121f2c11d0802) (ReplayFast.packedGroup 6 0x2d6c37d450182a600421aac50106a932ee31186be99730b341904cb780c2124c1bc407f816e144c137407d80fa01fc1f14b77876a2dda65ac2db063d32ce05b80dc98a7075c1ad40cf819e2d6e5ad852c810302046294cb187b614da657c30d042102e605c83a8993b141c056835f0d721b0c35f80a90c8e32725bdc6030b022dea656c19d05822e625f7c1ad03d5108620984030a4a10845f7856c88eb028423a4cab844606da654c31b0479329e04b8072994b0444085818086af079428280b106ae1a7a5e2c48104422f12651c281039d32862c785ce993f11940de49bd805600944de46658162098c33281b6993b1c24131834105fe14b2332c0a90cc91bde2bc86f6890711740198482993712042514c9985f223da608c5790a6d2dde608852c8c5700e40eb862a89432ddc250499f9906267a64bc4e908e91b8e0f286e28d2b0b3c34a46818d0218cc63d4c958a220eaa649c23d0466122c1094c9198ee06ca312c67b0c4913ee27d8102991f3184314850892d70a744b54c6f98de22c2607c3c1181d32362b380629917110429a4c89801a005406e4c8786620cd4368c49300c2084a1abc6d106ad1a7e01286e28d371a7c34d4c3f88a230fc3714b7d96fa06ca642c333065e0b0a368c6d10cd9320e1998335190311c402181d089fb11740198c80890713f40db405780ae120c1aa4c8198ee06da34ac001000606a434a826298ff0cc419a854c98fb0bdc49840718e0a01c263dc04f00e131e60da8c778cda1b041ae4c758b8a14da447c88511060be4447452b836e14ac639c7090cd531c62888bde98df31bc14e82a310c931be42c829f1169318626284f098b705cc0bc8154979f18340c88bce8a2f146c28b45ad8b0616b262cc25704b2080c0e084469897020462d4c3b833a0d22315c04d16fa06d21adc039004e0134315835a987304c42cb83ee920718044814c358abe0a62618c60107f2108a5b0c31516c10ac60c98397056130be07385450795309e20388e29833078453645e393b62ba40f28a6089d71bac376871f0e1a15bc2f184ea930b062408e83fb185d09fe15380e50a8e09fa4bfca11044e29b24beca07044e2982446c581111903060918154817b030405e818090af05645e981250421029e0c780a690ab0cc40938180909b21344c28857072e25fa426c84d07360e644be484d90aa0e544264c018432265a5eaca631412086455c4bc985ea027e0fb809e975705340594b9783ee0bd42c38121184e0b6435186ac972b122c1074b8586262f525b3c195184d192e204864a969b049c3434b0b8a2614e24b3c191177618345d086ab048d13d62c384f492c72d9c04d41c5811a071412c495f88be14d20dec039037920e626e88389297124410849438b0216b249cc2910ab609ba497c0b704d1240e5e88bc90b5505ae0fb816a911b18045cb48398122096227ac1f7177613d416c473987262a040cc40d9802a0362378c3750bce17ac1f881790ced0d461a8814089eb1a8c34444c7821e0042177c11d079908a608f82d6833f0c24177419981223002036c06d0c6a1b0a050c6210d75018e60c80a1033e131c27a888d12ce018c0cd89390606240c25a838480c7067c2638063125e13d4114895f072e250c26880a105fa0be44818939096a1bc2050c739033e06642638063169e028239cc4f512be20e44a5873912cd252e4af883903262e1449c8c270d661bbc4a58403176d24be5e9892e89eb258c27a88391616250c5d5819e961708a41ca895e898f067c031840f12be259c5a68b95098e258c5d8893906062c2a263c19f0332131a5cacb4d033e103c4b3895f045220e41cd8963172a24e41818c3912052ed61988c58972b08a40cf895f10720e6c4b1806318ad2d364af83f5169a2e160cf895f00c62e1462b8962970b066c625822896172e14481419f8146067c41c888d8452257c1cd89630e73184c585419f92ce257c446819f1272061c5da8c32833f257c39c80631762258c0cf84c7898e08a239cc88d10722e5439c8966985b19440a04b9589ea258c30d895f161708a41cb8c348e7313d44b1818504522c2c0b9895f072e180420389430e721b743738bd0961713d44b1861b00c62d8227ac4f5045125660ca8c2c8453028c114491b886a110429c486f8b160842277c70d09dd1c4e1cf83de8dcb012404e42b180f6026a114c229056113f63df835e8563240c031872a84530ac441c886f12be018c57889390452246c630892f05f21b92114c9390c1e2834389806300f208a44b189590c2612cc27e8239097e17c40fa85d303fa0fd46184959941a1c4c114896300c62bc44b384b51616169429b8b0c90df2234158893900c62bc418286e592ce018c25d823c856320e403182b10dca240c395caf114ce088c50646e580c6066c62b896314e6257c395891b05de24bc4b38b9517161b9c36e8b0712ce160c2058959129614dc09083cd161a0ed457c42b18dca0ac4446886f107130e60318b85896a08f2372c88d10721b94437cc3912050bbe17781ff16c205bc0b9886e8dcb223461d891b12be018c578860b111a283409d8b8b0dce1bb436e870d0dca250c26184f1092a08f2372c39309ba02441b78375170a256449785870dc930ee031895f15e2182c5068c3b02762e2a5d8c61b17612e462628b910c5213c2636c123024a))) (q (q (ReplayFast.packedGroup 6 0x17c42f384f8867703c4165413b8102312c365868e81a7183439b833a819b185c27f400381a6000c0664137826e04ec5194895880a0fdc44a4ac19422086456046fb88b61bea5abc195172d27b624689ec953b117454e427d854e09f20f4c4c903d12d562468cec881b16342064b4d8ac2324258cc47119f92b3e1898b4c95930cb45c84aab88d2111a549c49f16de0d62529cb090ace2c32513cb5513ae2d5c10c8a12915322a45298a2704322a4a53bc219159127be22e8bca83cf116401883c103cd1cfe4f7873f17d1296652c8a41077628d252cc3bf077a2c0a529c8a9159d231615088c49473182c60984f093db11ac67748eb94a6276a454c8eb13fa088452e489d913e22a4150889c93af2d5410d8b5693a72c644f381e514dd273e07383c6938f0f3c06249c393d62aa40ef8b22920f08bc6108a3883cf308c1ae41e3835e08d20eec2ab054a241a0edc45b163907560ed81d5139e270c0ee89c683ab079c0f181d513ad079e4e989ec83b7294c0f381db03c22962529caab14a6077c53b4aab83ca075c5554a9d88aa113c54e4b4388a2115c22e8b42958711ac0e649d383b2274a55dc46503b230fa557c02716b91d163a2845b08ba2c0a552c4e913cd14b6283852c93a329fc4f289d1138929fe53f8b5914a129fe0f281d7154929564f281e3138927be5f483b907822bea4e8c1e503b227424eac5050a59272652a89ef139207644ea4a55955e29fc0ef8a54955f075c0f28aae91d7086c55e404b83ca012a40bc81711d51efe1268d2a8097009402581b48a3b00c41e08b5c8187147406146e3804e33843df86e2843f087c5254ab99576086c532421f843e2b0c10b8a6e94972ae457b821b14c513ee15384fa817b02f41d44a4794960ed4523413f823a0fec09f4d3d8c1a091a69dca110ace285213dc54704f528e630684f08e7f1cfc51c4d39831a0402082c60b020923060ca860f118134c62a283c49a1311a468445f58bee17d424682131a6201640c049038a4a100c48145dd896a34ba2a1c1af046515062a085430bb91cf62fe873c8ceb0654212400b801619d2061c0c3075934de031882b055a1fd20afc45d02bd2df65be804c9a0f2e640b8829699f317dc2fa85f3053206046838cf88b5b101c2d64d078bee17d405d8d069a6301746984d3588d20db2699c51304d92dfe0128b7e9a6312341094d2f835e08da686c5f70bea09341278d0c96e317dc2fa8d231a2e2dc2696c00d001e024a16ec0bf05ba09a2695c48d041d34a61ec836c9a4f01740c04d25835e06c43ed8cff0f99348e246820c87470e8c28f4d2183260e5c21244fb81ca151c27d4d1f91020bdc47a4d1d852a0a4c07b81cc9a3706b40d882929837105c60d858109b31b7c37c44d589b2135236dc18f01921b6c5a44085835e06b40424d198572074268bc059041d311629288b68b5b31142d64c4991ee0ab442d440d881a312227dc4fb0ad9345630384249a2712bc23f4d1181f20a62075c0eb079507ae0df81ea9a1f063c0c58814814f182c0534c2b873e0f2a053c0e5014d1a6e0bb829884fb039413e43a18c1e30ac1d0427f8c0e063c34d827e9a1b135c0c04d0b85ca06022b7c547054e15ba684c36309bd341e05f81809a0b04c409583ac992303e414b4943806606d2356c71f0ad10d4618985d282bf00cc64841458dbe1ab20a1c11d06a2250a08cc14302be0512005c119001525061e0848291a730145d382529193250441b839712b9205e46982a11191204640b88111a070e5440a4d018812173267fc13105e133f602181cc99e715e41654975807e33ca4b7c96f072e25d2210c5470841135e0bc84d704a533ee0988129064533e616e826e99ef151c0728b8099eb181c0c7842499e70a1c0e74729832a1ca226bc2e100ba135a678c2e104211926324838a8e53183c39483a080e72414031852511f501be0df8296800301cc000806e921f0e5c4874085810a094a677c24d09bd098e28380ad04c511d623a835c998f02b46634ced849a0832332c50b0cc931665e38c588673064419c4c978896325a675c02d06b910862fe8420994f0084653488d87f22232647c4c5191d33a64bf8b1899970fec6654ce7805e06d264fc02d06bd306e1ff8c1a87c30ffc1f04c338c362e625ecc1df193d26f601989bc96bf061c61946c583122f6230fc40b0c3d06960d286c48743183c1d0441b88362d7a672c1b1035e338e18f8325024e0bc2670c44f0e1d1bee1dc86fa99bf11641af4cdd89ae082a041c40701052d860cd8b6084fb151c13e4cdb82520fba66cc5f30be2147c5f94cd58b22335266bc17702e2055a66ac1290746102c1f74cd3807a060260cc1e718310ce619c8ba30a1126264cf81d71311334628b826e8207063408144d589aa111a1b9c07b0732130c1b94ccf8bd617c42e64cad8c3232b2666c19b0699332e08e8cca827f062409f4ccb83120502664c6f30d6a2e1a37dc02f0df5331e28382608a6b144c29a4643805e190c0da497b91aa23741ca88de90a725ec4c1839710a5268605b80de883f107c20e8c0513412fae018835f0d7202a4056826104fe2faa662cc73036931e635e8701093d1a7e0f2869e979700cc63c40a181422f2a661c48b04211a660ca860f0d32091a660c48b0979256e201895a997f02dc1374cbd8ad21c7c33146fb8a0a) (ReplayFast.packedGroup 6 0x6c40d682b305260a442f48171069904562bf8115082a33da074c2bf1aed020e12d87b503f208d404180e90eca1fcc0c9839b0c162e4c62f40e983f208d43dd87b503f2020c3a9825b0c02064c1cd8b9317161b1461883f504b601e426281af047612542788ac90e2218f437280e90e9a1dcc3b187668e9b066c63440e98f921d8c3b5408383f208d410a87b504b606bc3a687910f26064c262839b01d21e24041876d03361e3461b8a388f1b0fd41fc8c690f19020e2c181af05fe30dc04140e987361d1c12d81b1034606bc6c080e90d8a1db23b1c1b1035a357a0fcc7850f2a1d8c3e183070ee206c40d78d810e75069e0fc81a68ec706b44e44235835e08d233ec19d0cf91d763ca87a905f61dc239dc7950f520bf43e146f3835a274216accf50dd619ec37986e708260cac2a3827d0cb61ea416a86608e47100c3ae42d3880a1d7212dc25b0f0a09de0d681ec84eb0b4c13a82771701096e3d281ad035e1cec3d2825b010a1fbc5cd87230ec60e5c3f34b9b835a2e6a3f7c7a5010a06b43f78b9b0e471e9412d8d970e461d826cbc7a504b60e6c1cc87e48e470e543ad44ef89de1c8a53bc79b0fc20bf43e6434f83220d3a12dc09109ba096a50eca77143936560d78bd4862306c40d783111765353e18b81af1a9d0bc609882f085830b0429b473d83121cf26c9c5710aee17e263cc42b18f136464a3839b105d2ffe3b887b507f61ec209bc13717fd363e17f893a85e306c40d7859705e119d63078674846b12d411a40eb8a9e03aa291c3b1160501ee03d83970a4634826c6c06703ee280a6c5c5f10ba136262ab82969b0f18045e84d85833a0ad430a830d0699360e1cf83cb02c22fd26b0c5ef0ba106562c181951ac113662a284d90e4103ae1cf80ea99930e6c2784675999219d26c0c30b1ac5086e55b8a6104362baa633c19318cd35fe55b8a610432281a304c6010c122e3c6904d7d8bd202925fcc2ff17f10d3e261834e9af7183427945ab8b02180c2d5494388ba250a6bcc55705250d6665d83589ac7049c1744c7d9ac631f26bbc619069535d644689d7892a275a0b5c2fd02d535ce0c9839b147135a61858d688dcb062c3724d718512073a5fbcbf7199535be0c981049adb130c0824ab5956a281410c8a5e9ad70ac438a80809ad317b4605471988b21c626b3c2b70695359631d883890ab065c42a4d63860a223a63ecc7d111d358617c89028d7b16fc2da85f8873b1af41ce4c15861e30526afc2b517e1357602f83789a17121424385f890030e6c4004c6b897212ac223491188222b32487c24b18d6330a145c28b1a15208e411890f1221236646c839711c9356e2e48384953b005c06e43ad8a220eb2545cb4315132a74545844b151135662988533088d355e18a8bcc81130cd4044805f0301328630a8ca08833185c20c4d4d891635326aac2311729303e22c8c0e965311642278b289aa700b4468c44f08ca11d2407c61309fd202e40782a11015231e46882a1118d35462f485f309fd353e25982349a9b330c106805904b1352e2688d349a2b103c1c24d11854a2472509c1931a291c6e38d8a6f0446284a670c5611a2102860508ce08d031a045e24d49963a28541108ac49a8f06fc12c462581ca189413e4d45857a30ea67ec11b05fe05024a9c61912a5082e105808b19f914ee21a84410a7531de2cc831e8ab300b422a8c7716e5107620e855884e3145c138490780222dba1a7c399120d037e05980dd01be04241a74cab88b632aa6a1cab715a20b3c56e465b8656039432d4d278c360d2a2a4c58f0a910986105820d002e0982662c6191a85327e10580591a4d319e3058c5f0736319a032c18500c90fa61f483a684c310ec220826f1a39063662288c2816302c41304103831a040a566c37d18460e1255cc1530479096e0d7825a9447155c14a49d598da055209ccab9159a2a2c10c8a22826f04dc4fb8139141101b6036870e8e330ed464f871913a924fe22d8cc513a90bbe1ff82ee8b2b176c2ec839f07960f3436f86d489b70cd426d85f888332fcc27f44178826106420b893e825f04bc2ca471786c60f7219fc717067d350e15b8ccc85db04c41a38be705d9350609882ed8b2e0bb24a9c2c1033a0d3220bc363082d187e2cb861e882f105c209894e8b2b04b400e433d92a60cf21a3c131068d127e2c88595088d06a62688676823f10ac24f40558c4e01540d4811f07c5098628582609a7f18541a54d2b87360e6449f43a1832a0e8267ecd230da219da677c5310a661352676c3330aae17e2066c4d3019926d64da81d092970b8c4a546cf89a6036c36782549933145c135452b88b614aa648c52500c5145628c85150bf12a161d88a84952f0ed454b46cf8112084235ec6cf0d79322e0c2830700ce0502603c58107fa16a2304c19106060cfa062c2ed018a165c2c983a68aa313240dd85088773154c2a88446848f185c60385510a6215f2081c0e70a8a182412386af07921b5c38f8103185e0ee42b64c5f8c16064c62f4c3f855a2e1a1d2c3a507e5308e244837888db11b42fc4c1381ae035419a8c0303020494492425b835a096a5f4c191120d2f2e0c8833e972f03c408945d78bae032a5c8c45f191612f25b7ca5915fa2c5c1e08a3a96bb10cc21d84bc96b323d464c8904828706141838067028528ce24384bc8e6f)) (q (ReplayFast.packedGroup 6 0x1acc35586b10c7a2e8438686b717761794010803909020884225846503be128c37e87030dfe189c338862d0c6618845e28bd9009a31ec23b811b04ea1892040c19300f2182c20984c50d9a1b2462686910c7e1c2c5dd8249013a026c63084f300720084240844b03be128c37e87030c4e19c43168633178a2f640268c7b0236196a032c07b00aa1d4c1b9806480af326c363805680cb006412d87e90fae0c5c18c830d0f3a1de403287ce80ab1d4c03d87b504b613140c98081020a015424e849504b6064c30586c5172606b469786e480ab127412d84c500f2182c04f813b188e096c03c84c5032604ec34782491776125c24c849d0c16104c0d683730d9a18fc04e809b03be00e402a81ed0e8d0156353801905e6096c19681a30042077c3408c7b0b0618c437a8055034d04ee24b849d03261bbc31e86cb1862027404d8021185201441aa409f80321de43eb83150f3902060b387b480f701ec040809f0f6a006409d814103d20c243d441e98fae1f341888710828300641798959080e0fec20287d105e20c443f6413b80320bcc3ba866505e20c243bf8777046a256204fc753010201ec3dd801905e606bc09d8141013e1dbc3bb877512b20bc411a877f096222a204fc19300320bcc12d809f03d2019c60f8b650dda1ac43628b670fc21f342c78d24813f006417983fb013e25643cd414184b6006417987a10fa61df403382f1030a307c3f58639023a19445ff814082771d4c040807b0032096c09d87a10fa61df403382f1061a061460f87eb0fe218e408e82350ca2322a09dc07b0ea6020400c82f3035e064c09d876f0eea0bc4186877b1aea1dfa09dc19304b604ec0f48067183e2d9437686c5043e1f3c1688d6a843f0064178830d0fd907a63cc82f10f3d04ee3ca809f83260064179825b00ce2fdc60f40818ea6020410a807b0f761ed409d8d4f013e1dc209dc07b027632e400c413b81021eec2598d2e813f068c3e187491849020604f807b00320bcc12d874b0eb61d843a78189023607dc040868f0d121bbc351865f0bb20b4c211409f80f6096c04f87e50f421df40fb818500ce020438a8c1e813f01ec166825b013e1dc4168879500ce35aa04fc25b035e1de46c6879c80f7006412d81af00f60c541858319013e1e8c62a87d4813f01ec3a987b500320c2c18a87a904b606bc04f8c550f39027e12d809f0d1e0a4c040409f8c021bbc690407b8f760064179825b00f61d6c3b0875916ce256435986cb18960dbc04f87230ec9027e00c825b06260c6c20687570e9e2d5c3af407b8032096c03d809f02ce1fc43f2831306361f4c3d081f7027602041b78689081a1a8c5e487ea82cf006417988c0813f0064179825b0fae1f84189831b0f9a1e6c0fb813b01020dbc344840d0d46027c3ed407b84b609dc3da8413032618040f487d7043e1f1c26481670f1601ec0d68a7e83d300641798b6712b21acc20186cb0fc607a412d427780320bcc12d82b10fba1f943018bcb0d562e842a882770f1d0ac600c82f31182064c00c82f304b61f5c16a87cd061e0bc43cd87db1862223437386ed17422d94040822105610b56166859905a9059e12d832d036206b467081670fb21f7c2a28ba914251c4612d87710f861eac5af86b30d9607a2372c1ed0f0110060208cd2828710040a1449380c2124c107408f811e007234ac193120514462e485111a0a1a1a23dc3991a0511e62f985eb0af9109e23d842708f111b6234846c8ccb0064188831b0ee90fbe1f78acc85af1ed41fc87b085ab0b5c10a82d48c5317c427f434b83120d2a2f2c4c51af5177619b8c7c85d7343417545ad99ca0062133c44504cd146630c8d6687d314641f4457f9312265a2a1c02b1955142e22e8742874b064469e412d825a0e9227ac23f04b6300a278c32b19ed0d2e30085ac85d712345b842678ab6099a174c19911a50b5e2ee879485ab0c7c00c42d184b61ea4149c1f70f29006612d81af00320a4c62e86e484fb048427a41e39406085c4fd401983c60064539827c852706c40d7801917661ea213ec1b1035e00645d987a90f560bd4372427996ce2e8c12441e384f2006425d81e304f31e540d881af00322ecc3ae8d94847713143058bbb0c52332211ac23b080e08d211dc77b07f21df211ac4010fd5006600c8d950dc900663e186e5042a00640d881af06060c1c53b8d630eed087e2bf85810b0634920fcc27902d9069e16b81a705b1059e0d881ad057635e208ac9630845020e28586950cc9006621c844300322ec42a184bd0f2a06bc10f401984b606c421c8443035e020c0fc87c3022a059c3e582351b021f1400c84bd0f2e127417e81f7159500660d881af046a360412d823f0032324a11ac7c3022a020c0fc81670a861dcc21c8443035e12f43cb83071495059e0fc8c57046a1dcc11d8796822b020c0b38d270f861eec2ff825b098a1d4c3da807903260e6c1a5861900c604546a28768822b045416a41678f86020c12d832d057a0afc14984c50bfe1d4c031876900f2151c0c584f1022a1ea42c182e902ce1794383868d0d3a2eec168827c85d3096c262807903160cb44d28cf6822b096c19681b1035e0bc417582e9022a1ec2278c7c309e21dc418386e58a861e52278c25b047e06c400c81af1b02324c39d42938f76315c11a87710f2a08ee1838d9483f3) (q (ReplayFast.packedGroup 6 0x1c0e47088c5119d02fe05f81808dff185c2be433d917a1ca445a4187830e180c19e46fd9b1e249a109c05d042515765a0855d167a1142267cc4900c5107623f84cf08f2091c2e380188697107414942ff85fe0d2a16fc2df04d5073601f81cc8de724240dd88f08db70aac03146498be2174a2edc0e7031e1b6c06485db0c9107760ee890d053a242a0e5c1b903960b364cf82cc8ddb309c43c42fb85f62212372c2f50602220a300c60117c5106630b8d510832117c2be46e3880a100c43f45e384f2178a081c2ad0205142e03182af055621921acc50b06b11b3650a8a7104322b12365ca9f15d229840ec8ade8d93012c33946c790fa21d4150887683b300cc23281d90799090e219824280bf017c0978378873b0e745d7445588aa0eec2d18a92844b2b74530822515d51b164c789ab044e265a200c40100c60aac68846bd94c627bc57746b7842e2af20f1cbd503c6088c10e8a5a8d63085463f86b08d6b2b74503822314c1155638d8a631412089c57b40fb8aaa03ea358c9a31802263a0edc45703b50a562af82948d2b157c621469189260df20bec05d19e105d60cd8c32822705d40be81128d1f181c2fe8986841b124410645978b2e33fa344c4b70952157a227c013089d0836171820c8d0b0ddc33b46298bce18a2318c0170125184e64081ec895b0a1414944a58bde0b7c14c425b8b7218c211fc4d3047e096c19a84a50c2612b42db86818abe0a4a12ac33504aa095c01d865e8ce70f5c69a46718c220b52332c4d3047e096c19a861707720a4a32fc2cd039d164e1de84508abb11441e08b40890f121c2c98446883b10742ae84468caf20ac3fa829f104d193622082108c7f0b8c18f427f80c6247c13f89468c7b1ce4602441f866a107c5d3463990960e5442843a3893e0e8a1f3c3e7196d18c62e18292834305440d0455f8abe156c22345738c2208fc12d857306763562316c94b0b9d18ae2c785ce8c4f353412a444f802e03ea168c2d1029a051c227462585c2183602e8cc28bf305e40bd84f5138e2e9a2efc5b70b820a4a2eccd29058d173e2ba857b052516b602c809281a32d6c068453f877215f2296c109021a0602295c3cf07b9145e2378d708a2b18442e7450588aa0e7438744fb9b22252223ac61b1811113e07d8180879b113c23a43c7850232021e2cc6d0301058637586e70dae1b741e283c70bbe05841e644f3905e1fd406487fc891f127c24744db94e22d4c58e44c988b6339a259c97d15d50b4e5068a6704322af2136c2d304d9123e247837887e3127c1f844a385ea230223bc1730d0911b619980f103010e9667a8b8f187d062e024818b055219341d2403f807e00ec0c0445d83ca1f02036c02700d90d061e083410ce6337a228c45108ba29341dd8a4488bb0ebc1d88a4888a3291c52744458b1e0c342e8444380ba060221cc19b024e0c2c0aa4423926a0c3449544019162018c15088b48097012c200441f809611b2209c04b1b2510360258c988113012c04443fb8096243a1f6c04b1a150eae025885486e7012c35e428b80960a2a06fc04b01bd0d860258ca486ab012c64f4271809609c219dc04b09b502f602580bc8643012c66843118096304a178c04b0a290b5e02589b485ab012c67642d38096145a168c04b17550b3e0258bb484a3012c12842cd80962f72158c04b175902ce02580b28527012c2fc41818096060213ccc1914a909de06484fa84eb0aac34c41218736235a03dc50500f5012e4cd898b0242262c4c989af012e26a4228804a82431b8c4d4404b931a2674090804a849300943154235809220ba117c0770e79087e15d82b907b907e60a984c683d3089c0af40d9802e0842006c00d01b106c60098d5481070b3c04141a7805614aa036c09700d9068e47e88ff07f224120b3c45b0a59050e155896a8137026c4bc414187f2251209dc3fd12a9048601c841e81c71cd435487330dae360a070c4a7095e111a04ec4a9096e0ee204dc3970732260a03dc45d00662dda02ac4590776168c65d8360804328ac1a3401b8de61d4c00d8021003206bc02a87950f8601ec3d5830d06320b443b88067140501ee03d860d0e5a1eea03dc3370f2a00641798bcb0d661aac32b86a100f61dc418e806705e21ec466587b480f71e5412d801906261ea45e4864b0f61015600d87c3097634ba00dc7530036196402a801b0042085412d8079070e006417987bb0f5613142ff8191045e1acc35586b50d522e845dd850901360c3c3d4858300f61ec4205837507021ed424a839b17d101ee12d832d036206b420a81210cc205b403d853f01c60a643d3409b8b3200641908771059a0bc41b883e50f61015600d878500320bcc18480550f52018c2c187b50d2a1eba00dc01904b6006c04e809b06161eec3ca82d1093a08ec3da409b813a166400c87bb0f2a0c8c3b885ff093a0bc40a187b08037006c04d82f105ad026e63b8018803704ec01081410136102c1ba812907da111400d83630755026e3d587b1032200641798b7b092a026c070414180321664192413b8b3210e422181af097a289c3ca409f86760a6204ecc3d0041026e30d85e70c2616b203dc1f90e0d01962c68d0080ab0afc5f740218ea600843d683970f69008600c82f304b60cb403d84c50f6a104c30580550ea601e40c9808100ca2fa45e78b6704f2) (ReplayFast.packedGroup 6 0x24d21d4c18f1ad904ae239812a85ef237433a88ce85cf1e443bd874884e3131c1d9424982b62f4c65f41bb923e251c48a88b709f6252441781bb0c16323a117c95d11161ef44b2892d0f7208ba11ac781117e22f440488ab098a35ba053c0a710ce08d445b424387760ebc54c41ef897614da0ecc75310060e6444841a989fa0eec54a418d8db6226a0a1c433087610f465f8694822722cc43982f7116903be07788b481e722d425188bc81df230445e40d989220b9c06c827081bf127c1f940db81be0f6c06d40df8cb2037a076c18d00c5037e31b847f01de07bc07680f301b607640cb80d70146006c25784a708861004197879b01be00f402dc05b06f903ce06d81d9032e03bc0ea80ed0146006c27080f3028e1eec1be852d0096016e02d892481e707640f781d509c21e4c3d7859281df036c0ec819701da2f840ab40ed83b2036c07e855308fe03b40a98c7503aa07bc3d789dd15421d141248a6281db11fc2a9846501b607645ed80ef01da044c0cb8be108ee03cc5cb840b06f60ea40d48d29048607c439f81430e05164e4e187b083bb004c66141d98cb2036c051801b08fe12bc253844308ca07c406d8593014613840ea81dd13fe282c50881d913f515f60718c0683bb07743cc80670d8d154e2c980da8a1f2824578809713b9110e2af80a4883b269c4f789968833016422142a79136018c15288f2848f02dc19041b18b2e124c1a340db854e036c6bc86170aae15f428980a3003605be20c847e81b7036c25a81f109c205bc153861709f2107406d821503e2349c1848b6103aa13843c140db83e2138406d816f85521b2a06dc47f054e028c00d832f1a4e036c20e82470aa6177a06dc47f1a4e0a9c30b8b99033605cc06d816f0646185c051801b1aa213fc20c857d09a2143c0d886728f8f16cc20947af8f5e226a3c3c8a50cea227a3c1c8c3116622f43c1878700ee21ca153c465054e07c4285445d93c2299c584845d15f10a9e30d81f108ca354415347c593ee025c51b4221947e28b411089f685ff20543fd881b05fe2032232c8eb09c2119456f8a9f1aa62ba2232c46514311f0e40f8675104111964dd8a17004e280423287c28f4b226c3d288c28f8728641e68a168f5f1ebc46147bb933e269c4d68d5313211ed60318935055a21aa3d8cb2313d62c7c554802711a1182645188e3119e2374409860911a91ebe18188b48f5b227c46088a486bb0d7463c83cc8f57233c34c88dc8f5306143fb47a78e3a15a23d2c30710e51e8e59289ef14e91e866bc82a88943115c25081b6874f0bc41d342a79a0e0a9a154c2a918dd1e7e1cb894683bb077444e479d859a07323cdc19d0c360d323ccc80b10311b6e36d88f680ef01dc312452f93ce271411389b88a5318f458c44298a5e10a429447978e663012050c46501410aa61548865053a218a154c2a9054624723cac147007d1e4e30d8ccc817702ec137443791ce0e6c40c420992560be44b040f5888210da062c0190412007407a80c4830f0ecc0c3460185fa18020d3ca211676069c5414791966e13f4548477b89fa2a3c1da8a94830f24cc494894d128e221c2ee8583080e061a0bbc4dd1a6905c60bb81708eeb0e4c602415182a2052c0c0455d89d228fa053c4fb014d11463c0874e855f233c3bd867511b90a9e03182af00c622c41538858817f04843a740bb817602fa1d9c55d08a20efc1d9476391661dd445e42af855e1d8a053c867128e247c05389488f1f23dc42d82a911351e3651382db0aa91e2e308857c8f132c9427e8a748f0b0c543a64781901222fc3bfc39b11791df639f88b68ef7237446f839b10251de64a3869912651dde52b815f15611dd646182ff10e51dce59d815f15291dc64648d2b105a0e5441a476f842a1db657c8a67161a250451b476b867625d4128476982ce2b42285c50b10b222d415680628ecf0b5432f42b18a660ac20e3c1c716311d9610a874e8ec70a944314761904634ac40e475f8666155c1f6453f8c2214fa340c3330d011d2659a83b11675080e40988a311be237463388ae838f080c0e3403380661d223acc01900c21d64540475d9a820de23adc8a5100e0e6c45343e786fe0f9c1c247298eb6233c39488dc8eb7232c46782f911c51d66062801c8eaf1ac42ef81e2886f10dc25e4135826a2bc2169c2d30e9d1d4e4498805072e225a23dc87b11da239417f88cc8243204446c881108f604823a7ca6709fa2be23a5ca1114da088c57a4749805a27ea09aca0d146e04d43a3caf915a62c341a08a368e872f9c39f41c7838e111a260c55f09811d0656f84fd14c11cf658c847105d104c6098841082e305c40aa4277830609da071c3fd01c51cbe00c89d48623065c18846e58dca347a1a0c031068102061cd8080810b021462c451b810a1cba16fc51b05bd1a3e302868e8c4b06243a044458c2a1112303c6071691038627580e08b2308c4312412d8b2204b2275c0a300350216042801a859b06e4166412b8c0a13aa062c12b01890a2e199828a8e7728c456f8a6112822bb2399c39316311cb65148a2d043227da391c37b091f123c1f7471581260602388ca651602089c505470d945228fc11389f68287050c4b482a512e5164e30d8b82852b2cc459683c114850a4614a81ad05210ece1d98593167d130668d84c08e1724d4435829f1241))))) (q (q (q (ReplayFast.packedGroup 6 0x8764fe8a5d043a29ea173c85b120223fc1d488f8859f1cac3b642ad887a156c68e42ab855a018a0f5c50b03d62f02152c2ab054a20f2156c913055a2182160c937055a21b2138c333050a0fb2117c6fb160907be1c9821e83772c1c4f18097141d067e3b88b0d160e0ec4582412f866209a206fc12f01bd066600e808f0d09029e053884682630d1430e412b871a0df2060cb6f055d01ee5868af900f62c12010c02104d5029e1ca884480bf157c132869b0d0d0036051813100be0af415a800d062a0c2418b84950eca18ec4e8847b0efe0bfa044c63b13a1017e051800d00be1d94118851a80bf04c400684eb062a0d0c1a28231065e0acc15f81ed0382010c23882e903320f4c1e883cf00220fb401a84b9014e0df402f8089091d00360518131001a30242f5812b021e030462d82cf02b50306098800d0256067c25d82c1033a0ad4099810f018209a43a3419f821e10e2095c131001a351415a82e702620034095895309761254031829b12a60ad46a28961117a24844ae854709de32444a3412b8262003415a829b181217ec6a28953097612540f78193084a09c4095819304a60854031822f1246067c21081ba8257064c21280630256094a138c193084a12ec24a806304a604ac4b241ef83de018a006c131001a09c428c82bf05cf18ec38a42cf86f619dc3b84271838e0032109c8890ffa0e6c44541c787ba02fe1b18770814f0f741b48c6b079e12ec1bd8411068e02fa006c131038e146400681310c322d8415f84bb092a0a6c31d8579014e094c1098a3707822be2129c253046907be4048837025607ba129c19f0ec507be3fe81ef106908ce27a825284272acc5a381df13e5071e25d800d0a6e1dba05fc537074604b42084085824230144e8400d8262003430c8b610021003600680bf097604c410a80850a6e018c1098947117a071c363421384261b1c0e38140842722dc4618c4508062c5a042c74d0021003609882b3065e08cc0f680850a7a24bc0cf89bf05ca00340cd803e810b04c415f84bb0a6e04c405f84ab097208cc008800f16c2066c3a68b4f034e17a42f380850a3e02e40ffc363159902fe25d801902620cbc10a801116c2066c0a4800f0bd2179c30c804b0a6e0f741e783d306d20d8c24f8c6b0126147c0cf892f05660a044e880be83df062421241c78a460eec38141c18566184a0d4cba704b1069e0ac8bd30425057e57d8b0307622bf2098c0a303de07d414d81a70262061c58c89d10df904c60af81a7097607bc245823108d2342426f836707220e341be85f707ba042c087811106c200d42fa872f0261069e0af85f3097607bc10a829b049a07fc26e81ed13a204842ec837b0eee069c2b285790e521e440d48a83167226f455d41a793a207b414d85370e520b2c04f8527021e1cfa0afc1ef035e057c0e08c870da212e40d3857b0aea173c5c4848706ca32da0e0c15f03de08c40d781a70aca15ec0c38b1913a2028409083650cee31ac0bc8059059e324a0c3c18703d9069e0f781f5034e2c644e8829b0df9069e10a81ed19020ae438b87710e9d061e15d8c8082bf12ec0f78231092a0a6c19a81ff0bb212e41bd818702be15e41ed85cf034e274441c8259024232dc5a7872907d609c20d3c2c30af615e42b281af042a071c28182f1034d057e0ff82150596043c0ad85dd02bd061e0ff8335042a07b40df81c1174a140c0c385650af60bc42bc81a7834e1b1c24884fa834f0b9c0d34187830e2e922ecc1ef0bb212e41c9848b035e085439189d1024219cc2b280a08ce7274409082c50abe19ca391c04308e2301469483d7059517661c981ed180a0f5c2ec470394ca2bfc0f289de8dfb22fc45a880912ce22aa0c3c29b0c3a14dc16382f1021e056c0c3452394e213f458144918922148c57d46738596027c0878b0b0ed917662388043072606fc2ec42d78e7a0ba468c421f83da0ae4640415f94c62bd44ee8aef03ca057a0f7c0a3043e15e40f7421f842a0b5c3b6851b03da1dc427d81990e7e32041e7821e8a371dc4381878085af08cc263810f02a6003c0a3814d0a3607b40dc899f007e0df433982d70dfa320216bc1ed0372267c1b282d68ce712e40dc899f003606640df81c1058e31ac391857b0ce60bc216bc2d70e2d146e08782cb042a12e428d874f16321c564e887808a370f5c28d470383322c644e846fd807e0a1c38a451b8e7a146a376c3cf1809146e28d843d05d1028657c8b0913c2028455146db95ea277457780a115411b2e0df81ec8d8f1a5436342d783da0aec16b434f92ee213c4b8834f130107260dc81c9133e1e5439846c794d6057c57e469594d62c4c0f289e286b72a844ee835b15dd15ae5df895e89df181423984ef0ad5069e34a81a709062abc54a4395872a0e6c42146959396120c4f845dd8bba1bf44474659873225b2027c459009d08be031812b045d023e045808e8c6f064c6b645938bd6362a2a9c5e91ac113861ca87fe813f027c16244c3898a130c45640d3898a034a096c12d04d1128e0838180893f053c0a48180801f003c54e43a387ba0e8c208447790ce24cc1d2894680db0f3c1d3404f809e01b21d1c4b907a20da41d18c6a848711dc1218a851519124627e824288ef2a6c54b8a8688cb2da466d414182822532219c3f712b50fce37688dc8493065c12442098412) (ReplayFast.packedGroup 6 0x42c02f85cb01160bac5b789d105d2080a02fc04101820f64087809f001a121401e801b0b262ef425b837b058a0b3c55587710f2e017c26e820b13a2078c3ad40c1808200f403082cb0b960c6448383dd06c6026c22e409f8082027c08883d9021e00f400680c10b82172c2db826f13a20ad45b78202856b107c12c426f859a2c6402182d70a2e16443b540c18082027c1ec810f007a003414d801b177a12a425b82c50abe0ccc062837313a2030204fc03d0082006c03082cb059217042db832f013d00f6020800d092a2d7401e85f30bd609bc08783d90222042c15a808b05d627441748234856b03f460482c5018a0b043a18298835314041be408b92ea0bac39e403d801a01045ae849504de0f6408581a902620ad41628325063e0ccc1d5803d174e0db458c808b094a35542568ce2856b0ad416941a9801a01045ae826f07b2043c24a82d3018a27440d442d38c7602240d4c1a9046909be020800d00c20b2c137800f098e0c2c1ee8cc306c61dc4169426f808200345ae849504de27441ee83cf06c61cfc46e88090242235431b88de84df010c65180f787ba0f0c1e783630e7e026c5868a6713c22c1456983571611027e34482928083006c020845f04de17cc2698bf30a262c6404f80f7059211d42e38cb081ef17cc670829901ee352a00ec035003909be020880f0a6d05464ef809714150106258804081bf352c27f40418082003408783d90222042c24a8d5101be05444e8826f013e2f9c3be426f865e2fec6a5804b19f60cea0a8c4710c762c6429482b5064a2e9c1d540df9aa203f423a82c5018a274404f87af17ce2a8453189dd15de1cfc62940c585022c64021873d0a5200d40624041801a125416582c9065e186c06f819b069a0c2c6a8862917f60fb426884d3163227440208d4b07a60f3c670815119aa09bc39f8501028e003c1f7426f91ba238c46d83f905e10546137863119f10106020803d009605440948d5d06f90d361658c5701bd0cee03188c3117222ec45b85fd192215142be40df898e0b2c164800d01be0f741b483cf0766125400d84af01c20cec670826513a20fcc178433b971a33645fd40df803600d4257837b01be0f72183c5f902a1037e1b4836b079e037a178c8671196237445188e31a1e160c30042e799b20f3c6a542c193a21ebc1ad424381f2090a155cd5907720cea0e8c2cd03a10a562fe85a8801b12d400642779a962fea121c2e90c2507065fd84d3038100361ca800d0485094e58783b5162d093e5b788b68487178c10a845081bf037c2084217849616b20a0cb1901b504ee0a0843302762582041c2170105088e1858c4e843b0c3465041ff8d621b120f5c48d049d07662fb86c8838f005c1fd41418282251a04dc853013618e20dfc00f198503e623881ec817f019c41f4093812602fc07c874a82ab1d4c0ec839b0ea613840ec4105912a10141fb880081370e6c04d40f983ca26e411189dc81bb299c4f78af8817f024c4f78aef0446282a049ca6314ca29c45358a5f0b4e0eec283835880c3018400881c7059d018603080dd059202fc08283dd0126056c3a6800f03fd024e07c832f092a103c20580f502aa003c5ef849f06c600f404980630ee209dc125807b161a274462241558336125421c815506c60494661827681bb02fc1ee8363179a00443b882ce817f041403082cb0a162b740318a6101ba088c503406f848627bc0af406183d60044030840f0aa6164c0828b4f14e6018c03782c701ba02fc3ab40dd84a60bc2037c061081e29cc5a88553020a074c06e806f17820f741b187710f4501be037869081bb04140df40bf9a8e1a4200ec01d06f901860f580bf098e018205fc061020a03d40f581d305560acc29e800f07ba037405f821d05290aae16381bf001e1b2c5ca41bf892a1c5c13b40dd9ad2330a030c1eb0022037408280f503d60df424483dd001e018415581e304a501865408493037e0d8c29e875c803b2a040308c3918460d9c00e42ab843a1e243c884cf0e9a068a06ec10501ea07ac0e9814f07ba003c06e853d017e0a5410e8cc30bda0d345e087a2852b241447d8c910ee503761ee83330d2602dc00883dd01ba05240a781bf01f2060438b8d2c84ef1dc410e82e683d7006c0f582ab04ee12dc30a85d1173a0da41ee4277855607ac0f982b3020a018c347815b04ee2dbc4a6888709f60a5213bc063120a216c44088fb11e6324413b4137826e2dbc44342ab83d607cc15983dd055616641b18771026a2c345068af914561c6458242ab87ba0dec0f581f30566041407a82ab0822008405f813485570cbc62d819b08720d8c05d82aa852b0c1c5978295080e251a129c901103a0e6c47f41eb84a607ac14d83f507ba1de41e7873e85571dc409a425380c62dbc27d847683d70f741b183a2820b003408282150e810416129800d020a0aac0f5410584a6003424a810505572f34008410580c61ed469b82ab0582064c262839b0209094e1ca800d097612541d28bcd0bc6094a1d2c395001a0854285873a8747018c3b88a5315c5013e56f8a07156e276c576804f15c50e5600681f280f701ec533439190ba19d442f40d981b20a4a1c6c2bd0cf90d960488360843b087435b8a1c85f71b9449382fb11ed093e1278d1685ff32fc29e80f107550bc642d88ff074a23da0dfc1bf1699)) (q (ReplayFast.packedGroup 6 0x132a138cb0d012e285208fc11f192d077e0ef88d084df141c320417f8cb61c9c2b740a18142337a041c4570105033e0568507019d01c60bf807083730ffc0dc418f8806063a10bc30d0a9102660c48098807700ec10b408983a60222136c44b06b909ae3ab8a26828710fc0a1425f8b020fe41ef42538146201a107c40b0f09063e0c78d8682d71064107412d8bfe05aa010ca2b00420d1c096424f94d6283c1138b148453161412f82288387111c0e1844283df07bc49d890505ea24c20f7c59916b20bf4181892680e301640f7405180a201c2034c069157505ae262849d02d508d619482348487113c20c4161873e0fdc0b08bb684770ca41ff82358b0e105426c421f8aae1e2a108c63316e900b6018802d13f10576149841312360572101c00d047907fe18d813683af12ec65441878522073c06d40398072075c0c341fb8b1e0d420bec17d02ad07de47d882f122a25144a4827d1251057e6388bdf0b1217320a5c15f0296094a0f7c94b03d60a4a0f2cc7b0e0a326a0edc1f7047507661918175063d071e07385948373047460b41ad8372267c0d682b083832b9c5188a0715be2b4433f8aec81f70b5407d40d18a0e02b406841658a8a16041cf8c2f0daa1b5c36f866302ca2fd20ddc5810e2506ce134826b002e19320d8c7a10a1506be2f28c2116cd06a62f5864883430a4c142840c833f00ac0d94187804a2df20bbc1af16c6084410784f5075504de207815a825f2b644ec81e514bd04ae4fd89b903ca284207cc40f0ba903de141805d030103d644480c910d5015e225805681c3051c25140df8aaa18340f140dd8a4a230a06cc5c71721033617d86bc818325ec17b40bb916a2f9445e405d80ba0b9432680ba817b24dc5f2895c8143116465d409b83b62a22041c481010502660c187a880df07fc1aa406d8de62292020c169013100f65608a6c803b00f4006801d00820f5c15d81ed030e320c060804302ee18aa020c01d007a0afc0068041063e0cc41eb82bb03da061c0508243180a0ddc126862c8083003401e801d07ae15ec2bc82bb057e074c0f681870142320c0218c0502ee0dec1ba806d00de033200ec01d008200f40e9836301b101061ee810b021e003400e8041172216ec22f85390a1a00f415c85c70179010604d83d9007a0ae406f80f903da090c64185910081026e00e809b01be170406e82c707ba158419983ed0bbe00f43658d0881bf007403083d9021e007401e8061057202841bd80de81bb026c00e803d03a60af453980610b96241c27d8af90f82299a06cc77101b9030631e86128137026c00680d9064a0c7c0938331003a2d7401e80c107b20102060c09b001a036418f801d0c3a00f41ee82c7018210d40f686cb079e0d8c4fa81b101ee06a4007837881b3007404d861d001a2d7407a803d00c20ae41ec810b021e158c05ec613014207b412183350086093406c80350eb1026e05e803d003a0acc15e83dd03da0f3c1b181b9033e219c04d827e817b003401e801d05660af4030813106860f7428083d30c2607b41e880bd05be0b7412840c1801a00745c88cc1097a28cc06040df82b604da066c93311f6253418186bc818300740068061058e09c467140bd866a2d7405e8035060d02f61bd832308220f3c1a340a7814e25bc1cd86588143184c3ba81ec812724840fd894e810b0c0c266401d807a00740668186803b00f40f68d130962006c00e853701090076049803d08e2038402181c1190618a46a884b1001a006c27f853701420d8c37883dd0082043c088810b043e0b5c0bc81c7017a0072050c47100861bb469480a0812700f423880e1038218a46a8837b01260f641e78c75014327d428f4093980a07bc1ee408589a60f1c02182e6809704bc136404183da010c1ee836d06ca087a01ec03d0af200f41ed803d0082321400683d70aea012c1618085190a0044050829b0126172c2ef814d028e04ac0ec4093812618445fe88bd116a22ec1fb8698814327442948b8d159d021614d8085012622f445a8a590d31024e25882ae810b1844050404b807a0f5c020829b012629cc45b8859117a22e42ed88728083321401e800d05360f5c2bd8085018201043d788090022143c0a68153028e012c0dd80df01ea0abc5eb815f02970eec1d78b10808303040078011010a0b0c01e857b0aea0f5c642800d008103164158699106901064e88c050e7a14a458c828701221efc0938b890302127c0a68040818300f400683d7010a15ec06087af058632142b2829b018a0c7c19281270266052c5b78609055e0d9c06f414b87ea06843d5804b0e7e0fa45f382d50e8e352c3c040c5818a1b6a060c2c3190a02864e88c050e7a14a40218b19018a13741718766810b00f42bd83d70aca0adc31d80a1002227440cd863b190a302c0a3804b05a209dc042838f0351028601e857b07ae0034049824f056e18ec2b2849501820d0c0a580851aca08d2042c0850141052e5fd84d11a9607640098cfb02962442060cc0b10121e942874093807a0adc044405f927a1e7c417404180821ebc35e404193a21a545c68093034500f601e845f00822c2c08583d9021e017c2e3800d177a14e416280c50a1a0a62020c04107ba0d8c04fc7710117299c4f08b0903ca037202fc041007a00345c8403d801a010401e809f08d2030408783d90222) (ReplayFast.packedGroup 6 0x105c0b6408d882e1c1a038c4170de9017620b866080b316f42d9827c809705c42e48cd68057043c0f9401f832e0b1c0bb4015970a2e5424582d1001d004e00a81f3002500560128d1480270054012801303ae29cc16a8a730146075c00988f7103a23fc5e18674802700540eb801314e600ac00f804b062605340a385c10b6e0ad4123805903020f54158805d1986353414780ac80bb35fc12b82b9036101660258313003e004c00a85c1048e00ac0eb8a7302f601646bf82d301aa017202cc059198501760bd804b0626007c00980150b82091c15a85b7028e053401580a3003629cc16980d709ea0ae45f8809d0801012e00f802b002a075c009806f00ba05ec051801b14e6078c5a786b50916016468b85bf1986092c0468acf124a02dc0258d890a1501be09380de80bb00ac009801f002a29cc35a82b100ba053c2a9878b0a1501761588159016606042da85bf05220f5464480fb07b9007e00f80150056075c00980a314e60bcc189814d028e01740c0806f01e206fc6bf84790a1501be24285f10bd606d40378d7f0a9a1b3c41c877103aa0cf2037c2b1055101760098147029a17c42f585f30056075c539817b03d601446bf82970f161002028c251057100ae00a80258146007200fc40f0b2500560eb801314e6005407c8313029a054c667801f144e009407080d501ae041c27a806e804b0b0c16586710c220b241438070803f004c07c8153002a075c051881d113623ec1038049021e216a00ac0f903ae29cc2cc81330626005400f8611031a29845768aeb140e00ac22d81e5156e2a0457080510169007e00a801302a62fb40eb8a73003e1e2c0c6401f83ae004c0a980150b9a16340af824115cd0056009815317da051c0a6831303ae028c00d8a73144e12cc3c5850b080203c42368261011a0c42009c137002617040d28a7303ae0c4c2f485eb0c22170c04d80a3003616640998cd704d6136c3868ce9049e32341df84b3058a0b2c139819702ae01bc0bc805d038a098c00f82430049004e00a81370626075c0518a730b3204cc0c180bb01a2103c66b81cb0a9a08fc00985f316aa137414c81210a4e08ba009ccc3002e004c2db82b50ce2353413f85170a1607020e5c40f0052060c00a8273034a136c012870c81a302ec00a81370626075c0cb80f105920b1c66181da8177060c00a8137034a289c2e5872d0d9a09cc0148025826e0c4c1798a730b3204cc45a88bd11662d9c35586a1004a034413783bf0175060e00a8273034a04dc18981d7026627440c18b55144e1b3439685cb00521a541df826f0bc60a040974183802a27440c182890bc5060e0eb81370626069400a89d103061664099825b056a026c12784db0e1a0efc014824283070a3413f827d04d6005c43740d195b628bc52f8ad708b60efc26486430cd608a43114025862622cc179825d0a4e2db420d88ba802b075c0ee81370b96072c2f881a5062629cc2cc8133043200941578b5500520054366803d0e5a09a422683bf01a22ad2012c1a5026e0c4c0eb8a730b32274401281570252135c1064025832e060c154802515da0efc518421999ae04cc51d8a6b162e283c37d8219161e2afc29382eb16aa065c0c181b115cd077616681cb834a04dc18981d7014613fc0e581dd0b72162c12a420d916a22f445988bb16ae22aa038c5ef041a01c412c4255834a04dc0eb8a73144e05f40cb8183055212ca0eec0a303ae04dc18981a509fe072c0edc40f0b99072e24a85b7056a072c4e88627117a202445f88b303b622aa0e5c1cb08de073c0ee8254834b04dc17981d7014629cc47b881d113623fc5b386b30dde069403188fb11fe183c13a83f71a4223f432588f8834b075c051881d081e226c2cc856507b6216c02489c113d227144f183bf085231cc0d242d58f1e0f6c0c6422f94ce28dc1178b0c84c703c413142bf857e07ca0b5c07f0a2626840b58cb3062632c2169c2a91446142a168c0d701aa2b3c5c282ff00b205da167c73716f100be01785d7036d0806051801b09ea08045b18180859b103c66741b5807e0aba0d0c2db034100964ed8a6115da009422d893f036a2b943358a2b0e121da2164c2c71295090e068812e840f081c4f140ad815a090a163c0ad08310576056815c834302b40d040f7815a03da070c0ad01c10176056805c839b02b40e64247815a091a160c0ad0f8d0af605683a6857302b43ce42b5815a177a159c0ad0695096e056825a856302b429642af815a197a01fc0ad007d0a4e0568412852302b41b94285815a0d82141c0ad06a909fe0568320816702b4059427d815a0a4a0c0c0ad030109de44f83a11149098e056819707890926056848d0f8d090647d88ff080a0fdc440841b11f9081e4f483bb13bd05ae4d082491965046627488a6820302b40b54041830a0464329865507922d94020810083cb00ac22b81e48407172c69f41ab840e08142604183832e066c161417f8146080a056c57f0839028605680ca80fb0f3c64a40538782116464e40378f8601243c3402388a6141c01180a116d614742d0859b0d721aec1a08c0f030602a4131811b198e141c05681ab078200c41a9807d05b21204218803702fe11842784037806e014c1f1407d8a8e0cac07280ad035600c41a986a50d4e1a8c33d871f02da1be45f5856f00fa1184271847d0482))) (q (q (ReplayFast.packedGroup 6 0x2ae400f4039821e007c6ab801f0146003400f830f04720f6c0098537003e049c01580d7032e028c00d8205124a00fc0ea80ed042a028c00d80fd15da10040d584490071007e01580d501ae028c00d8109003e043c009805107b60eac29b808f00ae016c513803b03aa018c30480dd09b5016e29b807305aa2bb202bc30b1875014600f810901aa035c0cb8057030213d41418a2701aa00ac084810f00b6035c0cb8057030213d4009831f00a202140a98283003e04cc03d80a50a6e01cc47d8ac716562ab45938a1b14f201b420181e4814b016c0098cad063d021649c80a480f7016c06a80d7005604240cb8057030213d40878013063e014465686791afa0a9a02dc02b0212065c06a80d700ae060427a82830026043c00f8c3b03de2b7451382d480af043c0a38c3b0252051c0a48013021e00ac0f7805705aa068c59040578252051c0a48013003e04ec042401f804a007c068802b01aa035c0848197028e060427a80130146006c047805716ba07340694057803e03440848197028e0604051801b02a6015c01f805a807b1b34646803c80af007c068802b01aa004c0ec83db02ea01ec0a980a30036038402b846501e21004257844281e32b9c6bf81a281c3165c5f8813b08022b9a028c14702a600ac0cb81c900a20732069c08b13a2048203dc4a7003e03440a980d501ae04240cb8147030213d4051801b002610ec244843507e214ec22082f300f6034c18581f681a7035406b8109032e007c0688147030213d422081530146006c21d8489086a0fc4009853b00f62454253808f05e612541a78949128e253441784c507f235ca00fc10901aa035c245801e81a300940cb834903c600ac16a801315ba07bc1ed856b00e62bb2066c93705f224b202ac455085e0152061c2bb043d012e268804a804f009c0ef40b787fa02da05fc29b036102ee27d808a81730c7c009831c814f2dbc1f4873e813b180c19f85aa810b2ccc53e8227143d020e08780110026304203dcb6f17be052a030c5af0105006605185cb0032171425d84a9096e12c4207807b0d12080c04281d3043e01840e18c4304ca0332042c5cb003201ec34484b10146171404280a5043e0182042c203096e12a42da85cb003216fc03d868106f612c425d80d10e6627b40f182d480f7172c069867d081e0dec20484b1096e12a425d80a301a200642df85b50b8a0fd42cc808505220acc04e82bd00f602e442680a70ec202ec0aa8d3b05422f9405f40b9872632040f88714810b034c20485cb0b8a16640428a0d161a2be438c8b05018604d41ec80b8810b034c1ec84bf0b96034c33e837b0962028c06883f5092a0384044808503e21dd464040858aca231c40b8d73010903862e580d30cfa0dec25884b70952028c06880190b7e16d42e280890a7e21341c9836703a207c421b881681bf182c5e88c0d09d9034e25884b70952028c2e580190b8a14fc03040d18b96171456f8add15da281c5948ceb0d8619bc2a18a60817705543b08301014d02be29b8c91148102b605184fa812f15ec09840718d2e01c2002c227000902163cc82a51032212414e8840810716ec13e4005812e115c0cf8b7f0cda0014108408187822bfa03fc29b03e611fc14d807f0c2e05d415485570ebe1bfc22f85570dfe028c00d862902de199428982ac80ff0a6c0ba850a80eb039c615406f985a02b202cc49d010900e653889e900722a9a02bcbe7169a28aa028c2230285012e051801b033100de0618510805f171c6ad40158146006c5f94013805e005405d81d70026028c5398037062633cc23f85e30096142c57180510242086c39c820a80970bcc00d85330a620b046778bc70242348c45487ac806f29cc00980bb005e33cc00a81d70146012c285822513b600dc028caeb0bc62ba423f811880970054308804b081e07ea025c0bb005e29cc0098cf30bc614c400a86110146006c29984f703ae226c459878101e500be0288137002617240288197002a075c0178a2702fa092448d402f802617240cb80510096015c0eb80150302048c09483ad01fa04cc1208a3b14d62c3c5a1802e80af05e462d85c902ad014620781d70212035c06a8197002a004c0b58acf00ae01440d48b4f02b204a40928c7100b2215c66e843b035a246a02cc5550482020a028c0150176075c00980a3003629cc17985bd0b6601640a38051097e0bac0c082330532289c04782d5113623dc037882100da0ce4478406f970e1aac5d0881d11de23e42a888f280af035c009816b159e075c05d810901aa065c00a80a3003629cc2cc85e90bde17cc63284f905e6051c0c0807509ea023c15c828313a2289c09082531146229444f88a71132228416a8277035e0fdc261808101a6259c02b8388802b00540cb80130b8e171405d81d714e6056c0ac8bd3024a01bc03f8cc305aa043c6a188f4802b004c2e385af0b76171405d81d70146006c539815b16a202bc16182cb0ce21d7c29885731ab2322400a8ac300fe30d2057c0130b8e17140ad80bb08be16bc2dd81d70146006c0ae800f090a02bc15585e3172a078c44d40af8026171c05d81d714e6142c2f186b5113500de01b8390805f02bc017408394d62c3c58a8abf15e6020c56b40bb9a2a0076051801d03e5008e20b8022816f105c0b240b5882e32f2059c4170cc502b620b865c8137) (ReplayFast.packedGroup 6 0x21ac065839b00f50046045801d0026004405680a501921c32019c01312c2009c0458013073601ba013c01301b50016002808b004a018453289c514da13a40138a5100662ebc35d8621132a2a2c14d803f04da0f3421385fd085a118c23080430a4201542cd852500be29ac04681f90d3a28a45f58a5f04f60a0404140438bfa26540128061053629c42b6871d00ba16742cf8a6b0dee298a01fc005011600940308a65138a29b4274802714a200cc5d786b90152074c0448b8d04e604bc0588a690dda0e1c4cc839c800b00940308005005200fc0608227008604ac4f74043804a018401f808b09d22a2c4ef87030d3e199c3108043084e166406185250095030e6088b0281830094030808b09d22a2c0db866d0cce1b043108baf0e06325c21584a0807f2bfc012806112fe13f200dc01b007d00be00d802e809b006c02640bd8036033205dc01b1201025e00d8096816f006c05e40a780360302052c01b0231028e00d81148133006c0864095803603b2047c01b1115020e00d89228103006c496407f8036246203dc01b10d901de00d895080eb006c4ae406f80362592036c01b12ad019e00d80a480a7006c49680dd073624aa025c01b1291001601280670096018422b8053000a27a4581808b0e1e1b0c0f4863503c2329c5768133098d0016041801b0bc607cc45f80610116001403640538036018450a8083025628440f9805b117d012e04585550a5e0184113845712fe04ac2748053010607e426d824f0b46012a033c06100ce277c5058b730cda18cc388808b194e04cc50589df01160014263807e80cf019c030855900c226e44f784fd0aaa07840fc897c80cf00cc030845300ce0d7c24183830d7e085411389d70aaa1c2454082db00f5019e1dd824f09f90196280838480c3274c53789ef1601017e5378a630b4a29c2029c1f30bc6013a020c5fd0a8a01d405b80e3180e1b4c27187a6806324d404580d70736006c49b4009827208841e08d48800f0f6c1eb801d002a0bcc007861100120cdc18c801b061a0c5c05d808b023201940178041000e00c2020c10701a2034c06e809f027e161c1cf864f05dd00c608c809905e6019c0188081129e21ac211804101ce0ca408d809500dd00c6033839b00be21b44a8811d038e2612017c8ff024202ba004c08b0012003c06183db0026005417980ad000e006c029802f006202f2029c70b005d001e00e800f0c220fd42e680530b1a001c08c403187360422004c08b07b6004c00e801505e6003c30880ad00360454086811900ca2744004821f053600bc003c0a3000d00be008801d017a0314082839b0101005e4a3892112aa03ac4a740158026003c00e83db07ae145400880a70245003e0078015058215e46bb40158a6614c407c8015002e00bc0d4400f8ae2003c00b80fb00c1003e00a8611001e00bc2e9400f801e15e40f985e3117e004c2d9858f022626dc07740158a6614c401880f9002a023a02fc869013e255c064839b00ce182c03b40318b620a4a007c5310a66003a011c0310045003e007805e80a7003c16740318062014a06cc00f01b1006600c821c816f17f405b407b940a01ec5074123811602b600d80ac82430e6c4804019804a0064222401d8116007400780250bc6043208fc615170501de09e816300ed00fe4b287b90f7a222c01f892c820b28f42ae808a80bf13ac02f40a38146041205dc0a3017502660518098818b028c06241198146084a08ac0a30ee1043605187808213028c32b4107814613ca07dc4eb19dd03e627584d481e7028c3aa40f181461d42076c0a30ff10386051882e81bb028c41440db814620ea06bc0a310550356051882681a7028c41840d1814620d2065c0a30fe902be051881c8157028c41240a5814620da050c0a31035027e051883280ff2b7c53281e113bd017e30b84f6809f006c45f404b8d3e010e27486690cce1c04310811e806b159c0f340238782008a00dc00f08fd005e04580a30ee2003e01281f3002e354425a802501b6050423880430c76003c1ec8d29021a310c5d3873d05161ce2007c4a7095e009431481410cca003a00bc629094e12bc051801b004a007406d8141006a11c4021863b0cca111c1338017009634a4007c4a7095e028c00d802501b611c42238043096a12c41ee852b07a60d8c00e8187039e14d413281d900be00440078cc303c601fc027408f8146027a042c2a90be6347423580be810303d44a3407d914a1274474407b8b46059a02fc08b0e7e017a03bc193022901ce2cc80ae80d7139460d404d90da0a8c491403b8a960e2a004cd651631001e1ff89548007191c00180310142001c1db8ad50c8e000c01880cb01560f04050800700fa2b6a003c62f0cde191c00183b70062032c00380ab001234cc026803b0502178a026c62f0cde191c00183b70062032c00380ab0012274401dc943009900260188647019600240018635018e00ec1e0803100d609c44f4404d8062013403e89cc807f06143128b9f007d01b655289e480b713a4045405786163312028cb5f028a0f9201fc40700ee019c67e403b93ee28541e08a0a80732c6c0408a3c803f0c540bf400d8072007c051800d046d00e600f80d501ae065c01c8201028e05fa01cc03b007e007c11880390da20e0201fc197003e00ec11e848b034d00ee00f80a3001a)) (q (ReplayFast.packedGroup 6 0x13c024801500de000c0c98083009a03940258087031d00260038063002a01bc001808b01460cdc0048305017a023c30f806d00960f5c0b080768013018c0038015001e01ba003c0110012001c03140098006002c018860f05e6019c00486b31795002600280bb00220c6c047800900050046037800b00620bcc007c0030c8a012a005c0050176019c0018309062e0c5400d40098dde181c025400380ea0006045800100c6000c1cd80a300160e4c1eb8917065a131400389610bfe002400780210126000c1cd800100c6028c00583d70726245c19684c5000e25842ff8009001e253c490854f0db21b5c34680b31776160c0fa85971255003e4a789210a9e255400b858100e1002600080630016002415b82bf0146026439981d48017000403180a300060e6c1ba800b0dc21b5c4aa83d707b6253c091839f001d002e001839b01460dd44aa836f0002018c00383d712c2253c091813b03750026004800100c60f6c005400980120294000806300060e6c01880a306de0dd44aa8051000e2582005c003073600040318947001203d443580110d562e8435786d707921acc052803103220c9c3d987b701460e4c48b84c500f214241eb894f01ce2ee40c5803b1a72026c14f8047008a06f408b800a802300240528003073600c4000806316be31044b082f30029002601180030736028c1ba89550002018c00481d712c2160409d836f128e0d8c4a7839f07be1b8436b83db001f253c4e7886a8013000c1cd80a306ea25540188191005e004c4b0813b0b020162001c0e10002018c001800701b5000e000806307ae000c04f80a318a202ac26280d108060dd40008009001e037430f834705da02945f382f3061206243128597005e1b9c37481f5093a2e843418245045a08ac03480de801f000c04f80d101460dd46288403001202ac0008063025a02bc10780a503121894374865117f20f6c083400980622f9417982f905da0372001c00100c60f6c06883fd0b020004031803f031e1bac37386d70dba000c1eb80d3037203ac39080a501aa015c06e400381a20004031803102c20f5c069400180120064013800100320024070800f013e028c2b28c9100e6003401f804100210006011836f003204cc004800f013e0344070801d01e603c43028565002614dc06d85811922009427484e5093a126424b80031362289405a85410001000e063802d076e2ebc12f86c30dba000c373818e804b16041fb8b45052a0edc39a86a904bd008e00e837e8033002407080d1001e027c00e80a50c0e1b9c36e801906de0dfa00cc0a307c200461b180d280130024007c01d01460dd41bf400981460d8c00783990736028c4aa894f001206442b289470032040c01f839f042a008c05283ff07c21c841b783710726245c5dd80110d15008e4a3833712aa065c00681ff182a258409d82091922027200cc39f0dc2004636b8d30801f0014017400980620e6c4a78955003a18142b28947073e00242908c9112c21854009821d014a014c1ff8235097e139427382bd169500261cd89470062253c2a289550c0a0024009896101c6301c24e801f11fd00261cd89470062253c2a289550c0a02941ff800912c2003c0088721046a1b8427386ac80230e6c4a78955128e0e7c2b28031003a24ac2118217003200dc1ee838d169611cc04c400f873625544a78947014a00244b0839f0a8a181427484e50ad208ec392892b0d2e30bc00b8d85007d00261ff85450c0a15942cc80e30a6e104460389b300d5001600e80090022003c29b83850aaa002428084db000a12cc004806100221c3402f804301fe14ba002ca27000a05cc10a855502f60b240f580090e220184008802b00aa14bc01284db004600a4386402b812e0682012c00900710016004800f004a0044015800900c2148400240258012155401280650e1900a60fc8c62804b14bc0048711001e0184008802501fe25f40148055004600ae29b84da8053289c2aa8009002208543c68cb5064606cc0cd80f6804b00240308011008500261ed802b00120074012805f09b500961ed8537003a00ac38683db0012016c2e4824f077a1c42004c01d009601840148025001200a408f85368053012c030849b00561c345138009033a016c07e821502160d1417582c7059200a40d080550066136c48d8caf0a6d00960158495093a25fc4be870d09b600d4388400980b608540048a27004a036401e8d7e801300240f985e3116d002602d821501720b8416d804b005603f414d80250222042c14280610e1a00a424d80550066136c48d8101001202440f689d1014d016e00e85548057007408784b300c225fc015827900b6013a01cc011001e14da019c04b093a033a007c0330af200e46bb82f30aee19e40078061042a178c0f9804f093a01f405088e310fe1b8c23340398066003c2bc82150aaa289c25983db0c7e32d414981f3017e0934042403380660f6c0084033806632b40308005024500ce26d871b0aaa018410a8325006612742d180b68013092c0804005892a1c44002805d0776002428084950aa9002624a824e800b017424a873f001200141e089c1092a0f9c04581050f8a0e1c2824005807228d44ef808b000a054456f84e901fe025202fc70d07821c4202ec49509b5015652f82271409010e438849d009500460458011007f) (q (ReplayFast.packedGroup 2 0xc40ff8c1500de065404040078266000c003808b0146019c00e8077001601b41ba82ed183a006a005c0090a8a012c00186070dce1b745d086eb0dae1014033808b072e028c00281b90e420f841cf85e106de0dc41e5839302d207f403f4009800e018c00480310a32001c03180090062254c03d806701d2) (ReplayFast.packedGroup 1 0x404580a306c60024001856507b9000e0258009000a02ec00183d9000e023c00f800d032e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18520 : (runProg 6 (evenMask 217) (s18520,get4 s18520 0) p18520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h70 h82 h88 h90 h99 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u98 := (R u108 (R u100 (R u99 Z1846 99) 100) 108)
  have u116 := (R u108 (R u100 (R u99 Z1852 99) 100) 108)
  have u68 := (R u108 (R u100 (R u99 Z1853 99) 100) 108)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s18520 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1052,(R Z6920 u70 70),Z1052,Z1052⟩,Z2358,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5074 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,(R Z7247 u82 82),Z1369,Z1369⟩,(R u49 Z2707 49),Z3524⟩,⟨⟨(R Z587 u44 44),(R (R Z5337 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1514,(R (R (R Z7529 u24 24) u88 88) u98 98),Z1514,Z1514⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3813⟩,⟨⟨(R u79 Z757 79),(R Z5844 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R u63 Z3127 63),Z4190⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4795 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1086,(R (R (R Z6994 u70 70) u98 98) u104 104),Z1086,Z1086⟩,(R Z2477 u44 44),Z3320⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z5200,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1401,(R (R Z7309 u24 24) u88 88),Z1401,Z1401⟩,(R Z2776 u38 38),Z3589⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1549 u90 90),Z7639,(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z2965,Z3861⟩,⟨⟨(R Z810 u112 112),(R (R Z6240 u24 24) u88 88),(R Z810 u112 112),(R Z810 u112 112)⟩,Z2107,Z3188,(R Z4298 u112 112)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4836,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1148,(R (R Z7094 u24 24) u88 88),Z1148,Z1148⟩,(R u113 Z2534 113),Z3412⟩,⟨⟨(R u65 Z450 65),(R (R Z5233 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1439,(R (R (R Z7408 u24 24) u88 88) u116 116),Z1439,Z1439⟩,(R u63 Z2811 63),Z3639⟩,⟨⟨Z695,(R (R Z5563 u26 26) u90 90),Z695,Z695⟩,⟨(R Z1631 u24 24),(R Z7765 u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z3019 63),Z3884⟩,⟨⟨Z950,(R (R (R Z6734 u24 24) u68 68) u88 88),Z950,Z950⟩,Z2156,Z3218,(R (R Z4415 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4952 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2595 49),Z3465⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5296 u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1481,(R (R Z7504 u24 24) u88 88),Z1481,Z1481⟩,Z2859,Z3737⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z1737 u38 38),(R u127 Z3063 127),(R Z4034 u112 112)⟩,⟨⟨Z984,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),Z984,Z984⟩,Z2317,(R u63 Z3238 63),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4770 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1063,(R (R (R Z6948 u24 24) u70 70) u88 88),Z1063,Z1063⟩,(R u102 Z2382 102),(R u63 Z3271 63)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R (R (R Z7254 u82 82) u98 98) u116 116),Z1376,Z1376⟩,(R u113 Z2732 113),Z3538⟩,⟨⟨(R u108 Z595 108),(R Z5348 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1528,(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),Z1528,Z1528⟩,(R u49 Z2927 49),Z3823⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2001,(R u127 Z3151 127),Z4206⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4814 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1096,(R (R (R Z7039 u24 24) u82 82) u88 88),Z1096,Z1096⟩,(R u49 Z2511 49),Z3328⟩,⟨⟨(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),Z5206,(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104)⟩,⟨Z1411,Z7332,Z1411,Z1411⟩,(R u102 Z2787 102),Z3613⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7686 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2988 u26 26),Z3866⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R (R Z2131 u97 97) u106 106),Z3198,(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,Z4857,Z158,Z158⟩,⟨(R Z1154 u24 24),(R Z7136 u98 98),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2541,Z3432⟩,⟨⟨Z472,Z5244,Z472,Z472⟩,⟨(R Z1444 u90 90),(R Z7437 u104 104),(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u63 Z2826 63),Z3680⟩,⟨⟨Z704,(R (R (R Z5569 u26 26) u90 90) u106 106),Z704,Z704⟩,⟨(R Z1653 u88 88),Z7839,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u63 Z3031 63),(R (R Z3919 u26 26) u90 90)⟩,⟨⟨Z964,(R (R Z6753 u68 68) u82 82),Z964,Z964⟩,(R Z2212 u44 44),Z3222,Z4450⟩⟩,⟨⟨⟨Z264,(R (R Z4974 u26 26) u90 90),Z264,Z264⟩,⟨(R Z1282 u90 90),(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 (R u99 Z2632 99) 113),Z3491⟩,⟨⟨(R u15 Z524 15),(R Z5309 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1494,(R (R (R Z7509 u24 24) u88 88) u116 116),Z1494,Z1494⟩,Z2871,Z3759⟩,⟨⟨(R u15 Z735 15),(R Z5601 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u100 (R u99 Z1799 99) 100),(R Z3092 u44 44),(R (R Z4066 u26 26) u90 90)⟩,⟨⟨(R Z991 u24 24),(R (R (R Z6805 u24 24) u68 68) u88 88),(R Z991 u24 24),(R Z991 u24 24)⟩,Z2327,(R u127 Z3249 127),Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1074,(R (R (R (R Z6956 u24 24) u70 70) u88 88) u116 116),Z1074,Z1074⟩,(R (R Z2397 u106 106) u112 112),(R u127 Z3291 127)⟩,⟨⟨(R u79 Z346 79),(R Z5168 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R (R Z7274 u82 82) u104 104),Z1388,Z1388⟩,(R u113 Z2744 113),Z3543⟩,⟨⟨(R u108 Z610 108),(R Z5412 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1535,(R (R Z7556 u24 24) u88 88),Z1535,Z1535⟩,(R u113 Z2946 113),Z3831⟩,⟨⟨(R u15 Z766 15),(R Z6054 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u99 Z2022 99),(R u127 Z3162 127),Z4242⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4820 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R (R Z7083 u24 24) u88 88),Z1111,Z1111⟩,(R u49 Z2524 49),Z3372⟩,⟨⟨(R u1 Z426 1),(R (R Z5222 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1420 u26 26),(R (R Z7355 u98 98) u104 104),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u102 Z2793 102),Z3617⟩,⟨⟨(R u79 Z660 79),(R (R Z5531 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7717 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2992,Z3875⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6565 u98 98),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2142,Z3209,(R (R Z4402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4885 u106 106) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1174,(R (R (R Z7174 u24 24) u82 82) u88 88),Z1174,Z1174⟩,(R u49 Z2545 49),Z3452⟩,⟨⟨(R Z484 u26 26),(R Z5264 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1464,(R (R Z7489 u24 24) u88 88),Z1464,Z1464⟩,(R u127 Z2840 127),Z3704⟩,⟨⟨Z713,(R (R Z5574 u26 26) u90 90),Z713,Z713⟩,(R Z1657 u88 88),(R u127 Z3045 127),(R (R Z3993 u26 26) u90 90)⟩,⟨⟨Z969,(R (R (R Z6765 u24 24) u68 68) u88 88),Z969,Z969⟩,(R u108 (R u99 Z2223 99) 108),Z3226,(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5041 u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1287,(R (R (R Z7214 u24 24) u82 82) u88 88),Z1287,Z1287⟩,(R u113 (R u99 Z2636 99) 113),Z3498⟩,⟨⟨(R u79 Z544 79),(R Z5323 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,(R (R (R Z7515 u24 24) u88 88) u104 104),Z1499,Z1499⟩,(R Z2883 u24 24),Z3763⟩,⟨⟨(R u79 Z743 79),(R Z5733 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z1894 u38 38),(R u108 Z3100 108),(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z6841 u68 68) u98 98) u104 104),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,Z2345,(R u127 Z3254 127),(R Z4718 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z6979 u70 70) u116 116),Z1082,Z1082⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3297 127)⟩,⟨⟨(R Z374 u24 24),Z5193,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1393,(R Z7282 u82 82),Z1393,Z1393⟩,Z2764,Z3575⟩,⟨⟨(R u15 Z620 15),(R (R Z5428 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1542,(R (R (R Z7564 u24 24) u88 88) u116 116),Z1542,Z1542⟩,(R u113 Z2955 113),Z3848⟩,⟨⟨(R u79 Z786 79),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2040,Z3177,Z4266⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4824 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z7089 u24 24) u88 88),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,(R u113 Z2529 113),Z3393⟩,⟨⟨(R u65 Z441 65),(R (R Z5229 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1428,(R (R Z7400 u24 24) u88 88),Z1428,Z1428⟩,(R u102 Z2798 102),Z3632⟩,⟨⟨Z690,(R (R Z5540 u26 26) u90 90),Z690,Z690⟩,⟨(R Z1627 u24 24),(R (R (R Z7751 u98 98) u104 104) u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R Z3015 u90 90) u106 106),Z3880⟩,⟨⟨Z917,(R (R (R (R Z6717 u24 24) u68 68) u70 70) u88 88),Z917,Z917⟩,Z2146,Z3213,(R (R Z4409 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4923 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R (R Z7185 u82 82) u116 116),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2549 49),Z3458⟩,⟨⟨(R Z506 u90 90),Z5289,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1471,(R (R (R Z7498 u24 24) u88 88) u116 116),Z1471,Z1471⟩,(R u127 Z2849 127),Z3721⟩,⟨⟨(R Z721 u70 70),(R (R Z5579 u26 26) u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,(R (R Z1733 u36 36) u38 38),(R u127 Z3056 127),Z4006⟩,⟨⟨Z974,(R (R (R Z6793 u24 24) u68 68) u88 88),Z974,Z974⟩,(R u108 (R u100 Z2277 100) 108),(R u63 Z3232 63),Z4530⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5066 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1361,(R Z7237 u82 82),Z1361,Z1361⟩,(R Z2672 u36 36),Z3508⟩,⟨⟨(R u79 Z557 79),(R (R Z5332 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),Z1504,Z1504⟩,(R (R Z2907 u88 88) u116 116),Z3774⟩,⟨⟨(R u79 Z748 79),(R (R Z5819 u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z1923 u97 97),(R u108 Z3113 108),Z4158⟩,⟨⟨Z1038,(R Z6900 u70 70),Z1038,Z1038⟩,Z2351,(R u127 Z3263 127),Z4748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4764 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,(R (R (R Z6932 u24 24) u70 70) u88 88),Z1053,Z1053⟩,Z2360,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5103 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R (R (R Z7250 u82 82) u98 98) u104 104),Z1370,Z1370⟩,(R u49 Z2719 49),Z3528⟩,⟨⟨(R Z588 u44 44),(R (R Z5338 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1515,(R (R (R Z7530 u24 24) u88 88) u98 98),Z1515,Z1515⟩,Z2912,Z3816⟩,⟨⟨(R u15 Z759 15),(R (R Z5847 u106 106) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u102 (R (R Z1975 u70 70) u98 98) 102),(R u63 Z3128 63),(R (R Z4197 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4796,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1093,(R (R Z6999 u70 70) u98 98),Z1093,Z1093⟩,Z2478,Z3324⟩,⟨⟨(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),(R Z5201 u106 106),(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104)⟩,⟨Z1402,(R (R (R Z7313 u24 24) u88 88) u104 104),Z1402,Z1402⟩,(R Z2778 u38 38),Z3591⟩,⟨⟨(R u79 Z645 79),(R (R Z5518 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1551 u90 90),(R Z7640 u116 116),(R Z1551 u90 90),(R Z1551 u90 90)⟩,Z2971,Z3862⟩,⟨⟨Z811,(R (R Z6294 u24 24) u88 88),Z811,Z811⟩,Z2121,Z3194,Z4310⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4851,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1150 u24 24),(R Z7121 u104 104),(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u113 Z2536 113),Z3417⟩,⟨⟨(R u65 Z452 65),(R (R Z5234 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1441 u90 90),(R (R Z7409 u24 24) u88 88),(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u63 Z2814 63),Z3641⟩,⟨⟨Z696,(R (R Z5564 u26 26) u90 90),Z696,Z696⟩,⟨Z1644,(R (R Z7766 u98 98) u116 116),Z1644,Z1644⟩,(R u63 Z3023 63),Z3885⟩,⟨⟨Z952,(R (R Z6748 u68 68) u82 82),Z952,Z952⟩,Z2189,Z3219,(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨Z249,(R (R Z4966 u26 26) u90 90),Z249,Z249⟩,⟨(R Z1260 u26 26),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2596 49),Z3467⟩,⟨⟨Z512,(R Z5297 u106 106),Z512,Z512⟩,⟨Z1482,(R (R (R Z7505 u24 24) u88 88) u104 104),Z1482,Z1482⟩,Z2860,Z3739⟩,⟨⟨(R u15 Z732 15),(R (R Z5584 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u100 (R u99 Z1796 99) 100),Z3068,Z4038⟩,⟨⟨Z985,(R (R (R Z6802 u24 24) u68 68) u88 88),Z985,Z985⟩,Z2318,(R u63 Z3241 63),(R Z4622 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R (R (R (R Z6949 u24 24) u70 70) u88 88) u98 98),Z1070,Z1070⟩,(R u102 Z2383 102),(R u63 Z3272 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5112 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R (R Z7255 u82 82) u98 98),Z1381,Z1381⟩,(R u113 Z2733 113),Z3539⟩,⟨⟨(R u108 Z601 108),Z5350,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1529,(R (R (R Z7550 u24 24) u88 88) u104 104),Z1529,Z1529⟩,(R u49 Z2932 49),Z3826⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2002 u35 35),(R u127 Z3152 127),Z4210⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4815 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u24 24),(R Z7042 u82 82),(R Z1098 u24 24),(R Z1098 u24 24)⟩,(R u49 Z2514 49),Z3352⟩,⟨⟨Z406,(R (R Z5208 u26 26) u90 90),Z406,Z406⟩,⟨Z1412,(R Z7340 u116 116),Z1412,Z1412⟩,(R u102 Z2789 102),Z3614⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7687,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2989 u26 26),Z3868⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6394 u24 24) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R (R Z2133 u97 97) u106 106),Z3200,(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4876 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1167,Z7159,Z1167,Z1167⟩,(R u49 Z2542 49),Z3434⟩,⟨⟨(R Z480 u26 26),(R Z5251 u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1446 u90 90),Z7442,(R Z1446 u90 90),(R Z1446 u90 90)⟩,Z2829,Z3686⟩,⟨⟨Z707,(R (R (R Z5570 u26 26) u90 90) u106 106),Z707,Z707⟩,⟨(R Z1654 u88 88),(R Z7840 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u63 Z3035 63),Z3978⟩,⟨⟨Z965,(R (R (R Z6757 u68 68) u82 82) u104 104),Z965,Z965⟩,(R (R Z2214 u35 35) u44 44),Z3223,Z4458⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z4975 u26 26) u90 90) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1283 u90 90),(R (R (R Z7211 u24 24) u82 82) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2633 113),Z3493⟩,⟨⟨(R u15 Z531 15),Z5310,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R (R Z7510 u24 24) u88 88),Z1495,Z1495⟩,Z2880,Z3760⟩,⟨⟨(R u15 Z738 15),(R Z5636 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,(R u100 (R u99 Z1800 99) 100),Z3093,Z4102⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z6818 u68 68),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,Z2338,(R u127 Z3250 127),(R Z4694 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4777 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R (R (R Z6957 u24 24) u70 70) u88 88),Z1075,Z1075⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3292 127)⟩,⟨⟨Z349,Z5169,Z349,Z349⟩,⟨Z1389,(R (R Z7276 u82 82) u104 104),Z1389,Z1389⟩,(R u113 Z2745 113),Z3553⟩,⟨⟨(R Z612 u68 68),(R (R Z5420 u26 26) u90 90),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1536,(R (R (R Z7561 u24 24) u88 88) u116 116),Z1536,Z1536⟩,(R u113 Z2947 113),Z3832⟩,⟨⟨(R u15 Z767 15),(R (R Z6064 u70 70) u98 98),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2027 u104 104),(R u127 Z3163 127),Z4250⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4821 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z7084 u24 24) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,(R u113 Z2525 113),Z3378⟩,⟨⟨(R u65 Z434 65),(R (R Z5223 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R Z7382 u104 104),Z1425,Z1425⟩,Z2794,Z3618⟩,⟨⟨Z671,(R (R (R Z5535 u26 26) u90 90) u106 106),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7728,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3002,Z3876⟩,⟨⟨Z887,Z6697,Z887,Z887⟩,Z2143,Z3210,(R (R (R Z4405 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4886 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1176 u88 88),(R Z7176 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2546 49),Z3454⟩,⟨⟨(R Z485 u26 26),Z5265,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1465,(R (R (R Z7494 u24 24) u88 88) u104 104),Z1465,Z1465⟩,(R u127 Z2841 127),Z3716⟩,⟨⟨Z716,(R (R Z5575 u26 26) u90 90),Z716,Z716⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3049 127),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨Z970,(R Z6767 u68 68),Z970,Z970⟩,(R u108 (R u99 Z2224 99) 108),Z3227,(R Z4498 u112 112)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R Z5059 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1341,(R Z7216 u82 82),Z1341,Z1341⟩,Z2665,Z3501⟩,⟨⟨(R u79 Z545 79),(R (R Z5327 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1500,(R (R Z7518 u24 24) u88 88),Z1500,Z1500⟩,(R Z2884 u24 24),Z3764⟩,⟨⟨(R u79 Z744 79),(R Z5736 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z1896 u38 38),Z3101,Z4138⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R Z6868 u68 68) u104 104),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,Z2347,(R u127 Z3257 127),Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,(R Z6981 u70 70),Z1083,Z1083⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3299 127)⟩,⟨⟨(R Z377 u24 24),(R (R Z5194 u26 26) u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,(R Z7289 u82 82),Z1394,Z1394⟩,Z2766,Z3578⟩,⟨⟨(R u15 Z621 15),(R (R Z5429 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1546,(R (R (R Z7565 u24 24) u88 88) u116 116),Z1546,Z1546⟩,(R u113 Z2956 113),Z3854⟩,⟨⟨(R u79 Z787 79),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2050,Z3182,Z4270⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4825 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1127 u70 70) u82 82),(R (R Z7091 u24 24) u88 88),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,(R u113 Z2530 113),Z3395⟩,⟨⟨(R u65 Z446 65),(R (R Z5230 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1429,(R (R (R Z7401 u24 24) u88 88) u98 98),Z1429,Z1429⟩,(R u102 Z2799 102),Z3633⟩,⟨⟨Z691,(R (R Z5541 u26 26) u90 90),Z691,Z691⟩,⟨(R Z1628 u24 24),(R (R Z7753 u98 98) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z3016 u90 90) u106 106),Z3881⟩,⟨⟨Z922,(R (R Z6719 u68 68) u70 70),Z922,Z922⟩,Z2153,Z3214,(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4938 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,(R (R (R Z7188 u24 24) u82 82) u88 88),Z1181,Z1181⟩,(R u49 Z2550 49),Z3460⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z5293 u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1478,(R (R Z7500 u24 24) u88 88),Z1478,Z1478⟩,(R u127 Z2850 127),Z3722⟩,⟨⟨(R Z722 u70 70),(R (R Z5580 u26 26) u90 90),(R Z722 u70 70),(R Z722 u70 70)⟩,(R (R Z1734 u36 36) u38 38),(R u127 Z3057 127),Z4018⟩,⟨⟨Z978,(R (R (R Z6794 u24 24) u68 68) u88 88),Z978,Z978⟩,(R u108 (R u100 Z2288 100) 108),(R u63 Z3233 63),Z4534⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5070,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1363,(R (R Z7241 u82 82) u104 104),Z1363,Z1363⟩,(R Z2673 u36 36),Z3510⟩,⟨⟨Z562,(R (R (R Z5333 u26 26) u90 90) u106 106),Z562,Z562⟩,⟨Z1508,(R (R (R Z7525 u24 24) u88 88) u98 98),Z1508,Z1508⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3794⟩,⟨⟨(R u79 Z751 79),(R Z5820 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u102 Z1958 102),(R u108 Z3116 108),Z4170⟩,⟨⟨Z1046,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z1046,Z1046⟩,Z2352,Z3264,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1057,(R (R (R Z6946 u24 24) u70 70) u88 88),Z1057,Z1057⟩,Z2361,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z5104 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,(R (R Z7251 u82 82) u98 98),Z1371,Z1371⟩,(R u113 Z2727 113),Z3531⟩,⟨⟨(R Z590 u44 44),(R (R Z5339 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1516,(R (R (R Z7546 u24 24) u88 88) u104 104),Z1516,Z1516⟩,(R u49 Z2920 49),Z3817⟩,⟨⟨(R u15 Z760 15),(R Z5869 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R u102 (R (R Z1976 u70 70) u98 98) 102) u104 104),(R u63 Z3137 63),(R (R Z4198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4799 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1094,(R (R Z7000 u70 70) u98 98),Z1094,Z1094⟩,(R Z2479 u44 44),Z3325⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z5204 u112 112),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1403,(R (R (R Z7317 u24 24) u88 88) u116 116),Z1403,Z1403⟩,Z2781,Z3593⟩,⟨⟨(R u79 Z646 79),(R (R Z5519 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1552 u90 90),(R (R Z7645 u98 98) u104 104),(R Z1552 u90 90),(R Z1552 u90 90)⟩,Z2977,Z3863⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6359 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2128,Z3195,(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨Z146,(R Z4855 u112 112),Z146,Z146⟩,⟨(R Z1151 u24 24),(R Z7131 u98 98),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2538 113),Z3418⟩,⟨⟨Z455,(R Z5240 u106 106),Z455,Z455⟩,⟨(R Z1442 u90 90),(R (R Z7410 u24 24) u88 88),(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u63 Z2815 63),Z3661⟩,⟨⟨Z697,(R (R (R Z5567 u26 26) u90 90) u106 106),Z697,Z697⟩,⟨Z1645,(R Z7768 u98 98),Z1645,Z1645⟩,(R u63 Z3024 63),Z3886⟩,⟨⟨Z960,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z960,Z960⟩,(R (R Z2210 u35 35) u44 44),Z3220,Z4422⟩⟩,⟨⟨⟨Z258,(R (R Z4968 u26 26) u90 90),Z258,Z258⟩,⟨Z1274,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),Z1274,Z1274⟩,(R u49 Z2598 49),Z3488⟩,⟨⟨(R u15 Z518 15),(R Z5307 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R (R Z7506 u24 24) u88 88),Z1490,Z1490⟩,Z2862,Z3756⟩,⟨⟨(R u15 Z733 15),(R (R Z5585 u26 26) u90 90),(R u15 Z733 15),(R u15 Z733 15)⟩,(R u100 (R u99 Z1797 99) 100),Z3071,Z4046⟩,⟨⟨Z986,(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),Z986,Z986⟩,Z2319,(R u63 Z3247 63),(R Z4634 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4772,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1071,(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),Z1071,Z1071⟩,Z2384,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5113 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R (R Z7256 u82 82) u98 98),Z1382,Z1382⟩,(R u113 Z2739 113),Z3540⟩,⟨⟨(R u108 Z604 108),Z5371,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1530,(R (R (R Z7551 u24 24) u88 88) u104 104),Z1530,Z1530⟩,(R u113 Z2940 113),Z3829⟩,⟨⟨(R u15 Z764 15),(R (R Z5992 u68 68) u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u99 Z2015 99),(R u127 Z3153 127),Z4234⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4818 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1100 u24 24),(R (R Z7068 u24 24) u88 88),(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u49 Z2515 49),Z3357⟩,⟨⟨(R u1 Z414 1),Z5214,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z7342,Z1413,Z1413⟩,Z2790,Z3615⟩,⟨⟨(R u79 Z657 79),(R (R Z5529 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7690 u98 98) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2990 u26 26),Z3873⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6482 u116 116),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R Z2134 u97 97) u106 106),Z3201,(R (R Z4390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4881,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1168,Z7162,Z1168,Z1168⟩,(R u49 Z2543 49),Z3437⟩,⟨⟨(R Z482 u26 26),Z5255,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1447,(R Z7451 u98 98),Z1447,Z1447⟩,(R u127 Z2834 127),Z3688⟩,⟨⟨Z709,(R (R (R Z5571 u26 26) u90 90) u106 106),Z709,Z709⟩,Z1655,(R u63 Z3036 63),Z3982⟩,⟨⟨Z966,(R (R Z6758 u68 68) u82 82),Z966,Z966⟩,(R Z2215 u35 35),Z3224,Z4470⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4976 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 (R u99 Z2634 99) 113),Z3495⟩,⟨⟨(R u79 Z539 79),Z5311,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1496,(R (R Z7511 u24 24) u88 88),Z1496,Z1496⟩,(R Z2881 u24 24),Z3761⟩,⟨⟨(R u15 Z741 15),(R Z5728 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u99 (R Z1817 u97 97) 99),(R Z3094 u44 44),Z4122⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z6826 u68 68) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,Z2343,(R u127 Z3252 127),Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4780 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R (R Z6958 u24 24) u70 70) u88 88),Z1076,Z1076⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3294 127)⟩,⟨⟨Z360,Z5184,Z360,Z360⟩,⟨Z1390,(R (R Z7277 u82 82) u104 104),Z1390,Z1390⟩,Z2753,Z3557⟩,⟨⟨Z618,(R (R (R Z5424 u26 26) u90 90) u106 106),Z618,Z618⟩,⟨Z1540,(R (R Z7562 u24 24) u88 88),Z1540,Z1540⟩,(R u113 Z2952 113),Z3842⟩,⟨⟨(R u15 Z768 15),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2038,(R u127 Z3164 127),(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98),(R (R (R Z4822 u26 26) u90 90) u112 112),(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98),(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z7085 u24 24) u88 88) u98 98),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u113 Z2526 113),Z3380⟩,⟨⟨(R u65 Z437 65),(R (R Z5224 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1426,(R (R Z7398 u24 24) u88 88),Z1426,Z1426⟩,(R u102 Z2795 102),Z3619⟩,⟨⟨Z688,(R (R (R Z5538 u26 26) u90 90) u112 112),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7748 u98 98) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z3013 u90 90),Z3878⟩,⟨⟨(R Z888 u26 26),(R (R Z6713 u68 68) u70 70),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2144,Z3211,(R (R (R Z4406 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4899 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),(R Z7177 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2547 49),Z3455⟩,⟨⟨Z486,(R Z5285 u106 106),Z486,Z486⟩,⟨Z1466,(R (R Z7495 u24 24) u88 88),Z1466,Z1466⟩,(R u127 Z2846 127),Z3718⟩,⟨⟨(R Z718 u70 70),(R (R (R Z5577 u26 26) u90 90) u112 112),(R Z718 u70 70),(R Z718 u70 70)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3050 127),(R (R Z3995 u26 26) u90 90)⟩,⟨⟨Z972,(R Z6768 u68 68),Z972,Z972⟩,(R u108 Z2225 108),Z3228,Z4510⟩⟩,⟨⟨⟨Z300,Z5060,Z300,Z300⟩,⟨Z1355,(R (R Z7231 u82 82) u104 104),Z1355,Z1355⟩,(R Z2670 u36 36),Z3505⟩,⟨⟨(R u79 Z550 79),(R (R Z5328 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1502,(R (R (R Z7519 u24 24) u88 88) u116 116),Z1502,Z1502⟩,(R Z2885 u24 24),Z3765⟩,⟨⟨(R u79 Z745 79),(R Z5747 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u102 Z1899 102),(R u108 Z3107 108),Z4142⟩,⟨⟨Z1023,(R (R Z6884 u70 70) u82 82),Z1023,Z1023⟩,Z2348,(R u127 Z3260 127),(R (R Z4737 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4785 u26 26) u90 90),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1084,(R (R Z6985 u70 70) u104 104),Z1084,Z1084⟩,(R u127 (R u79 Z2446 79) 127),(R Z3316 u112 112)⟩,⟨⟨(R Z378 u24 24),Z5195,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1399,(R (R Z7290 u82 82) u116 116),Z1399,Z1399⟩,Z2768,Z3579⟩,⟨⟨(R u15 Z622 15),(R (R Z5510 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1547 u90 90),(R (R Z7566 u24 24) u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u113 Z2958 113),Z3858⟩,⟨⟨(R u79 Z790 79),(R (R Z6196 u82 82) u98 98),(R u79 Z790 79),(R u79 Z790 79)⟩,(R (R Z2053 u36 36) u38 38),Z3185,Z4282⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4827,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z7092 u24 24) u88 88) u116 116),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,(R u113 Z2531 113),Z3397⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1437,(R (R (R Z7404 u24 24) u88 88) u104 104),Z1437,Z1437⟩,Z2801,Z3635⟩,⟨⟨Z693,(R (R (R Z5559 u26 26) u90 90) u106 106),Z693,Z693⟩,⟨Z1629,(R Z7755 u98 98),Z1629,Z1629⟩,(R (R Z3017 u90 90) u106 106),Z3882⟩,⟨⟨Z941,(R (R (R Z6721 u68 68) u70 70) u98 98),Z941,Z941⟩,Z2154,Z3216,(R (R Z4411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4941,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R (R Z7195 u82 82) u104 104),Z1235,Z1235⟩,(R u49 Z2551 49),Z3462⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5294 u106 106) u112 112),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1479,(R (R Z7501 u24 24) u88 88),Z1479,Z1479⟩,(R u127 Z2852 127),Z3733⟩,⟨⟨(R Z723 u70 70),(R (R (R Z5581 u26 26) u90 90) u112 112),(R Z723 u70 70),(R Z723 u70 70)⟩,(R (R Z1735 u36 36) u38 38),(R u127 Z3061 127),(R Z4022 u106 106)⟩,⟨⟨Z979,(R (R (R Z6795 u24 24) u68 68) u88 88),Z979,Z979⟩,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R u63 Z3234 63),(R Z4538 u112 112)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z5071,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1364,(R Z7244 u82 82),Z1364,Z1364⟩,(R u49 Z2701 49),Z3517⟩,⟨⟨Z565,(R (R Z5335 u26 26) u90 90),Z565,Z565⟩,⟨Z1509,(R (R (R Z7527 u24 24) u88 88) u98 98),Z1509,Z1509⟩,(R (R Z2909 u88 88) u104 104),Z3810⟩,⟨⟨(R u79 Z752 79),(R Z5833 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R u102 (R (R Z1972 u70 70) u98 98) 102) u104 104),(R Z3119 u116 116),(R Z4174 u112 112)⟩,⟨⟨Z1048,(R (R (R Z6910 u70 70) u82 82) u104 104),Z1048,Z1048⟩,Z2354,(R u63 Z3265 63),(R (R Z4754 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4768,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1058,(R (R (R Z6947 u24 24) u70 70) u88 88),Z1058,Z1058⟩,Z2364,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,(R (R Z7253 u82 82) u98 98),Z1375,Z1375⟩,(R u113 Z2731 113),Z3536⟩,⟨⟨Z594,Z5341,Z594,Z594⟩,⟨Z1520,(R (R (R Z7548 u24 24) u88 88) u104 104),Z1520,Z1520⟩,(R u49 Z2921 49),Z3820⟩,⟨⟨(R u15 Z761 15),(R Z5870 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,Z1977,(R u63 Z3140 63),(R (R Z4199 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4813 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z7020 u70 70) u104 104),Z1095,Z1095⟩,(R u49 Z2509 49),Z3326⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z5205,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1404,(R (R Z7319 u24 24) u88 88),Z1404,Z1404⟩,(R u102 Z2782 102),Z3595⟩,⟨⟨(R u79 Z647 79),(R (R Z5521 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7684,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2982,Z3864⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2130 u97 97) u106 106),Z3196,(R (R Z4370 u26 26) u90 90)⟩⟩,⟨⟨⟨Z152,Z4856,Z152,Z152⟩,⟨(R Z1153 u24 24),(R Z7133 u98 98),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 (R Z2540 u97 97) 113),Z3420⟩,⟨⟨Z459,(R Z5243 u112 112),Z459,Z459⟩,⟨(R Z1443 u90 90),Z7433,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u63 Z2824 63),Z3668⟩,⟨⟨Z703,(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),Z703,Z703⟩,⟨Z1648,(R (R Z7831 u104 104) u116 116),Z1648,Z1648⟩,(R u63 Z3025 63),Z3907⟩,⟨⟨Z961,(R (R Z6752 u68 68) u82 82),Z961,Z961⟩,(R (R Z2211 u35 35) u44 44),Z3221,Z4426⟩⟩,⟨⟨⟨Z261,(R (R (R Z4972 u26 26) u90 90) u106 106),Z261,Z261⟩,⟨Z1277,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z1277,Z1277⟩,(R u49 Z2609 49),Z3489⟩,⟨⟨(R u15 Z519 15),(R Z5308 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R (R Z7508 u24 24) u88 88),Z1491,Z1491⟩,Z2865,Z3758⟩,⟨⟨(R u15 Z734 15),(R (R Z5586 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u100 (R u99 Z1798 99) 100),Z3086,Z4050⟩,⟨⟨Z990,(R (R (R Z6804 u24 24) u68 68) u88 88),Z990,Z990⟩,Z2326,(R u127 Z3248 127),Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1072,(R (R (R Z6955 u24 24) u70 70) u88 88),Z1072,Z1072⟩,(R u102 Z2394 102),(R u63 Z3274 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5114 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1387,(R (R Z7272 u82 82) u104 104),Z1387,Z1387⟩,(R u113 Z2743 113),Z3542⟩,⟨⟨(R u108 Z607 108),Z5394,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1534,(R (R Z7553 u24 24) u88 88),Z1534,Z1534⟩,(R u113 Z2943 113),Z3830⟩,⟨⟨(R u15 Z765 15),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u99 Z2016 99),(R u127 Z3154 127),(R Z4238 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1102 u24 24),(R (R Z7082 u24 24) u88 88),(R Z1102 u24 24),(R Z1102 u24 24)⟩,(R u49 Z2518 49),Z3359⟩,⟨⟨(R u1 Z415 1),(R Z5215 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,(R Z7350 u116 116),Z1414,Z1414⟩,(R u102 Z2791 102),Z3616⟩,⟨⟨(R u79 Z659 79),(R (R Z5530 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7714 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2991 u26 26),Z3874⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6544 u98 98) u104 104),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2141,Z3208,(R (R (R Z4394 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4884 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z7169,Z1171,Z1171⟩,(R u49 Z2544 49),Z3451⟩,⟨⟨(R Z483 u26 26),(R Z5261 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1452,(R Z7472 u104 104),Z1452,Z1452⟩,(R u127 Z2837 127),Z3691⟩,⟨⟨Z710,(R (R (R Z5573 u26 26) u90 90) u112 112),Z710,Z710⟩,(R Z1656 u88 88),(R u63 Z3037 63),Z3986⟩,⟨⟨Z967,(R (R (R Z6761 u68 68) u82 82) u116 116),Z967,Z967⟩,(R u108 (R u99 Z2217 99) 108),Z3225,Z4482⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z4977 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1286 u90 90),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2635 113),Z3496⟩,⟨⟨(R u79 Z543 79),(R (R Z5313 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1497,(R (R (R Z7512 u24 24) u88 88) u98 98),Z1497,Z1497⟩,(R Z2882 u24 24),Z3762⟩,⟨⟨(R u79 Z742 79),Z5729,(R u79 Z742 79),(R u79 Z742 79)⟩,Z1871,(R Z3096 u44 44),Z4126⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R Z6836 u68 68) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,Z2344,(R u127 Z3253 127),(R Z4710 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4781,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1081,(R (R Z6972 u70 70) u98 98),Z1081,Z1081⟩,(R u63 (R u15 Z2420 15) 63),(R u127 Z3295 127)⟩,⟨⟨Z366,(R Z5187 u112 112),Z366,Z366⟩,⟨Z1392,(R Z7279 u82 82),Z1392,Z1392⟩,Z2755,Z3560⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1541,(R (R Z7563 u24 24) u88 88),Z1541,Z1541⟩,(R u113 Z2953 113),Z3847⟩,⟨⟨(R u79 Z785 79),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2039,(R u127 Z3166 127),Z4262⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4823 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,(R u113 Z2527 113),Z3392⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5228 u26 26) u90 90) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R (R Z7399 u24 24) u88 88),Z1427,Z1427⟩,(R u102 Z2796 102),Z3620⟩,⟨⟨Z689,(R (R Z5539 u26 26) u90 90),Z689,Z689⟩,⟨Z1606,(R (R Z7750 u98 98) u104 104),Z1606,Z1606⟩,(R (R Z3014 u90 90) u106 106),Z3879⟩,⟨⟨(R Z889 u26 26),(R (R (R Z6714 u68 68) u70 70) u82 82),(R Z889 u26 26),(R Z889 u26 26)⟩,Z2145,Z3212,(R (R (R Z4407 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4901,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R (R Z7181 u82 82) u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2548 49),Z3456⟩,⟨⟨Z496,(R Z5288 u112 112),Z496,Z496⟩,⟨Z1470,(R (R Z7497 u24 24) u88 88),Z1470,Z1470⟩,(R u127 Z2847 127),Z3719⟩,⟨⟨(R Z719 u70 70),(R (R Z5578 u26 26) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3051 127),Z4002⟩,⟨⟨Z973,(R (R Z6776 u68 68) u116 116),Z973,Z973⟩,(R u108 (R u100 Z2276 100) 108),Z3229,Z4522⟩⟩,⟨⟨⟨(R u15 Z305 15),Z5062,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1356,(R (R Z7235 u82 82) u116 116),Z1356,Z1356⟩,(R Z2671 u36 36),Z3506⟩,⟨⟨(R u79 Z555 79),(R (R Z5329 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R (R Z7520 u24 24) u88 88),Z1503,Z1503⟩,(R (R Z2906 u104 104) u116 116),Z3769⟩,⟨⟨(R u79 Z747 79),(R Z5818 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u102 Z1901 102),(R u108 Z3109 108),Z4146⟩,⟨⟨Z1025,(R (R (R Z6887 u24 24) u70 70) u88 88),Z1025,Z1025⟩,Z2349,(R u127 Z3261 127),(R Z4747 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4788,Z35,Z35⟩,⟨Z1085,(R Z6988 u70 70),Z1085,Z1085⟩,(R u127 (R u79 Z2447 79) 127),Z3317⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z5197,(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1400,(R (R Z7308 u24 24) u88 88),Z1400,Z1400⟩,(R Z2774 u38 38),Z3581⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1548 u90 90),(R Z7633 u98 98),(R Z1548 u90 90),(R Z1548 u90 90)⟩,Z2961,Z3860⟩,⟨⟨(R u79 Z792 79),(R (R Z6238 u24 24) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2084,Z3186,Z4294⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4834 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z7093 u24 24) u88 88),Z1129,Z1129⟩,(R u113 Z2533 113),Z3399⟩,⟨⟨(R u65 Z449 65),(R (R Z5232 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1438,(R (R Z7407 u24 24) u88 88),Z1438,Z1438⟩,Z2806,Z3637⟩,⟨⟨Z694,(R (R (R Z5562 u26 26) u90 90) u112 112),Z694,Z694⟩,⟨(R Z1630 u24 24),(R Z7758 u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z3018,Z3883⟩,⟨⟨Z948,(R (R Z6731 u68 68) u82 82),Z948,Z948⟩,Z2155,Z3217,(R (R Z4413 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4948 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,(R (R (R Z7202 u24 24) u82 82) u88 88),Z1254,Z1254⟩,(R u113 Z2572 113),Z3463⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5295 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1480,(R (R (R Z7502 u24 24) u88 88) u98 98),Z1480,Z1480⟩,Z2855,Z3735⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,(R Z1736 u36 36),(R u127 Z3062 127),Z4030⟩,⟨⟨Z980,(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),Z980,Z980⟩,Z2316,(R u63 Z3237 63),Z4546⟩⟩,⟨⟨⟨(R u15 Z318 15),Z5072,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1366,(R (R Z7245 u82 82) u116 116),Z1366,Z1366⟩,(R u49 Z2706 49),Z3521⟩,⟨⟨Z579,(R (R (R Z5336 u26 26) u90 90) u112 112),Z579,Z579⟩,⟨Z1510,(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),Z1510,Z1510⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3811⟩,⟨⟨(R u79 Z754 79),Z5835,(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R u102 (R (R Z1973 u70 70) u98 98) 102) u104 104),Z3124,Z4186⟩,⟨⟨Z1051,(R (R (R Z6918 u24 24) u70 70) u88 88),Z1051,Z1051⟩,Z2355,(R u63 Z3266 63),Z4760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18520 ok18520)
