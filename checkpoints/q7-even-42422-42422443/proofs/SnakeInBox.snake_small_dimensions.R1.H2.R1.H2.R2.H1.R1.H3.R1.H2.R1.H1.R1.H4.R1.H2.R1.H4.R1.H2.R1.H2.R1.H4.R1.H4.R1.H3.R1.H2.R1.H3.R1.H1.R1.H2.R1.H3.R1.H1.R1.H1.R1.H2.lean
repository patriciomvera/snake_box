import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s35710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 909804095508938760) (lf 57349)) (node (lf 15100813457) (lf 15033983100) (lf 7453286336677250744356) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 6863008549512073887796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642341) (lf 1004406080929234964) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3244381) (lf 5369167880) (lf 5033271307)) (node (lf 1053937981793255562) (lf 1116971880747565072) (lf 9002893904764476096550) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 1008919578711539770) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 1004400584578973734) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 109964250284060) (lf 765688906225369100) (lf 14161191059)) (node (lf 64325255864357) (lf 1116978477817331740) (lf 990900775847247928) (lf 64325255864357)) (node (lf 119311441649815) (lf 9150548944137946316878) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283625) (lf 122608163455032) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569877) (lf 123157517459510) (lf 6936777493816350752788) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 136354475212840) (lf 8560235114981610897478) (lf 9224227824150620029098)) (node (lf 123709890961569) (lf 111057050353672) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 1044943978019749958) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3522881) (lf 81369229328392) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 963849490866176016) (lf 7231970443788607258660) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 123158725558324) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425608) (lf 990873288258060308) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887652990688889487364) (lf 3408241) (lf 1098986069003108360) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 123155771654172) (lf 7231970447087142141994) (lf 16040452263)) (node (lf 102158438020456222141603906) (lf 8043708263219759530048) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 972868785353195558) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312403) (lf 102265520603176) (lf 7305757406889440149516) (lf 10537312403)) (node (lf 134702322458773) (lf 819754091852234792) (lf 882808886426894396) (lf 134702322458773)) (node (lf 136904298930391) (lf 1080983764853276756) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250203) (lf 122610311200824) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 927847087293972544) (lf 7453331363877431509012) (lf 103914654638221)) (node (lf 68723839311925) (lf 1116991671687872556) (lf 1044953867785797712) (lf 68723839311925)) (node (lf 1990885) (lf 134148203995144) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 1044957722653294666) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 990882084149297160) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 810727106085814288) (lf 9002902910864219226148) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1080987067951743028) (lf 1663051) (lf 1663051)) (node (lf 1974507) (lf 122606552809508) (lf 1974507) (lf 1974507))) (node (node (lf 9731956875) (lf 3391869) (lf 134148203872264) (lf 9731956875)) (node (lf 32439284441139) (lf 837755300919853084) (lf 97861904039986) (lf 32439284441139)) (node (lf 48933972369429) (lf 963883583377424462) (lf 48933972369429) (lf 48933972369429)) (node (lf 1117027414004498612) (lf 1004410480452206634) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159251) (lf 10939433004) (lf 972854491232206860) (lf 12282159251)) (node (lf 855784546461073558) (lf 1116992771199516712) (lf 9003002003250161090620) (lf 855784546461073558)) (node (lf 104576584825608357357961242) (lf 1117015867520909402) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 891820491177246788) (lf 974943) (lf 974943))) (node (node (lf 778267) (lf 119860190797914) (lf 7748542319452104507412) (lf 778267)) (node (lf 103916332548252) (lf 113263120072748) (lf 103916332548252) (lf 103916332548252)) (node (lf 7047258149) (lf 1004406080392364044) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 972892974609006674) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 909820588183601160) (lf 4764917767)) (node (lf 31338833158153) (lf 927820693713305616) (lf 9003056033251550101540) (lf 31338833158153)) (node (lf 14832722117) (lf 100063880314934) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 945846088077295652) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512728588) (lf 864780748316999696) (lf 6125057699778824273932) (lf 10035389081661512728588)) (node (lf 8929061901273685835922) (lf 8043708243428550230044) (lf 9003001997752602951730) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 1117012567778066522) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 882810542271004722) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 1080959579020197934) (lf 7748371182666264117268) (lf 6107389979)) (node (lf 11511308769138242388008) (lf 136352864600104) (lf 7969939303522319876164) (lf 11511308769138242388008)) (node (lf 68725718556701) (lf 105014366601224) (lf 68725718556701) (lf 68725718556701)) (node (lf 1827007) (lf 990899676537126980) (lf 1827007) (lf 1827007))) (node (node (lf 1826967) (lf 15033720916) (lf 6936723459416915230756) (lf 1826967)) (node (lf 12953559201) (lf 136354475212844) (lf 12953559201) (lf 12953559201)) (node (lf 7047274567) (lf 1044940126306500620) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 1044956066809110620) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548869) (lf 3326265) (lf 990868890009567240) (lf 548869)) (node (lf 352291) (lf 6641530507245635469328) (lf 8117369123332002562084) (lf 352291)) (node (lf 1026930679425286276) (lf 7084387492795500675124) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004648) (lf 891794096455729172) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10403029131) (lf 3514795) (lf 127550328602632) (lf 10403029131)) (node (lf 24741897609229) (lf 109961632088092) (lf 8560262118987189125158) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 8043744288718243676218) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 1004406082137194534) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 8560054939110678544396) (lf 14161240211)) (node (lf 64325524299797) (lf 102258474057768) (lf 990902974870536248) (lf 64325524299797)) (node (lf 9076798002144061571270) (lf 9150566958536455831630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 108858027065400) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663781805736280084) (lf 878307492936286266) (lf 846758097833099284) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 136347764326440) (lf 9003002008747719229510) (lf 1548349)) (node (lf 1153045214564941984) (lf 115461539381256) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227907) (lf 1098987168514957382) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1098959680723648520) (lf 1597579)) (node (lf 125356406513826) (lf 1116971880478474256) (lf 7969840206738331500580) (lf 125356406513826)) (node (lf 8486430125394151096454) (lf 927840484922605620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 1044957719029415956) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537246859) (lf 3506545) (lf 990900775847247880) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 7084360458003596869660) (lf 8560136020396645777450) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 963875879145603136) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 1044940128051331110) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147990677) (lf 119857706909736) (lf 8560136003903971360780) (lf 12147990677)) (node (lf 1098977826827436180) (lf 927840484519739432) (lf 7969885255928744820796) (lf 1098977826827436180)) (node (lf 16711885015) (lf 136354475212884) (lf 16711885015) (lf 16711885015)) (node (lf 68727329235005) (lf 134148203995192) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730829) (lf 981890282822516800) (lf 8560136008302017871892) (lf 121508719730829)) (node (lf 33538661785629) (lf 123157516566572) (lf 1099005860212703312) (lf 33538661785629)) (node (lf 1990887) (lf 860277698176778252) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 122609640030288) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 91263223513096) (lf 11074117765)) (node (lf 127005875298439) (lf 900825488254566416) (lf 945846087204864036) (lf 127005875298439)) (node (lf 12175328513094792527882) (lf 1116991671956865076) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211051) (lf 882795693293994020) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3506557) (lf 1044953867785797640) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 9150449837458353291292) (lf 1098976173398360114) (lf 92487031319405306755432466)) (node (lf 64327135158341) (lf 113263120449614) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 945849386612178986) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 13087244332) (lf 8117513225325939146764) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1080966172666970152) (lf 8117459212916736180292) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 136354475245688) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 909834883244310596) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 13423108220) (lf 1044916484390387732) (lf 86441664369572614215221262)) (node (lf 516151) (lf 15034023980) (lf 516151) (lf 516151)) (node (lf 1908965) (lf 891789698409218060) (lf 1908965) (lf 1908965)) (node (lf 3178789) (lf 1044950569250971730) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 1098971775351734280) (lf 11208417415)) (node (lf 1400875) (lf 927820696397660176) (lf 846767993437749286) (lf 1400875)) (node (lf 1663117) (lf 1117015865104990262) (lf 1663117) (lf 1663117)) (node (lf 1657395039200723048) (lf 990896932388569124) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1204243) (lf 107212048072720) (lf 738667310071709708) (lf 1204243)) (node (lf 31339638579221) (lf 963856087936303132) (lf 103359462211640) (lf 31339638579221)) (node (lf 48934106587207) (lf 15034024060) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621122665) (lf 1004413779524010034) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698127515) (lf 878301994975412276) (lf 6936723450620822208532) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 113258019799080) (lf 8117540277710028996676) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 105014769303560) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 1044957722250641476) (lf 8658067569) (lf 8658067569))) (node (node (lf 1318945) (lf 13087244372) (lf 8560036937906308562980) (lf 1318945)) (node (lf 565315) (lf 9150395804158429397038) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1098955282677751820) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 1099005865245966440) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 747678904554258440) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 8043483056850111528976) (lf 882795691481956388) (lf 1400995)) (node (lf 12027736546106338197510) (lf 864790090139303988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404873) (lf 81370236452884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3178857) (lf 103359462211592) (lf 13624270987)) (node (lf 1351112876580175884) (lf 1116978477548240924) (lf 9002812842170206535722) (lf 1351112876580175884)) (node (lf 8781650092016033906830) (lf 109964048367680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 1004411579695415334) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 89620667662364) (lf 9002812825677532119052) (lf 46731190509587)) (node (lf 103915996995733) (lf 15032746024) (lf 127550328799288) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 123159127752782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186392) (lf 6375997496) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 86322065875085) (lf 981886984287633466) (lf 81369229623316) (lf 86322065875085)) (node (lf 68723839311931) (lf 864786790262095916) (lf 7969939306820854759498) (lf 68723839311931)) (node (lf 942181) (lf 122610042732552) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 945866978798223434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3162439) (lf 90163711868936) (lf 1089541)) (node (lf 1368103) (lf 123154966347792) (lf 882795692287361060) (lf 1368103)) (node (lf 128106595147973) (lf 981883680853753908) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 860278799299035172) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3342709) (lf 972888576092618760) (lf 10537246853)) (node (lf 16174817425) (lf 9150395794262824747036) (lf 990885382684540970) (lf 16174817425)) (node (lf 1089990970954113218) (lf 1116998268757901376) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434528969722038816768052) (lf 1099000915765919782) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 95668450738220) (lf 7969876222341210996748) (lf 1237015)) (node (lf 31339772796967) (lf 1080962874132037672) (lf 990895278289190972) (lf 31339772796967)) (node (lf 16711885001) (lf 136347764326484) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227422780) (lf 1004411581171810364) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117414157133615939724) (lf 1080969474624847936) (lf 7748515297854340235284) (lf 8117414157133615939724)) (node (lf 106115557187765) (lf 123157785034796) (lf 9003002015344788996178) (lf 106115557187765)) (node (lf 1925315) (lf 747674510333100044) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 122610311200848) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 972868784883023880) (lf 13221798021)) (node (lf 1035927981061849222) (lf 927851484065415184) (lf 1098968476817162276) (lf 1035927981061849222)) (node (lf 15772278987) (lf 9150449851752004452406) (lf 15772278987) (lf 15772278987)) (node (lf 7449731119) (lf 1004411579561197604) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3408255) (lf 1099005860212703240) (lf 13892968591)) (node (lf 102816485367955) (lf 963880281889751068) (lf 882803388868755506) (lf 102816485367955)) (node (lf 64327672078421) (lf 131954818023508) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130775) (lf 1044940128319766570) (lf 16712130775) (lf 16712130775))) (node (node (lf 118757994446996) (lf 837765199141748782) (lf 8560280119092047478796) (lf 118757994446996)) (node (lf 35737953558569) (lf 1116998268757737512) (lf 7969903274725300846660) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 105015977697340) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 107758515519556) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 981897981551394894) (lf 8560235087493820203028) (lf 1564833)) (node (lf 1564855) (lf 123159127375916) (lf 1564855) (lf 1564855)) (node (lf 2007269) (lf 76972189941772) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 1098993765584724050) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061023700435124228) (lf 3342681) (lf 97861903990792) (lf 9740061023700435124228)) (node (lf 58827831894059) (lf 1080943082922999824) (lf 1044926379994841126) (lf 58827831894059)) (node (lf 1810573) (lf 9150449853951027707962) (lf 1810573) (lf 1810573)) (node (lf 1657395039200673872) (lf 1044925280483532836) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 5570207763) (lf 89620667007004) (lf 9002749775282748817420) (lf 5570207763)) (node (lf 64325524299827) (lf 1116978477548601372) (lf 107757508788280) (lf 64325524299827)) (node (lf 103367511432038939215151174) (lf 963883575726997582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528305946681) (lf 1004423675128807474) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 123158390014004) (lf 9002758786880050085908) (lf 14698373275)) (node (lf 103916399583387) (lf 8322187304) (lf 9003056050843736145988) (lf 103916399583387)) (node (lf 1826911) (lf 103360468844552) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 909835982755938374) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319069) (lf 117660831416406) (lf 765702101975515172) (lf 1319069)) (node (lf 1614019) (lf 109962840408110) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 860278798225293332) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 738667307118723080) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 846758097832804360) (lf 1335429)) (node (lf 24741763391493) (lf 79167790317584) (lf 972867685371543588) (lf 24741763391493)) (node (lf 113812943986823) (lf 927851486481334324) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803273) (lf 1004418175557320724) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 3309929) (lf 1044938474622779400) (lf 1155085)) (node (lf 11745452199) (lf 837755296490553372) (lf 972870983906426922) (lf 11745452199)) (node (lf 1513271052884099088) (lf 1117002671636545600) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315699) (lf 91265841102886) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981059645553156114) (lf 98966985670696) (lf 972854491232010252) (lf 10182981059645553156114)) (node (lf 134702322573461) (lf 819750793317302312) (lf 1098997064119550008) (lf 134702322573461)) (node (lf 189121973370964) (lf 981902372551442516) (lf 189121973370964) (lf 189121973370964)) (node (lf 8389615675) (lf 122609640030264) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 102265521143866) (lf 1044916484390191124) (lf 121506572230797)) (node (lf 68723570860077) (lf 864790088797028396) (lf 9003002010946742485066) (lf 68723570860077)) (node (lf 942187) (lf 127556167467016) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 990902975072010314) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 909817289648668680) (lf 4630585349)) (node (lf 30239724199943) (lf 900818891184701456) (lf 9002893903664964468772) (lf 30239724199943)) (node (lf 118760746303684) (lf 1008923976355463220) (lf 118760746303684) (lf 118760746303684)) (node (lf 1925291) (lf 1004396186398179364) (lf 1925291) (lf 1925291))) (node (node (lf 5301739535) (lf 3539321) (lf 115454224498696) (lf 5301739535)) (node (lf 131954281660560) (lf 900822190524940316) (lf 8560280135584721895466) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 1008926176184057920) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205941) (lf 860290894329774122) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237139) (lf 107215269134380) (lf 9002902897670079692812) (lf 1237139)) (node (lf 100617327796375) (lf 864791188308672552) (lf 9002956967253887303740) (lf 100617327796375)) (node (lf 67626206978123) (lf 1080987070233444438) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 1004418178241675324) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 113263121031246) (lf 891794095449096212) (lf 270351)) (node (lf 864795044787683484) (lf 105558753935404) (lf 9003056064037875679324) (lf 864795044787683484)) (node (lf 8929278100447367282850) (lf 105012756152332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 127558314950736) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 801734195516096520) (lf 2617319431)) (node (lf 57727112241189) (lf 123158725263376) (lf 8560262117887677497380) (lf 57727112241189)) (node (lf 129207314800843) (lf 8043708257722201391158) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 105014366961700) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143082815497) (lf 734172510832263184) (lf 7231790286609372577804) (lf 18143082815497)) (node (lf 6863008549520194945170) (lf 1117002669220626460) (lf 990889780731052082) (lf 6863008549520194945170)) (node (lf 64327403610133) (lf 123159665246294) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 122607492333618) (lf 16577781975) (lf 16577781975))) (node (node (lf 14496825492) (lf 107214061338670) (lf 738671706507608084) (lf 14496825492)) (node (lf 66524816023605) (lf 117661166649384) (lf 972885277557784644) (lf 66524816023605)) (node (lf 1810525) (lf 122604941836296) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 1004418178778546244) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 113262784905294) (lf 9003056024455457079316) (lf 1564827)) (node (lf 11806492703664705601592) (lf 8322187308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547813) (lf 972854491702034444) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 1044953867785855064) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188972292932182022) (lf 3490139) (lf 103358120001544) (lf 1188972292932182022)) (node (lf 102816082649227) (lf 1008926172962832400) (lf 8560136018197622521894) (lf 102816082649227)) (node (lf 61028331806795) (lf 123158725607482) (lf 61028331806795) (lf 61028331806795)) (node (lf 17248952553) (lf 1099000915631702052) (lf 17248952553) (lf 17248952553))) (node (node (lf 82814444134824463330082835) (lf 878304192388087836) (lf 747674509326467084) (lf 82814444134824463330082835)) (node (lf 33538930286629) (lf 1008926173768138780) (lf 1044942872669356088) (lf 33538930286629)) (node (lf 119311441748167) (lf 1117005965339295822) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 1098983324385181746) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18143888187405) (lf 864791194952532022) (lf 7748398204264028389396) (lf 18143888187405)) (node (lf 138001260109995) (lf 123159932780584) (lf 1044943972181082182) (lf 138001260109995)) (node (lf 1843423) (lf 108864469516296) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 972886377539240006) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319057) (lf 131956429316208) (lf 801730897383931940) (lf 1319057)) (node (lf 1613893) (lf 123156979941422) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1004400583371014164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 76969572139016) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 76971182751752) (lf 90117)) (node (lf 15101075617) (lf 131954482577520) (lf 801730898994544676) (lf 15101075617)) (node (lf 11953940565910645915652) (lf 7084369478396991160372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 882810540257738772) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033287691) (lf 3277149) (lf 115454224302088) (lf 5033287691)) (node (lf 1053944578863022218) (lf 85764860084252) (lf 891803991053746214) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 981886979388637242) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 105014500982822) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 927831143905607708) (lf 6936741460621285212172) (lf 12013723795)) (node (lf 64325255864341) (lf 95660598984744) (lf 1098987168514752568) (lf 64325255864341)) (node (lf 135804116164807) (lf 963883578277150798) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 107764957872184) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51131384569869) (lf 123158390030390) (lf 801722102901522452) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 15033401384) (lf 9002956972751445442630) (lf 9224227824150620029082)) (node (lf 1153045214564942040) (lf 122609103093768) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 1044957722384859206) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3547567) (lf 945837291111350280) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 981863889644093456) (lf 7305757420083579682852) (lf 88255274414891845003001860)) (node (lf 118211393151111) (lf 1080973873812209716) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465800) (lf 1004423673115541524) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9887652997285959254020) (lf 3441009) (lf 909835981346619400) (lf 9887652997285959254020)) (node (lf 16040452239) (lf 1116978477548273692) (lf 7305757423382114566186) (lf 16040452239)) (node (lf 102157552558725185994768402) (lf 1008919579114192960) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 1004421475300212774) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147925139) (lf 105564055535656) (lf 846753701128798220) (lf 12147925139)) (node (lf 846776247694688404) (lf 837768490630152232) (lf 8117450201319434911804) (lf 846776247694688404)) (node (lf 15101272279) (lf 1117012562409111636) (lf 15101272279) (lf 15101272279)) (node (lf 16846250171) (lf 127556167467064) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 927848738507571264) (lf 846758099175309332) (lf 103914386137229)) (node (lf 35738221912093) (lf 98964368425004) (lf 1098997064119550032) (lf 35738221912093)) (node (lf 1876163) (lf 134155384815624) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 1098989367538212938) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 1044925280483049480) (lf 4630683653)) (node (lf 100617059360903) (lf 900819990696345616) (lf 7969903257133114802212) (lf 100617059360903)) (node (lf 58829979639883) (lf 1117015864970772532) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974501) (lf 860290893927120932) (lf 1974501) (lf 1974501))) (node (node (lf 9731956871) (lf 3416479) (lf 990907372917112840) (lf 9731956871)) (node (lf 32439284424723) (lf 900825489059872796) (lf 972875381952938034) (lf 32439284424723)) (node (lf 51132995625029) (lf 981897981886939214) (lf 51132995625029) (lf 51132995625029)) (node (lf 134706416615604) (lf 891806191083634730) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429642899) (lf 119857706909740) (lf 990868890010124300) (lf 14429642899)) (node (lf 1107989974220161190) (lf 109963645501480) (lf 9003056046445689634876) (lf 1107989974220161190)) (node (lf 104576584825608357357895706) (lf 123159933059162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 891820484734795844) (lf 909407) (lf 909407))) (node (node (lf 778263) (lf 15034024099) (lf 9002920916466635718676) (lf 778263)) (node (lf 105565801316508) (lf 13422460972) (lf 105565801316508) (lf 105565801316508)) (node (lf 7852564549) (lf 882810539720867852) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 1004421478253002834) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 945849385739436040) (lf 4765048839)) (node (lf 57728185999397) (lf 7896134284241535614992) (lf 6936741474914936373286) (lf 57728185999397)) (node (lf 1663173) (lf 8043744286519220420662) (lf 1663173) (lf 1663173)) (node (lf 16040714415) (lf 1004418176631062564) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 878307490117713936) (lf 6567779557548658819084) (lf 9731956877)) (node (lf 1482805) (lf 1008919576698273820) (lf 9003056040948131495986) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 119860190216282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393833) (lf 1004410480989077554) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361555) (lf 1116988376039227438) (lf 8117306064141126238228) (lf 10537361555)) (node (lf 1531963) (lf 13422788648) (lf 8117513256112264724548) (lf 1531963)) (node (lf 1567320846287716436) (lf 122606552645640) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445859000902036996286) (lf 1004423676336767044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 15033983060) (lf 747687703466000420) (lf 1564815)) (node (lf 17248559293) (lf 15033401388) (lf 17248559293) (lf 17248559293)) (node (lf 7047274535) (lf 1044912086343999500) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 1044957723861254236) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 1044912086343319560) (lf 90119)) (node (lf 417827) (lf 7084252365015470014480) (lf 8560090981101837107236) (lf 417827)) (node (lf 1630279) (lf 9150422829054728552500) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 1004411578487455764) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476770955) (lf 3162467) (lf 134148203675656) (lf 11476770955)) (node (lf 33538124898317) (lf 85767544438812) (lf 9002983976757023670310) (lf 33538124898317)) (node (lf 999912930287337614) (lf 1008923976758116410) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 882810541465698342) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 123156242333724) (lf 9002776796880513089548) (lf 14161436819)) (node (lf 64324987297813) (lf 105557411594280) (lf 115454224498744) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 981897976786665550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284712) (lf 122608834625592) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127663781805736280076) (lf 109964250529850) (lf 882786895388934164) (lf 85837127663781805736280076)) (node (lf 35738222026805) (lf 810743593928343596) (lf 990902974870585418) (lf 35738222026805)) (node (lf 1153045214564909216) (lf 115455096930312) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3285391) (lf 1099000917913403462) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3260741) (lf 747687700647411720) (lf 1335443)) (node (lf 125355399856260) (lf 79173159026704) (lf 8117414159328276348964) (lf 125355399856260)) (node (lf 8486466154191170060422) (lf 1008919578308886580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 1098983322371915796) (lf 7449960491) (lf 7449960491))) (node (node (lf 86321394720901) (lf 3539313) (lf 1044943972181000200) (lf 86321394720901)) (node (lf 12953444497) (lf 900818891990007836) (lf 882798990822244394) (lf 12953444497)) (node (lf 120410953375891) (lf 981890277923520576) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 1044957720237375526) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12147925125) (lf 15033720872) (lf 9002857861673805905932) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 98961684070440) (lf 8560181066288524214332) (lf 9002857884217955877012)) (node (lf 136904298930377) (lf 15033401428) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020102025499227619420) (lf 134155384815672) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6936696433977169445004) (lf 981891934036115520) (lf 9002857866071852417044) (lf 6936696433977169445004)) (node (lf 68723570810925) (lf 1116992771199516716) (lf 8117540285406610391122) (lf 68723570810925)) (node (lf 1892547) (lf 738667311078342668) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 118753631862864) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 846767993437601800) (lf 13221601413)) (node (lf 819750800901554310) (lf 864770298930003984) (lf 972867685371740196) (lf 819750800901554310)) (node (lf 12175328519691862294538) (lf 900825490804703286) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 1004410480049553444) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3539325) (lf 1098997064119549960) (lf 13892706443)) (node (lf 102816619602099) (lf 864776898684125212) (lf 846774591849726002) (lf 102816619602099)) (node (lf 46734814781461) (lf 117661166649428) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 972870984376451114) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860629) (lf 810743601377476654) (lf 8560235083095773691916) (lf 14563860629)) (node (lf 35737953558581) (lf 109964048203816) (lf 9002902928456405270596) (lf 35737953558581)) (node (lf 138003407855819) (lf 122605479125012) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 1004413780731969604) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 13423370364) (lf 1098959680724140052) (lf 1319067)) (node (lf 516143) (lf 131954818023468) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 1004411577950584844) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 1044957723190165586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3227993) (lf 97860293378056) (lf 13355901063)) (node (lf 32438747504683) (lf 963849490866536464) (lf 882796790993584166) (lf 32438747504683)) (node (lf 1810629) (lf 900825491073138746) (lf 1810629) (lf 1810629)) (node (lf 1657386792662138960) (lf 990882084351082532) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1543675923) (lf 123156242235408) (lf 7969732107153134878732) (lf 1543675923)) (node (lf 64325255864371) (lf 981870486714220572) (lf 972880879511109688) (lf 64325255864371)) (node (lf 48934106587159) (lf 1117024662405972080) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621122617) (lf 97862910869554) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12550627475) (lf 837768497676632116) (lf 7231871355800711905300) (lf 12550627475)) (node (lf 103916399648939) (lf 15033073704) (lf 9002983993249698086980) (lf 103916399648939)) (node (lf 14832853149) (lf 105015306240008) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 1098986074036666436) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830097) (lf 981902379597906006) (lf 6567806592340562624548) (lf 2214830097)) (node (lf 581699) (lf 1008906383766503470) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1099000914021089292) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 1099005860212703327) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 765693303332175880) (lf 1106053)) (node (lf 1466531) (lf 1008892088101863440) (lf 891802890870915108) (lf 1466531)) (node (lf 12027736550504384708614) (lf 1008911881727377460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915977) (lf 122605479264276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3211625) (lf 945859281344233480) (lf 11476885643)) (node (lf 1433647) (lf 85770228793372) (lf 846770192461004842) (lf 1433647)) (node (lf 62127843434513) (lf 963880284305670208) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 909832139229970470) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 107212853706780) (lf 846753699786588172) (lf 46732801187861)) (node (lf 134702859460787) (lf 131948911886376) (lf 134148203872312) (lf 134702859460787)) (node (lf 1777753) (lf 9150666037728258162766) (lf 1777753) (lf 1777753)) (node (lf 1153058410180968664) (lf 14965932088) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 103914386186389) (lf 981891933633462330) (lf 945837291111645204) (lf 103914386186389)) (node (lf 33539064504365) (lf 123156979630124) (lf 8117513259410799607882) (lf 33539064504365)) (node (lf 827459) (lf 120952453586952) (lf 827459) (lf 827459)) (node (lf 3178761) (lf 1004418179181199434) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3211591) (lf 846766893925957640) (lf 872488965)) (node (lf 30239724216359) (lf 79173159059472) (lf 7748515306650433257508) (lf 30239724216359)) (node (lf 128107668906183) (lf 123157382594612) (lf 128107668906183) (lf 128107668906183)) (node (lf 1958123) (lf 1004393987374891044) (lf 1958123) (lf 1958123))) (node (node (lf 702640716170477700) (lf 3252619) (lf 990902974870536200) (lf 702640716170477700)) (node (lf 12886327440) (lf 810733703155580956) (lf 1044928579018293290) (lf 12886327440)) (node (lf 981902380672499858) (lf 105561438453824) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676543674628493180980) (lf 860285396771553322) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691175955) (lf 98960543219756) (lf 8117450174931155845132) (lf 3691175955)) (node (lf 31339772796951) (lf 1116991671687872552) (lf 1044938474622943292) (lf 31339772796951)) (node (lf 1117015867454570696) (lf 1008926177660452950) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020088513050675216444) (lf 1004413780195098684) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8117414155484147122316) (lf 1116999922857476160) (lf 8117450179329202356244) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 1116994970222805036) (lf 9003056058540317540434) (lf 106115557187741)) (node (lf 1925283) (lf 1004393985764278284) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 127550328799295) (lf 3293461) (lf 3293461)))) (node (node (node (lf 882795696851353733) (lf 3195219) (lf 990883183660941320) (lf 882795696851353733)) (node (lf 8486322024707295297670) (lf 109960827142160) (lf 8117513238520078680100) (lf 8486322024707295297670)) (node (lf 13893197963) (lf 123158725574710) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 909832139095752740) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 6051198665889813790732) (lf 7600842263877932630150)) (node (lf 133603213615283) (lf 981894680399265820) (lf 9002893911361545863218) (lf 133603213615283)) (node (lf 51133264076821) (lf 136352864600148) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 1044957720505810986) (lf 16712130743) (lf 16712130743))) (node (node (lf 118757994446996) (lf 864786796906020910) (lf 9003001976861882023948) (lf 118757994446996)) (node (lf 66524816023607) (lf 105561438289960) (lf 8117477227315245695044) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 120959097626716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 122608700489796) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 123159128072270) (lf 9002956945263654748180) (lf 1826977)) (node (lf 1564847) (lf 113258019799084) (lf 1564847) (lf 1564847)) (node (lf 1876165) (lf 122604942393356) (lf 1876165) (lf 1876165)) (node (lf 3326245) (lf 1099000918718709842) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188959098322862084) (lf 3359067) (lf 945853783786012680) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 1116971880478834704) (lf 1098969576328593446) (lf 90068884478223274941366282)) (node (lf 120959836651660) (lf 864793391358541882) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194345) (lf 1044957720103157796) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570224147) (lf 783715955829489692) (lf 6272640659568023879692) (lf 5570224147)) (node (lf 29140480991253) (lf 85770229153820) (lf 945863679390810168) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 981897974504915022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 1044940128856637490) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8043618171440365453450) (lf 1116991674574110772) (lf 765693304271880212) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 123159664312360) (lf 909835981749305414) (lf 138001394393259)) (node (lf 778331) (lf 107764957872136) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 1004413780866187334) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813393) (lf 123159933378650) (lf 8117333094534983532580) (lf 10805813393)) (node (lf 1630403) (lf 123158725509166) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1004393986301149204) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 747674506507681800) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 882786895388639240) (lf 1597573)) (node (lf 55528357437477) (lf 810727101253877776) (lf 990882084149461028) (lf 55528357437477)) (node (lf 127008023060679) (lf 109963243061300) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 972882532805312532) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 24740957888523) (lf 3342697) (lf 107757508788232) (lf 24740957888523)) (node (lf 11745452175) (lf 864776894657429532) (lf 990885382684344362) (lf 11745452175)) (node (lf 184725470322704) (lf 109964048695360) (lf 184725470322704) (lf 184725470322704)) (node (lf 16309182643) (lf 945860936248999974) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645083369476) (lf 107214463729704) (lf 1044912086343680012) (lf 10182981059645083369476)) (node (lf 103915996881045) (lf 109962840096808) (lf 1044956066809086008) (lf 103915996881045)) (node (lf 1549304248486510676) (lf 123159664312404) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8255135803) (lf 118760074313784) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730843) (lf 107214866972730) (lf 1098959680723943444) (lf 121508719730843)) (node (lf 68723570860061) (lf 109963242799148) (lf 990907372917112912) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 127550328922120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 1004423676739420234) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 90165322481672) (lf 1409392645)) (node (lf 56628540203047) (lf 810727103401459728) (lf 891802891542118436) (lf 56628540203047)) (node (lf 127556839325892) (lf 9150548929844295155764) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943787) (lf 860285396368900132) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3187075) (lf 118753162035208) (lf 5301723147)) (node (lf 131954281660560) (lf 837755298235498524) (lf 9003001993354556440618) (lf 131954281660560)) (node (lf 51133264076883) (lf 1117015865776078912) (lf 51133264076883) (lf 51133264076883)) (node (lf 136355885498596) (lf 1004406082405629994) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1237127) (lf 13423108140) (lf 909804095912099852) (lf 1237127)) (node (lf 135801968418983) (lf 109963377033256) (lf 8560262131081817030716) (lf 135801968418983)) (node (lf 51133398212635) (lf 1117015867252473942) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 1004423675799896124) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 13423370324) (lf 7748524305053594992660) (lf 778273)) (node (lf 105565801365684) (lf 123158187737132) (lf 105565801365684) (lf 105565801365684)) (node (lf 1876069) (lf 122604942196748) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 134148203872319) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 93462246801416) (lf 4764803079)) (node (lf 31338833174537) (lf 1080973871396290576) (lf 9002983975657512042532) (lf 31338833174537)) (node (lf 129206509461643) (lf 981884780365381686) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 90166329475108) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 89619861667856) (lf 666609716033650700) (lf 44531361882121)) (node (lf 8929061901273753084066) (lf 109961632776220) (lf 1098976173398556722) (lf 8929061901273753084066)) (node (lf 64327672045637) (lf 1117010368754810966) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 860290894866645042) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 981880387217866798) (lf 6936714443421567451156) (lf 1269787)) (node (lf 66524279119913) (lf 119860189937704) (lf 990899676335702084) (lf 66524279119913)) (node (lf 68725718605909) (lf 105013292728328) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 972885284470063172) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 117660831105108) (lf 6272640672762163413028) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 123159664312364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 1004421473555382284) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 1044957723592818776) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188972292932182020) (lf 3539291) (lf 107756703383560) (lf 1188972292932182020)) (node (lf 129205167055019) (lf 9150566924451595370512) (lf 882796791798988838) (lf 129205167055019)) (node (lf 61028197556295) (lf 1080973874214862906) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974505) (lf 860280998456541222) (lf 1974505) (lf 1974505))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 7969741114352389636108) (lf 10134659219)) (node (lf 33538930286613) (lf 1080987066341130268) (lf 1098986069003108408) (lf 33538930286613)) (node (lf 135804250415315) (lf 113258019848270) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 1098976173398679602) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129505521677) (lf 878307492667850806) (lf 8560054943508725055508) (lf 51129505521677)) (node (lf 138001260109979) (lf 1080983764853276712) (lf 1098987168514834502) (lf 138001260109979)) (node (lf 1827035) (lf 108858027065352) (lf 1827035) (lf 1827035)) (node (lf 17248952513) (lf 1004421477447696454) (lf 17248952513) (lf 17248952513))) (node (node (lf 1581217) (lf 136354475565176) (lf 6936777502612443775012) (lf 1581217)) (node (lf 1459221260487139394) (lf 95665833803822) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 105013293023252) (lf 1908841) (lf 1908841)) (node (lf 3309875) (lf 846753699786227720) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 945832893064773640) (lf 155653)) (node (lf 303139) (lf 136352529088632) (lf 7748434241857140441124) (lf 303139)) (node (lf 15369576645) (lf 1008906384169156660) (lf 15369576645) (lf 15369576645)) (node (lf 108807751488355205487820840) (lf 882786897200971796) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033517067) (lf 3293533) (lf 118753161838600) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 810733698323644444) (lf 1044926379995037734) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 123157785247802) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 122606687027238) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 107212853379100) (lf 765688907835981836) (lf 14161207443)) (node (lf 33538661720085) (lf 98959536521256) (lf 111056043720760) (lf 33538661720085)) (node (lf 118211661586583) (lf 1008926177123582030) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 107758515421240) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85835946946058649289785356) (lf 107214598537270) (lf 7748434233061047418900) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 1117024657037197352) (lf 9002983994349209714758) (lf 9224227824150619963546)) (node (lf 1013431976714764448) (lf 12818448392) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195139) (lf 1098987168514752575) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3178821) (lf 990873288056143880) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 123154966315024) (lf 7453331372673524531236) (lf 88255274414894044026257412)) (node (lf 8486466157489772093634) (lf 1117002670831239220) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621449416) (lf 1044940126843371540) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 86321394720907) (lf 3457393) (lf 945864778902454280) (lf 86321394720907)) (node (lf 96218744414351) (lf 85770228826140) (lf 846770193803214890) (lf 96218744414351)) (node (lf 102158438020455122562727954) (lf 9150512907644345892928) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 990896932522786854) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339626131) (lf 13423108136) (lf 7748479264659274694668) (lf 99516339626131)) (node (lf 1098981675319574692) (lf 864790088797028392) (lf 9002893916859104002108) (lf 1098981675319574692)) (node (lf 136903762043081) (lf 119855089664084) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846119099) (lf 127558314950712) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 107215269298240) (lf 7748479269057321205780) (lf 121506572181645)) (node (lf 68723839311917) (lf 864791188308672556) (lf 1044956066809086032) (lf 68723839311917)) (node (lf 1876131) (lf 666609717040283660) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 1099000918181838922) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 1098968476816801800) (lf 4630814725)) (node (lf 127005875364007) (lf 819734302656217104) (lf 8560199067492894195748) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 123157382922292) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16108044516) (lf 1004406082002976804) (lf 16108044516) (lf 16108044516))) (node (node (lf 11745239183) (lf 3441021) (lf 1044950569250865160) (lf 11745239183)) (node (lf 63225878470707) (lf 864776895999770652) (lf 990889780730855474) (lf 63225878470707)) (node (lf 64327672045651) (lf 123159128375374) (lf 64327672045651) (lf 64327672045651)) (node (lf 136355885383860) (lf 1004411579963850794) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 12282159239) (lf 15033720876) (lf 1044912086343876620) (lf 12282159239)) (node (lf 1107989974220161174) (lf 963872580610506792) (lf 891820483728162884) (lf 1107989974220161174)) (node (lf 121510733439179) (lf 1117024664016584816) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 1004411581708681284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 516111) (lf 15034024131) (lf 945837291111841812) (lf 516111)) (node (lf 532543) (lf 117661166649388) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 882782499154460684) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 990907373118521426) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 990885382684229640) (lf 11208351879)) (node (lf 57727112224777) (lf 8043708236831480463376) (lf 8560054953404329705510) (lf 57727112224777)) (node (lf 13624713357) (lf 1008923976489680950) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 972867685841567780) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 109960826740752) (lf 738667308461096972) (lf 10805715085)) (node (lf 33538930286643) (lf 9150512887853136592924) (lf 882808885621522488) (lf 33538930286643)) (node (lf 102762974726248130400518164) (lf 131956429357168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440393785) (lf 891817741525762098) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537361547) (lf 95668451377198) (lf 9002749779680795328532) (lf 10537361547)) (node (lf 33539064487979) (lf 981897974504865832) (lf 8560235113882099269700) (lf 33539064487979)) (node (lf 1567303803656110108) (lf 105014500835336) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105473) (lf 1044942878508122180) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 131954482479188) (lf 7969741127546529169444) (lf 1826959)) (node (lf 1153027620231151776) (lf 136347764326444) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 1044957718492545036) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 1098999263142862940) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 1098955282677071880) (lf 155655)) (node (lf 1351843) (lf 900805697044971536) (lf 9002812838871671652388) (lf 1351843)) (node (lf 12027736550504854511682) (lf 837768495059386420) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860028456) (lf 909808494965243924) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624254603) (lf 3195235) (lf 891816085010481160) (lf 13624254603)) (node (lf 33538124849165) (lf 123155771621404) (lf 8560280133385698639910) (lf 33538124849165)) (node (lf 1071978770998050958) (lf 123157785575482) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 1004410480183771174) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 123158389817372) (lf 801717703244398604) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 13422133288) (lf 118753162035256) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 1080987069696573518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 111057050353720) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663780156267462668) (lf 927843788759089210) (lf 891794094777892884) (lf 85837127663780156267462668)) (node (lf 35738222026797) (lf 819750793317302316) (lf 1044946171204337738) (lf 35738222026797)) (node (lf 843877) (lf 122609640030216) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 111057050402890) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3293509) (lf 765702099425329160) (lf 1597587)) (node (lf 1026919682161262724) (lf 109960826814480) (lf 8560136017098110894116) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 9150512901047276126260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 1098959680724262932) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731940485) (lf 3277173) (lf 1098987168514752520) (lf 9731940485)) (node (lf 16174817455) (lf 810733700471226396) (lf 9002893906963499352106) (lf 16174817455)) (node (lf 133605092909203) (lf 123158187900992) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389300) (lf 1098983323579875366) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339626117) (lf 136350381572136) (lf 882782498147827724) (lf 99516339626117)) (node (lf 1098981675319459988) (lf 981883680853491752) (lf 8117477222917199183932) (lf 1098981675319459988)) (node (lf 15101272265) (lf 1117024657037197396) (lf 15101272265) (lf 15101272265)) (node (lf 14020102025499227619388) (lf 882810542942093372) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117288054694580748428) (lf 123158188548160) (lf 7453367392674450538516) (lf 8117288054694580748428)) (node (lf 68723570810909) (lf 864793387331960876) (lf 9002984000946279481426) (lf 68723570810909)) (node (lf 1892515) (lf 1004392886252634124) (lf 1892515) (lf 1892515)) (node (lf 3424531) (lf 122610042732624) (lf 3424531) (lf 3424531)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 91264834125832) (lf 11074183301)) (node (lf 1035927981531652258) (lf 1008911879311458320) (lf 990882084149657636) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 864791189650931766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 891817740586237988) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3359103) (lf 1044956066809085960) (lf 11745222791)) (node (lf 100617462112403) (lf 927851484870721564) (lf 8117414167024857743410) (lf 100617462112403)) (node (lf 64327135158293) (lf 119860189937748) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 990885382885965866) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563942549) (lf 878300895061114926) (lf 9002956940865608237068) (lf 14563942549)) (node (lf 31339772813353) (lf 123158187737128) (lf 909834882237677636) (lf 31339772813353)) (node (lf 138003407855771) (lf 105015306608690) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105567) (lf 107757508788287) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 113262784577614) (lf 7969939277134040809492) (lf 1319063)) (node (lf 1581247) (lf 136352864600108) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 909804096918732812) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 1098993765584617535) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 891810587452260360) (lf 13356032135)) (node (lf 32438613270539) (lf 981863889644453904) (lf 91264834273318) (lf 32438613270539)) (node (lf 14832672909) (lf 864793388674187322) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200723024) (lf 1004423674189283364) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1812111379) (lf 107212048400400) (lf 8117306059743079727116) (lf 1812111379)) (node (lf 33538661834789) (lf 123155771981852) (lf 1044938474622779448) (lf 33538661834789)) (node (lf 65426781003847) (lf 131954818121840) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077785) (lf 1004418177570586674) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 107214463991860) (lf 747678907372978196) (lf 14698111123)) (node (lf 103916399648923) (lf 131948912214056) (lf 8560280149878373056580) (lf 103916399648923)) (node (lf 15101304989) (lf 12818251784) (lf 15101304989) (lf 15101304989)) (node (lf 8658034801) (lf 1098986069003329604) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346525) (lf 123159664943190) (lf 765702100364902436) (lf 4362346525)) (node (lf 614467) (lf 864786791604420654) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 860277698713649172) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 1099005867393450088) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 801722100888010760) (lf 1138821)) (node (lf 1351717) (lf 9150287701274697891856) (lf 909817289648832548) (lf 1351717)) (node (lf 118211393167559) (lf 9150449850652492824628) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803301) (lf 945860935041040404) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3228009) (lf 972880879511109640) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 810733698323677212) (lf 882798990016839722) (lf 11142328850567594852366)) (node (lf 184725470322766) (lf 123158725656640) (lf 184725470322766) (lf 184725470322766)) (node (lf 16577880243) (lf 1004413778718703654) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 10939105320) (lf 882782497342423052) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 136347495268392) (lf 1098993765584617528) (lf 99517816152213)) (node (lf 66526426882133) (lf 1080977168588996686) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 115461539381304) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 123157785894970) (lf 972858889278521364) (lf 121506572230805)) (node (lf 68723570860085) (lf 819754091852234796) (lf 9002956974950468698186) (lf 68723570860085)) (node (lf 876647) (lf 120952655151112) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 972888576562495562) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 882795691481792520) (lf 1409359877)) (node (lf 30239321546759) (lf 900815592649768976) (lf 8117450188125295378468) (lf 30239321546759)) (node (lf 128107668906181) (lf 1116991671688134708) (lf 128107668906181) (lf 128107668906181)) (node (lf 2056427) (lf 860280998322323492) (lf 2056427) (lf 2056427))) (node (node (lf 1171471) (lf 3424633) (lf 1044946171204288520) (lf 1171471)) (node (lf 16107700398) (lf 900819991501651996) (lf 1098971775352045610) (lf 16107700398)) (node (lf 1089988771729391762) (lf 8043744292016778559552) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187076642734132) (lf 1004400584847409194) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5838921751) (lf 102265520603180) (lf 9002893890470824935436) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 98964368425000) (lf 1098981670956695612) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 9150566962934502342742) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824769596) (lf 103360469008444) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117414157133615890572) (lf 105564056027200) (lf 8560172037099036901396) (lf 8117414157133615890572)) (node (lf 103916399665309) (lf 102262903357484) (lf 9003002018643323879512) (lf 103916399665309)) (node (lf 1990851) (lf 765688908842614796) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 127556167467088) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3227987) (lf 1044926379994693640) (lf 1105927)) (node (lf 31338833174565) (lf 963880281084444688) (lf 8560235096289913225252) (lf 31338833174565)) (node (lf 15772377291) (lf 1117002670965456950) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 909817291058266148) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3539327) (lf 666609714423037964) (lf 1187857)) (node (lf 102816619585683) (lf 123158725361692) (lf 9002902918560800620594) (lf 102816619585683)) (node (lf 64327403610181) (lf 13422788692) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 1099000916034355242) (lf 16577880279) (lf 16577880279))) (node (node (lf 14496743572) (lf 878307492130979886) (lf 9003056020057410568204) (lf 14496743572)) (node (lf 66524279136297) (lf 113263120072744) (lf 9002920942854914785348) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 105012755791880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 945863686705791044) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 123159128334414) (lf 8117540251321749930004) (lf 1269911)) (node (lf 1581121) (lf 15033073708) (lf 1581121) (lf 1581121)) (node (lf 1876133) (lf 945832893937762316) (lf 1876133) (lf 1876133)) (node (lf 3162407) (lf 990910671653404760) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 990889780730806280) (lf 9740061023700435124228)) (node (lf 90068884532266470469812234) (lf 79173159387152) (lf 846767994779959334) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 109963645714490) (lf 1695823) (lf 1695823)) (node (lf 1974511) (lf 1098983323445657636) (lf 1974511) (lf 1974511))) (node (node (lf 5570256915) (lf 819744752848519196) (lf 747674507715854348) (lf 5570256915)) (node (lf 64324987412517) (lf 8043744272225569259548) (lf 972885277557686328) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 123159127425102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943320) (lf 1044957721042681906) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286173) (lf 1116999922052169780) (lf 6936741465019331723284) (lf 1286173)) (node (lf 138001394393243) (lf 1080981565829988392) (lf 9002920943954426413126) (lf 138001394393243)) (node (lf 778327) (lf 107758515421192) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 108858027147334) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329821) (lf 123159933640794) (lf 8560054952304818077732) (lf 12953329821)) (node (lf 1663171) (lf 1008919577906233390) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 765693306889125908) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 765688905285599240) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 891794094777597960) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 109960826781712) (lf 1044925280483213348) (lf 88253503491431971867082756)) (node (lf 118210990497927) (lf 963880283500363828) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621465828) (lf 972858889748545556) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740957921293) (lf 3285391) (lf 945863679390810120) (lf 24740957921293)) (node (lf 16040452267) (lf 109961632120860) (lf 1044928579018096682) (lf 16040452267)) (node (lf 1728595) (lf 927847081992372288) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 945847187588923430) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 100066497314856) (lf 1098955282677432332) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 123156979630120) (lf 1098999263142838328) (lf 134702859460773)) (node (lf 189124053770326) (lf 117656066375764) (lf 189124053770326) (lf 189124053770326)) (node (lf 16846315739) (lf 118753631862840) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 109964049014848) (lf 7231970434992514236436) (lf 88521223348365)) (node (lf 35738221977645) (lf 98961684070444) (lf 1044950569250865232) (lf 35738221977645)) (node (lf 1892581) (lf 127558314950664) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 1044946177043005514) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 945846087204503560) (lf 2483134469)) (node (lf 56628540137479) (lf 1008905282241593360) (lf 7969885242734605287460) (lf 56628540137479)) (node (lf 127557845983430) (lf 1008926175378751540) (lf 127557845983430) (lf 127557845983430)) (node (lf 16846250155) (lf 1004400584444756004) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3219847) (lf 120952453726216) (lf 5301723143)) (node (lf 16107700368) (lf 1008908581581832220) (lf 9003056036550084984874) (lf 16107700368)) (node (lf 48933972369477) (lf 123158188228672) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117027414004498612) (lf 882810541734133802) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1499287) (lf 13422321708) (lf 9002920912068589207564) (lf 1499287)) (node (lf 135801968418967) (lf 123157516566568) (lf 9002983988851651575868) (lf 135801968418967)) (node (lf 67626072694859) (lf 123159664623702) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056863) (lf 1044957721713770556) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 117661167542358) (lf 8560181044298291658772) (lf 221207)) (node (lf 864795044787683484) (lf 1116998268757737516) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7852597349) (lf 860290892316508172) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 134148203995216) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 846770192460890120) (lf 4764852231)) (node (lf 57728185999399) (lf 1117002668415320080) (lf 8560280132286187012132) (lf 57728185999399)) (node (lf 129207314768011) (lf 123157516812342) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943791) (lf 122606553006116) (lf 16040943791) (lf 16040943791))) (node (node (lf 44532435656717) (lf 783715955024183312) (lf 7748299120674179547148) (lf 44532435656717)) (node (lf 8929043885775664726162) (lf 927827290783072284) (lf 9002956961756329164850) (lf 8929043885775664726162)) (node (lf 51132995510293) (lf 117661166960726) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 846774592856358962) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 123156980588590) (lf 7231862348601457147924) (lf 3959660571)) (node (lf 66524816023593) (lf 15034023976) (lf 1044942872669454404) (lf 66524816023593)) (node (lf 51133398294557) (lf 81370235961352) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 972885278027612228) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 119857706909780) (lf 6567788577942053109796) (lf 1237135)) (node (lf 11806492703664705601568) (lf 123159932780588) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 990868890211549196) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 1098997064119607384) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3178845) (lf 108856349229064) (lf 1138699)) (node (lf 837765199679471754) (lf 1117015862554853392) (lf 7748515307749944885286) (lf 837765199679471754)) (node (lf 43435743043599) (lf 1117002671233892410) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105585) (lf 1004396186532397094) (lf 2105585) (lf 2105585))) (node (node (lf 10403094675) (lf 878307490923020316) (lf 8560036924712169029644) (lf 10403094675)) (node (lf 64325524332597) (lf 1117015863360159772) (lf 108857020432440) (lf 64325524332597)) (node (lf 119311441748119) (lf 8043744299713359953998) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 1099000916571226162) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537050976269) (lf 107214598209590) (lf 9002776801278559600660) (lf 33537050976269)) (node (lf 138001260044443) (lf 1117012562409111592) (lf 7969939304621831503942) (lf 138001260044443)) (node (lf 1827031) (lf 122608834625544) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 990900776048754758) (lf 17248821441) (lf 17248821441))) (node (node (lf 1843361) (lf 136354475827320) (lf 7231925407792333471780) (lf 1843361)) (node (lf 1459212463387459588) (lf 1008923975952810030) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642343) (lf 122605479067668) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 882782497342062600) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 972854491231649800) (lf 286725)) (node (lf 319523) (lf 702640709660016656) (lf 7969795170742057713700) (lf 319523)) (node (lf 13490495621) (lf 9150404814656219037748) (lf 13490495621) (lf 13490495621)) (node (lf 13282160193960349040680) (lf 1004410478975811604) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9597722763) (lf 3318163) (lf 120952453529608) (lf 9597722763)) (node (lf 33538124898341) (lf 864776894657396764) (lf 9002956955159259398182) (lf 33538124898341)) (node (lf 131405532684431) (lf 102262903570490) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332435) (lf 860290894061338662) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 981874339434151964) (lf 8117333081340843999244) (lf 12013756563)) (node (lf 64325524299813) (lf 100059182366760) (lf 972888576092618808) (lf 64325524299813)) (node (lf 135804116066455) (lf 8855419053356566134862) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185305) (lf 122608700391480) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85837127537679366701088780) (lf 864793393975787578) (lf 9002812830075578630164) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 131949717749800) (lf 8560280150977884684358) (lf 9224227823600260169882)) (node (lf 9445746397716005191840) (lf 6375997448) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 1098987173548294214) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1044916484389896200) (lf 1335435)) (node (lf 98967120789636) (lf 1080943082922639376) (lf 846766895268331556) (lf 98967120789636)) (node (lf 7896134315035445444742) (lf 109963243388980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 1044916484390510612) (lf 1925227) (lf 1925227))) (node (node (lf 9731940491) (lf 3482023) (lf 972886377069330440) (lf 9731940491)) (node (lf 131403384971407) (lf 783712102706954268) (lf 8117414162626811232298) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 927847084676726848) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528305913909) (lf 1004423674323501094) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537312389) (lf 13423370280) (lf 8117414146134136815628) (lf 10537312389)) (node (lf 1098981675319574676) (lf 109963242799144) (lf 891816085681651772) (lf 1098981675319574676)) (node (lf 14564384969) (lf 131956428636244) (lf 14564384969) (lf 14564384969)) (node (lf 1130536563082215610) (lf 134153237332024) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 121508719730837) (lf 963877535526600768) (lf 8117414150532183326740) (lf 121508719730837)) (node (lf 68723839311901) (lf 109963377033260) (lf 1098999263142838352) (lf 68723839311901)) (node (lf 1925351) (lf 1004384090159480844) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 115455096930384) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 765703198936973320) (lf 10000375941)) (node (lf 127005338427527) (lf 900822189719633936) (lf 9002920925262728740900) (lf 127005338427527)) (node (lf 12175256455500754599946) (lf 9150666023434607001652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 882810541331480612) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3473789) (lf 1098993765584617480) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 1008911880116764700) (lf 1044932977064607794) (lf 92487031301390908245950482)) (node (lf 51132995624981) (lf 1117005970708299854) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 93464864358442) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 10939760684) (lf 1098955282677628940) (lf 14429642887)) (node (lf 1107989974220062870) (lf 123157785034792) (lf 7969885260326791331908) (lf 1107989974220062870)) (node (lf 138003542139091) (lf 131956428734576) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 909834889686761540) (lf 2105595) (lf 2105595))) (node (node (lf 778255) (lf 136352865214584) (lf 990873288056635412) (lf 778255)) (node (lf 516155) (lf 119860189937708) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 1004410478438940684) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 1004423677276291154) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 1044928579017981960) (lf 13355835527)) (node (lf 57728185999369) (lf 1008919575892967440) (lf 9002812839971183280166) (lf 57728185999369)) (node (lf 1810635) (lf 1008926175512969270) (lf 1810635) (lf 1810635)) (node (lf 13577380161132323209296) (lf 1004421475165995044) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 87970662170764) (lf 109962102702096) (lf 7231862344203410636812) (lf 87970662170764)) (node (lf 31339638579237) (lf 927827293467426844) (lf 891816085010481208) (lf 31339638579237)) (node (lf 1761367) (lf 136354475868280) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 1004411580500721714) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550643867) (lf 107214061666350) (lf 747678905762365460) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 123159127375912) (lf 9002956971651933814852) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 122606686879752) (lf 15101305051) (lf 15101305051)) (node (lf 8658067577) (lf 1044942872669577284) (lf 8658067577) (lf 8658067577))) (node (node (lf 8191210140627507527822) (lf 136352529055828) (lf 8117315080136474017828) (lf 8191210140627507527822)) (node (lf 1597507) (lf 6715425586424339398702) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 1098983321835044876) (lf 16040927463) (lf 16040927463)) (node (lf 3440941) (lf 1099000919389798492) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 738671705165299720) (lf 155659)) (node (lf 1368227) (lf 702640712344371216) (lf 846766893926121508) (lf 1368227)) (node (lf 12027664488512300269574) (lf 900825490670485556) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803303) (lf 1004413777510744084) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3309923) (lf 909830483788398600) (lf 11476787339)) (node (lf 1351112876580225036) (lf 1080949679992406044) (lf 801734195918815274) (lf 1351112876580225036)) (node (lf 1071978770998018190) (lf 927851487286640704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 891803992060379174) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 801717704855011340) (lf 1220629)) (node (lf 103915996995749) (lf 5637505064) (lf 120952453726264) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 1117015866715603022) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521933528) (lf 122609103093816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85837127663781805736230924) (lf 927848738104918074) (lf 909808493555810324) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 837765192095219756) (lf 1098989367538090058) (lf 35738222026781)) (node (lf 876645) (lf 118753631862792) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 122609103142986) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 801730896981164040) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 927820693310373904) (lf 9002857874867945439268) (lf 1026919682161262724)) (node (lf 119310502125765) (lf 927840487606960180) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255266859) (lf 1099000914557960212) (lf 8255266859) (lf 8255266859))) (node (node (lf 10537279629) (lf 3309941) (lf 945866977925742600) (lf 10537279629)) (node (lf 16174669969) (lf 1008905283046899740) (lf 945849385739747370) (lf 16174669969)) (node (lf 133605361344659) (lf 1080969471202066496) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582258228) (lf 1098969576328912934) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 810733704834072708) (lf 10939760680) (lf 7748515293456293724172) (lf 810733704834072708)) (node (lf 1499191) (lf 123157382332456) (lf 8560199080687033729084) (lf 1499191)) (node (lf 16711950553) (lf 131949717749844) (lf 16711950553) (lf 16711950553)) (node (lf 114852675792889672658288700) (lf 1004410481660166204) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939732) (lf 123158390112320) (lf 882786896194338836) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 109963645501484) (lf 8560280157574954451026) (lf 68723570745373)) (node (lf 1990891) (lf 860278797688422412) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 120952655151184) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 945847186716147720) (lf 13221666949)) (node (lf 1035923583015338118) (lf 864770301614358544) (lf 1044925280483409956) (lf 1035923583015338118)) (node (lf 14698537163) (lf 1008911881861595190) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 891802892548751396) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3383707) (lf 1098999263142838280) (lf 13892706439)) (node (lf 133602945179827) (lf 109961632448540) (lf 9002857882564526833714) (lf 133602945179827)) (node (lf 51133264076869) (lf 15034024020) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 1004423674591936554) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738647188) (lf 819750800632234030) (lf 8560262104693537964044) (lf 10738647188)) (node (lf 66524279136309) (lf 1080969471201902632) (lf 7748542345840383574084) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 12818571320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 107764957970500) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 963883583041880142) (lf 8117513229723985657876) (lf 1319055)) (node (lf 1564859) (lf 13422788652) (lf 1564859) (lf 1564859)) (node (lf 15638241445) (lf 1004413776973873164) (lf 15638241445) (lf 15638241445)) (node (lf 3260709) (lf 1098993770618060882) (lf 3260709) (lf 3260709)))) (node (node (node (lf 891803995751956615) (lf 3293529) (lf 909824986230177800) (lf 891803995751956615)) (node (lf 58827831877675) (lf 123154966675472) (lf 972868784883171366) (lf 58827831877675)) (node (lf 1613965) (lf 1008911882130030650) (lf 1613965) (lf 1613965)) (node (lf 13577380161132323209296) (lf 1044940127917113380) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3422724115) (lf 89620666974236) (lf 8560027917512914272268) (lf 3422724115)) (node (lf 33538661834773) (lf 1080949679992766492) (lf 1098981670956531768) (lf 33538661834773)) (node (lf 47834326425623) (lf 136352864632952) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 1004421476105519154) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 123157383241780) (lf 7748380189865518874644) (lf 14698111115)) (node (lf 138001394393267) (lf 136347495596072) (lf 9003002007648207601732) (lf 138001394393267)) (node (lf 123160135155868) (lf 14965735432) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034753) (lf 1099000917779185732) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346513) (lf 123159665205334) (lf 6936741473815424745508) (lf 4362346513)) (node (lf 680003) (lf 9150449847353957941294) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1004392886789505044) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 666609712007053320) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 81367618715656) (lf 1204357)) (node (lf 29140078370853) (lf 702640715028725776) (lf 90165322645540) (lf 29140078370853)) (node (lf 127007486189767) (lf 864790092823658548) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 945837291984273428) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 990895278289027080) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 819740897712635932) (lf 93463857528874) (lf 11142328850567594819598)) (node (lf 184723389923344) (lf 1080973874617516096) (lf 184723389923344) (lf 184723389923344)) (node (lf 16846315731) (lf 105014501179430) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 95668450738216) (lf 76971183112204) (lf 10182981046450943836164)) (node (lf 134702322573477) (lf 8321859624) (lf 1044953867785797688) (lf 134702322573477)) (node (lf 1549304248486510676) (lf 1117005965608026190) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8389615707) (lf 115455096930360) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186381) (lf 123158390063162) (lf 990873288056438804) (lf 103914386186381)) (node (lf 33539064438813) (lf 837768490630152236) (lf 9002983996548232970314) (lf 33539064438813)) (node (lf 942183) (lf 122610311200776) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 1004421477716131914) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 891802890870751240) (lf 2483101701)) (node (lf 56628540153895) (lf 783705505637187600) (lf 8560172045895129923620) (lf 56628540153895)) (node (lf 1044953874296258756) (lf 98964368687156) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925323) (lf 765702102982148132) (lf 1925323) (lf 1925323))) (node (node (lf 3154255887) (lf 3449251) (lf 1098989367538040840) (lf 3154255887)) (node (lf 16107552912) (lf 7084387479601361141788) (lf 8560235099588448108586) (lf 16107552912)) (node (lf 1089990970752647314) (lf 1008923977160769600) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641320629) (lf 122606955462698) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10256777044238822162438) (lf 105564055535660) (lf 891789697402585100) (lf 10256777044238822162438)) (node (lf 93696104730989123407855638) (lf 837769590141796392) (lf 8117513251714218213436) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 981902374833176662) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 122608163618876) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 107215269625920) (lf 9002893894868871446548) (lf 270363)) (node (lf 106115557138589) (lf 109964048203820) (lf 9003056061838852423768) (lf 106115557138589)) (node (lf 1990819) (lf 1004400582834143244) (lf 1990819) (lf 1990819)) (node (lf 3227927) (lf 127550328922192) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 1098969576328445960) (lf 1006706695)) (node (lf 22542605918217) (lf 981894679593959440) (lf 9002956954059747770404) (lf 22542605918217)) (node (lf 14698504331) (lf 7896134305132256542774) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 1004413778584485924) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361898509) (lf 95668450910254) (lf 6936642381429482881036) (lf 44531361898509)) (node (lf 133603213598867) (lf 1080973872201596956) (lf 9002920932959310135346) (lf 133603213598867)) (node (lf 48933972254741) (lf 981902379933450326) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 105015306289202) (lf 16577880247) (lf 16577880247))) (node (node (lf 14496825494) (lf 95668451049518) (lf 6567779561946705330196) (lf 14496825494)) (node (lf 35737953542185) (lf 13422460968) (lf 945863679390908484) (lf 35737953542185)) (node (lf 9224371956382669815962) (lf 76972189384712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 945863680263340100) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 1117005968225271886) (lf 9003001981259928535060) (lf 1269903)) (node (lf 11806208975238779568160) (lf 136347495596076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 1004418175020449804) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 1004423677678944344) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188972292462395396) (lf 3440987) (lf 1098976173398310920) (lf 1188972292462395396)) (node (lf 90068884532267569981440010) (lf 1008923973939544080) (lf 8117414160427787976742) (lf 90068884532267569981440010)) (node (lf 44535523139655) (lf 963880283903017018) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194345) (lf 1098968476817285156) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570453523) (lf 837759151358033948) (lf 6936723446222775697420) (lf 5570453523)) (node (lf 64324987412501) (lf 1008923974744850460) (lf 990899676335603768) (lf 64324987412501)) (node (lf 103367511432038389123694614) (lf 1080977167783460942) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445950812216) (lf 1098976173398417458) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 107214464319540) (lf 7305676346494193844244) (lf 15944730714125)) (node (lf 102816351084699) (lf 1117010363385823272) (lf 990900775847329862) (lf 102816351084699)) (node (lf 778319) (lf 122608700391432) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 1004418178912763974) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813469) (lf 119859854671962) (lf 9002776810074652622884) (lf 15100813469)) (node (lf 1728707) (lf 981880382318870574) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1004396185324437524) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 801717702841434120) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 909808493555515400) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 79170474672144) (lf 1098968476816965668) (lf 88255274414894044227608610)) (node (lf 127007083520135) (lf 981894682009878580) (lf 127007083520135) (lf 127007083520135)) (node (lf 1080992019110461640) (lf 1004421474092253204) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887580933094851559428) (lf 3375473) (lf 990899676335603720) (lf 9887580933094851559428)) (node (lf 11745419407) (lf 85767544471580) (lf 1098971775351849002) (lf 11745419407)) (node (lf 50033618231379) (lf 7896134310629814681664) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 1004418176765280294) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645553156100) (lf 107214597963816) (lf 7231970430594467725324) (lf 10182981059645553156100)) (node (lf 134702859460757) (lf 1116988373152940072) (lf 1099005860212703288) (lf 134702859460757)) (node (lf 123709622509769) (lf 123159932780628) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315707) (lf 122610042732600) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 109964250579008) (lf 7305757411287486660628) (lf 121506840682645)) (node (lf 35738221977629) (lf 123157382332460) (lf 1098993765584617552) (lf 35738221977629)) (node (lf 1925349) (lf 134153237331976) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 1044946171204460618) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 972867685371379720) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 9150395787665754980368) (lf 8560181053094384680996) (lf 88859811084653856798556166)) (node (lf 127557845983428) (lf 9150566944242804670516) (lf 127557845983428) (lf 127557845983428)) (node (lf 15772246187) (lf 105014366765092) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3375485) (lf 127550328799240) (lf 5301985295)) (node (lf 1466419) (lf 9150422815860589019164) (lf 846774590507515954) (lf 1466419)) (node (lf 64327403610195) (lf 113263120121934) (lf 64327403610195) (lf 64327403610195)) (node (lf 136355885498548) (lf 882798991828877354) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1761431) (lf 13423370284) (lf 945832893065330700) (lf 1761431)) (node (lf 135801968320663) (lf 1080963973643681832) (lf 8560280145480326545468) (lf 135801968320663)) (node (lf 104575551798932480008470554) (lf 1080987070501879898) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007711) (lf 1099000917242314812) (lf 1007711) (lf 1007711))) (node (node (lf 221199) (lf 119860190535770) (lf 9002902902068126203924) (lf 221199)) (node (lf 105565801365660) (lf 105561438289964) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047258181) (lf 846753702135431180) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 134155384815696) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 891806189405683720) (lf 2617434119)) (node (lf 57727112241161) (lf 109960827469840) (lf 9003001990056021557284) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 1116992771199762486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 945860936114782244) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 837759150552727568) (lf 9002677717688710758412) (lf 10035172900632860393480)) (node (lf 8929061900174174208146) (lf 7896134290838605381660) (lf 9002983983354093436978) (lf 8929061900174174208146)) (node (lf 64327672045589) (lf 123159933681754) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 1004406082942500914) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 123158389964846) (lf 738671708118220820) (lf 6107144219)) (node (lf 11511308765289750364200) (lf 131954818023464) (lf 1098986069003206724) (lf 11511308765289750364200)) (node (lf 68725718605853) (lf 122605478772744) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 1004421477313478724) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 119859854393428) (lf 747687701855387684) (lf 1564823)) (node (lf 11806492703664705568800) (lf 131956428636204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 1004423672578670604) (lf 7986815079) (lf 7986815079)) (node (lf 3244331) (lf 1099000919121363032) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2885787659) (lf 3195229) (lf 111055640920072) (lf 2885787659)) (node (lf 1053944579064422562) (lf 123154967003152) (lf 8117450189224807006246) (lf 1053944579064422562)) (node (lf 100949364644900102929432590) (lf 109963646042170) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952553) (lf 860285396503117862) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 109962102800412) (lf 6567806579146423091212) (lf 12013707411)) (node (lf 31339638464533) (lf 123155772309532) (lf 972886377069330488) (lf 31339638464533)) (node (lf 135804250415303) (lf 1008923978100293710) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 105015977410616) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237020685) (lf 981884785264377910) (lf 801722101290909716) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 131956428636200) (lf 8117513257211776352326) (lf 7010609527555859234970)) (node (lf 1827023) (lf 111063492804616) (lf 1827023) (lf 1827023)) (node (lf 1157561459784024256) (lf 1004423676470984774) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12953329809) (lf 15033720956) (lf 7305712384087305895972) (lf 12953329809)) (node (lf 1459221259480481796) (lf 1008926174976098350) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454243881) (lf 846758100181942292) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359031) (lf 891789696731021320) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p35710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14b40a944b5821612d2892d12521ae132c88f4bb3a91e2ef41c78bb2a93f011ca024383879e0e0aa4ec1cb03aa053aa4dc1d303c2053aa4cd49103e207540d75497820212da733ce6d1cc612ec73354958af615f425854938bea17c43b142c784160b1aa48c1f1029d523e1cb83a318e152361fb81010969522e1fb84b4a913175411554878bc2016c3048077290b22643ccc8870f31520e0fc8156a90304f41a3547fa27244f423b9146a6974d2c9aa847726bd4fd610785ed04991fae9fa87eaa8fb02dc14b4385879e0e12a3dc167036151e631f8095050519862df86088cbb198432e85b887fb0fa41fe458b8ef2162aa3bca7d013a2bf253dc5bf0801285653d8a150abe2a02a3ac7510e8e1c42a39c7690e5d51c609f850ca8df0f3c3468691070d210e1f68631108651aaa36c1cb03aa0542a35c209010a09d2117c20d045d20b6443882ca8d3072c0ea8156845b176c028822ca8cf1ec408d5465910e1eca113c049044d08be024822e8d7b174435e52c387d205fc20192c328c720bc3dac8150f695186028822aa8bf07dc3aa87470ada1622a2ed0c3219e132484f545ba8b6137c26390c6a8b7430c26690cea8b3169c2d48726a79b17dc9e642478eae1d4c12382a8a8af0f343be820307c951563be8588a8a7193c1e580b70529514646088c31141513e327866ca89b1dac1ed5447841a0c84a23544b87e615fc2be842ca88b1df4a225449810a09ca3f9c8bb0fe5511e026822ca88b15e4101858aa88707e40acc0c701cd05560aa81cd02b1510608584b8866f0f2419b543f80720ffc039943d8f06209aa1dc03907fd50e61f9806701a210b2127c20f00da0a841275437919e1faaa1ac1d103c6039a3ddc8c30f7550ce0fd9431827e055a423d3f5108d50be107824ea79b083c9e6542d837e0382a15c15f0a8550a63278233052d12362bf80d10919509e2e79423809208aaa0cc04701f600baa0bc13d03f6055aa08c3cf0e46194c3b152f58af60f3c3928762836b1a6c08582dc836706cc0e581b4a5870bdc27080ef0239224e2e082229063179403184128fab07e4073479580ea1e1e3e58783917a1e52110c22128211c4e07f86c5808e068c09742218b7616942d085d126324214a0c9417260e0fb42ea9219040a0994110926f0bc601642e992f5284e1e0c3ea8241065e1c4c11182e306160bd48ca86c525851c4e3e587870f2a224c389478f80b601da110c5d3210a175490c8265040a50642e893190b7616942d092f510621e3c11182e306160c1c17a919525d64b0c07f82df05ba0dac0a49299044244640d1815703f60f0a3c7d08525ea5064a0b930707da16ec3e8878f105a0ffa418c5fb0b461674a11908525ea175490c82652832505c98383ed0ba24c642dd92ff0bc2509c3c18830a84f08143e488251122088c20086a70c1120c684292ff00b65064a0b930707da20c49f4942588ee4c32a11c06d087e10aa389c2070bc6097c02c823f00ea506c303470f8e261d243875419807200dca0c92f4a82f508c1f49416a847505ca11882d0f1e1f442ea90850ba24c642dd85a50b4248641028265044611a4171830b060e0bd488c919525d64b0c11080ff05be0dac94c54238b760ffaa10c265257d507e9f88824a83b02cc0c8819d03cd506e14980d50cca0adaa0cc5db2431505e2e992f4a82b16942cf8280a8271b740a48344a823172498b483b907622ec4124409805200542044221807e082414485c70441100e2e1804309c2100aa07c4cd01e20472a06c5c506160892a05c6dd02921432a04c11d0f631f3c380c89d0f611bee37d87010ec5501e2e78228a80b022c05954038af2162aa00c6ff0e0e1d8a9ffc6b10b2e18229fec31d061e461a9fdc3f1086a102207ec08b05320a0207dc0fd01f6079a9f6c5e3000e182441bd3ed0fa900262f0883700111236331848ca7f315fc3318490a793084c18c93c8a7ef04f40a747db8afe12323c8c7910fb519be3a2866f119a4fd6467889ea7e722ec41d53f18f0620c2003c0070002178c11f53ef90624fb645d88908fbb22ec3ee4837906e18243c78898a7d720cc41e4857827e079a404c79110111e2e3c588568013002400093e98bc210429f3c60927cb1e1c44947f98f161fe29f1c033007244b2419c78710654f8641f88b310a94f7e2e7822aa7bb0fc420448438892210c3f047d7917a1f5a9edc20d044d4f6607f812e90871e3c421422b841a08aa3fbc8bb0fa91f7e3fb88b30fbd4f5e106822ea7ab178c30453d3820204ba3d3c8a70f4d4f460a18147005d05060a28141005d4f3e09d8139005d4f36036825098a315ec227848c838b07140df871906d22d463988b419016233c45f43dd878a0f72362c0ff05b91afe36285a10d7d2ce659c835906960d5c5a04b39967231441a68b5096730d3c1ad8b38a797083c152827ca79303fc34882dca78f07c409e8156a787073c0eb81b0a57f081411051fba78647ec95f53c1a7824f1c17282f924054f1e96582e7244d47ee8fd922f05ce4b3a9e1d3c305fa0b9417c920ca78b1d3c3a38167070547ee175830123f54afe95f93c3a7860bc418391f8a787487c17692c8a57f483c95f82f525dd4f06960921705da4ba29dfc06500d2079a9dec047025d4eee9dd93bd006600dc86953bda776403c01e8feea77700d401d80411fe1) (ReplayFast.packedGroup 6 0x17b4a1755118ed60f72a87c5590ace30fc61a815f0e2e15040c484cd0e5d5436a22852d1849542e0b48554aa1317dc21554f7a9ee30942b681f72a05541e0eb80e6a9ef53dc3be83c2a99b533461255058e2e150aa81c52d0b0954062278554a9ff07f42c454fd88a6025aa7dc44f0919071638c8731038a22fca1b8294a9f307dc2b68588a9ef3094a2a8c42a9eb113ca79c1710e4a1552338c415091519ae338873b0cd553c60f694ef8ee20f72a76c5690b1153ae05a80c517d2193c1358294a9d31ea440f54e787ba0a443f4881ca9cb031ca6c54e38b961882455c821115553863c08824a9bf08042c454dd8e2e1cc2a6dc5d5045153160af8717093e1502a57c56118691ef632882968f4f1e9c3de54818f1620aaa3ec7170a81199e3268666a8a35144398546183ba055aa2ac52d289f07f4a01544d809a173c9eb5449911e1cc2a1fc08f012a1f6a3d6c0110f5950ee2e4861ca85707243e3541d81c219b43d5c7ab1155503632b848e915f170c45753fd8b9252829f4c4150a1d224e38b8892a587042c34d82de94f7004c00f812e91ab011ca0e48d387a25202468c3e9287d233e10794c4919b1da4a2748c38ae652ba460c03914f5210e0428842917b083ca3048bb879651f245bc57928a922ce1e2944c915b0fa4a1d48a780864b0a452c6312891224e2b9942a91130fac9f448878082503243cc2051125208e18d93fc81fb084407e421d840a08721efc3c507bd0a561e5829484eb082413a4277841209da139c20904e511361f6844c881b0fac206441387d6104a120c207048108fe103823e852f0f2c14b444987da112219ac3c90669088e1028222843f081410f4225840a0892164c20b05910f6e1e283da87b30f141ec43d7878a0f5a1ffc3e907fd0fee1f483fa881f0fac207441187d61042250c3ef0941129e1f784a689470fbc251453f8ae614fa2a1c5730a85208641188209027208c40947f190461fc23d5c8230f55072644481c88f7f22243df4815911221e23d4c8890f511f4e40a87d28f4b20543d2479b902a1e6a008c88700212216443888490df221c43747a3910e1e8a42cc88710b1227645388a48fdf229c3f747e9914e1fa207cc8b701f1217645b885c8ffb22dc3fe4863916e218a447c8c3118121d64618874901b230c40647e591861f923e1c8cf0f851e36467878c90e7233c439480b919e202a3ffc8cf0ffd223644e88ac91072274441486d913a21b2403c89d100d22064598880909b22cc426483f916620fa3d0c8b30f4121a645e8868909722f44254805917a20123dbc8bb0f6d1e0645d878090a322ec428474591aa1d12445c8d10e891f1e46987448f8723343a2459b911a166a3dbc88b0b351eb6447859a83931f1c0e4478d8f86072209bc7b7026d03e63d680f880231e3400847898f1200423c2c78500211e063c0801086cf0f1c1b34369878e0da22a0c5730a8113c62ba84f089e715d427944f78aea13da27ac57509e911fe2bb847e888f0fb4223444b87da112a222c3ed088912961f784a4a9930844a64458b8af2162aa38c57d28e1525e1fb9496844f0834113546b8c6251aa123c0cd048d510634d944088070fa42015407841a501a418c3eb10614fee2e693fa85530f4c1544229841a08a2248c57f092109f6108827c85030844140427f842209fa2a7c57b0a9d117e1fa845e891715fc24544898afe1222247c57f091d0d0e1e88342868f0f441a3434987a20d22258c3f709610e1e1e7838687030f3c1c0437f879e0dfa128c20f04a10936107824c84a7083c129428384220a0a9e5c08f27950b6610982d885bb084c16e44b987ee12e2259c3f70965092e107824a88570fcc21545118afa1442287c57d0a1d14362be850c86830f441a0434587a20d12170c21305c10b6e10982da85bf084c16f428584220a12216c3f3085910a61f98428884b0fcc212442787e6109a25bc3f7096d14262be85088a1715f428543e5879a0f922c3c5790b0d536632b8c508aaf15ec2ab45538af6154a2a8c57b0aa115562bd85548b0b15e42c245838af2160a2c4c5790b1152fe1f994bea50f149c94354d78baa508aa4ac3f7292951e61089478a88f1764a23422d841a08b2a05c57d281506d610981b4a8270f44a0954d580ca50ba127c5f7049d1f163e281c8a9a7064c0f35463a8c610023d9c8870f66046aa68c55b186921964448864900322dc40054cf8e4a30faa66c52d1885532e1d28ba0915f1ac4200882d115d4a060778abea2d745ac94054c98536023c14054c7a8ca22baa62c065019250baa61c5f50bda1c2aa60c1fd0a5a055aa5fc06d0bee10b2064c0cd019200ba200c3e9080152f600d85a3045549f62d58023285d45be1e886d3027a0d1225ac3f7096945ae8b5916f09c249f28b5c4cd099245aa943c13f250d52ee10685ed27be004c12854b983da0e3ca5bc15d031152d62669362a96713842669364a963172431047c190461f02a57c1610e36127c2a054ad83f2053aa55c51516e552a62be85790a65529e2f68620a94b195432985b8a9470f4409e8340916b22dc45a54a18bda1872a30c29904fd2ece2ed94609593475c9b784cb27612afe1f480430236518c20044b58d3612d2551cbb315922afc1c68aa2a50f15f436c841b0a1d4a068b8928709964a0299cd1ab2672132c992548f83fa)) (q (ReplayFast.packedGroup 6 0x56c474195b70e9e1d74add870d0a5e56d47188d6504c22cbaaddce832b6a38c4adb95b10e9e07441e695bb06a2098c75487052806304aaddd5b10e9e0744add9403165d56f63479496ab7756c4adb8531164d56d60ef81d12b6a511c0a755b5ab6256d4adcc1df03a2053aadbd5b1079a0384741835306aa2c92adacead009a4f5c2e78ea92b6a03843778e82ab6b1d3c3ae870aab6356bc73f95b11c6256ce1738e82ab6356bc73f95b11d5a0bac74155b1ab5e39fca238df105d23a0aad7c3cf07a20b6c16c950f0b421a4400b8df127ae3ab41858e30ab5b0e8445955ab878e1c643e155a98ee253a60f794e8ab4f3394662849314b15696a9692be895b12b428855538d32554aad1c7190e6156868c893130616485aacfc041043956763bc94deab3708042c55599839e1f6aacbc7812b2b1ebc08d559383aa155aac8c0772b1f1e1c111558da87a0ff2ac5c1710e4a154aac4c0c1018600baac3c15d0e320d9aac2c203116d54fe1d7826b2a7d0cae34f832aab07171c2004c3f873630fa166c141005e0b341a2541981160844a0c46678c06199aac0c1490a2155fe36386f6820b042408281e6aafb549c09e831102a555ee0b383b5035555e61e7816703cd55de0b38384998f29746758493198d55d629693dc9a8b05a422a8554980f0a0432d8c0694fb351453e84931a1d55c633180d1091d53f60b280cb29f954761c6826b2a3955ae18a954caab30b8ca8791faaaab0da41ee880d1031551604587e29817302c1ff47e38c720a0234ac69505bd1cee135838d051e1f8c3f49437103a0a5439d83dcaa631a443605523a99e05c4a9183848c4b1f0caac46238c461674312552180b20902a8cc63d0505310e6218188aa1f03fc16c550d8292143aa7bc13f0a1d071613581c4a9d70fdc1fa8550a9a31a4435e54cf88ae05bc2aa54af889e52baa66c1350d9650aaa65c16d03cd52be3a3874b28bf1554624c1d70fb5311ea8f818a98871efc4084c3f82ba1c64a90818a9877011c0594c35827e4fa2616c1d70aa9166e9f2859a984b028460ac7a5105d302e3048a3fa7ca209a449d3c301cd038644994cb01c2310c4bac1f72a75038607094cb1126310c0fb858918921df4a5740e1988e038451f889303e6532c612950318850386a65889301c253dc4ba84931886309461681f728be16242c28c490eca1df428f8c15187630d40f783dd103e2054a808c3f0e2e127c2ad93370a82230ca20815b0706302aa65c8930ada310aa57d4cb182951461e79554a65b4344822826321152ac60fa956a9127224c5588c43040253342c24c078c7e1f6a5d0c5f308552ac6558950d182a07b462483a72ae2310a449cc49147e2e846218893188e2fa63bc94fe91272e84558950d182a07b4a88881f0f7e20540708493185a2fa404c94af074e07b4449818b2a8a057ca9894cf18152fa655894af01c2124c6168ba11562543460a81ed2a22205ca1b881f102a1dac1d394f71126449c246932d013a2fa4a2994490e32210a5d0cc431562543460a81ed2a222064447881f0f7e20543b583a72a1d2cce20c848a92e71eec0c548cda79a10f216ac52d288903860709451015e312462182d5182a5344a2842d581c251440578c4901c251440f982d501cd1fae09e815285ab03841588c4705562fa45d088cd1142223c44f94370ed20f2c599945103e653dc4ba8973016a075c9e180c1018653aca8c87eb035615646058269180e0e141bf82d50e2a00bc398804d05160a1c874557382e20e0aab0c5d90451548e140827d0c7e548aa0ad3db04520054a0a54519892514455894f717420ebcab0545195625144a7b81ed1886515c60a54518ab22ac40708c430ace30fc38b8ba1075e55c460a82ab05622fa4a288c46aae354443b5881f103220543df888f2a1d51463b49451119955be0f881aeaa4b105421b40e1974228fc624950d182a07bc3b583a501c20264a9294e917d202e4616956d88d21232070cc492a1a305407094d1188555ae3bd83e481c3038462455698b961b02070cba1147e2ac404e80e1182a5436a868c42aacf11c42c4556583ee15b4a9d54d183ee53dc2b681b128f605a46058c3f07225344998556387ba062caa1c7bf103d50b633282ba81c328fc0f59511103e1efc3d483a72a860384a168be90172157c61694fb187d5586a579330aabf54b4200555d8c9a02e4a0e553d827e1442a14c15d2a791fae32794290fd619b20b1c16302ca00baa9ec39b2a7954c60ad815f2a61556e347948caab3227c33655578daa1d8aaaac71f0706554e34a8762aaa3194414a554f83ea51eaaa6c04d27ad552e3049549a7ca1f2aaa3c03f014555160ae838f031554461d39510aa8702dc0705541809a053aa9fc15d2a7b1c641b4553b8ef21622a9cc63904fd54de2eb93dc90af15f442b55358ed65122a99c88f1031546e093951aaa63155461f552f8a4650c2a80c1692a0154b63e9882eaa5707740a747ab8f560382a94c7250aad13d6365813509e9549e09e8344aa4b02dca74c3dd29d2038216bc71f02d60b5c1c3552382e21552a90c7312a3f1f04465551d82c21c6c1b447a783161e9c07054f7a9ee310aa8dc121005d224e220844f112630faa8bc1cf2a2d546605a80c7052a1944616551783ba054aa16d42d031554563bc9454a8930f74a248818aa27) (q (ReplayFast.packedGroup 6 0x18225f7ce4d1da2170410a8bef153235ac1124d799f023a4c54c96071c9a3b442e08daf07fe20949f98f4f1af235a42348d7f1b0a0214318847708913d3e41787d315323e047268ed10b8208545f782651ad621e2749ca992c0e393476885c1042a2fbc6d78f411d7a35cc2348d6b04ca3d1c7a78879010a18c423b8e930f913e067268045007a00dc6aa846f1ae53bce23b84109da32fbc54c8daf1f021d7c0f1874f03a23b44237847108d216242488f9d1f6a10ec23b8cc49da32fbc6cc8de11da2163cb104ed197de3784b168e4d1b3200dc10a8a991de658bc76886311f3a118c6b58f65044a54b4b0c562fac0e2a62b16ce4d17de2a6414496071da158865f78a991b5e3e0402d8e4d042a1634b0184631f6a3e7423b80812c461042779cbef1bc239346cc8037042a2a641e883d32c4208941718d6b049a57342e985a91de60bd43618fe8ac432fbc54c8daf1f021f243e893f3105a58647b284631f6a3e7423b808108915866726803707fd3936b0c8e4d2c4235840198da8ac335884726961908de391a44ac83f112958ae9f888910c0d58a6a1a8df0ac4f178430356258f3a3a4e9f984489cb31e8c7544e4d9d262fbc54c8daf079e0f441e9824b049a015400e85a7050a58847378e4d1c6a391c2378da900fe118c72c8e5308ee18c44449623a7d61122b0fc01327b93a4e5f78a992c3e3a4c737561fac3e58867498a98ac3f0f4c54c83d1049601542df83ff1ac238fc417879b04ce01dab0ec68f2915586e078811aac0358041115619808a00e46b04fcf81e20f3c1e895e305c21a447e74e3b81de03c471d95e31cbd585ea1e84009d2f01fc0408ebd1d2e3d1ab0ac3010445584e01c8401287a01d2b08c2670072583e417960d8f3601da749c3d107a63a4ab05c5d906424f5a749ce9307a20f4c1259609802608aab03c3cf07a20f4c5f3c27f17ce09f2b02c7990f1d580eb0185c10b7e391ab01cf650b8e39baafacebd050e3cb2af4c59d0b521aeaae4c3cf07a2552e07f82e098bf0d4462f53f58d1e3bfe2e886ba9dcb13849404edb9b3e1bbc6b64ed78dde0382759c04104c256426b5c2e327ea35acaf48eb31ed535ae17193f51ad638ec76b8e3e9d6717447594ed785c60f3c1e682e50776390a6b5c2e31dae35ac17682e72b923bfa759c3d107a6552c3614d6ba7ea36bc77c8ee51de63acc1328d6a9d673acc02295f5257d3ace1e783cd2ba23acc14383bb1db557d63e593e52b6a57ae37086be9daf0b8c9fa82f506023b5aaf4ce4705ea3b82ae9d5490c09557eaaf8222ab9b0f3c1e883d30496007c170954b8b520932a16c82d08014fd61e783d107a60b6c16c85a9003e094a7c3c3cf07a23dacae68ee09dcb0f3c1e88ee52b9a3e1a756c08b05093aa603f80a09d4b01d4a1686068f0f016c3c34e97879e0f4c31f809505093a4e2ce824c9d1700dc17a88788b37166c3044e87aa92181a5f7cbef15313a0e31884489cff1704aa588788f0f1e1c03b4e7b8f0e4afa718c8590fa1004600887d09b5f0f441e98d658bee01b41294bef87a20f4c9fa47b180820bfc3d84be78b4e00741294a9997de3a2c54c8e3117ce00f4af44be797de3a2c23784631b5e3a4c6b28daf1cf62a647188be705c60f4c1e682250b823aa433d94350575359673d80811d2e1f443d180a101b6359273dca991c6257441448e7a9be30f4c1e682b297df2a6471880450b8e57d475295eb1be22f9c1718bef09b63ab418f8e872ba6580a5f7ca991c6201142e395eb1be22fbc5f382e3080220bc41587d3111a088c11295d31d0e0c7c7418ead06ba39fc35855f5953238c45f382e32bea11ac74585c7008a580e11296018fa220b41ff55ff810257f63e887a3014557ee2f0840cabf30214318844aabef02040514c87871e0e9c64355f5953238c41e783cd2ba657447438e7b051236bc0d483beabe710d431155f183520f3c1e683beabdf1bb426c86b0abdb0e6c5d64c718f9e22343564bef9d062a6471895df1d52098c5f783cd16152fbeaef8ea917ce0f3c3a7875d07a60f34ae995d11d0e39ecaf58df1063e3a0c756870b0dde31c41358beeabd7043cadc55e988de36baaf3c7051d371a3c35d4e7f8d0a3a6c73f55e58082046aaf1c3cf07a25786085869b05c13a6e1e783d10d021a0c170810b1d35577e1e983cd0cf60ad29fdc04f27f5577610e87cd0141574e54c8e31050e574aaedc7f10e892a66a6b8a98abb3176411555d7879e0f4cae355d584fe09f42cf801504552a665f38a99063656e254ccdaf17ce0f3c0e881d9079a3a1caea95d7064237c40d5817d15322a6c1c88aa4abaf36bc74395d51d0607440ec83d1079a575c6f881ab02fa2a5c54d83511505575e7568e8317ce1d3c3ae804d27be3aa438586ef079e0f340948aa2abab0a2cae9ce7b2ba30f3c1e99538ab9f1a1407787b306aa531e08d94c70d610ee60d183b8ab9b1a4416d47cd8f421f32ae5c1a5277957261e783cd0775571e045827c8f63046c3d888788827178402d8412ab8b0104ae1c11b0f62088aadac5e10cc156be27c948c980313e421985eb08552f9e6008e7f2b5e2f9aad9c6b12b6322343e74c01ab6a38c4ad98be787a20f4cad88be7079e30045ca826b2a7239ea3d9c2c70f661feaae0c51302a156fe2eb95bb8d1e1b0aadbc6850d6150b606a942cab63) (ReplayFast.packedGroup 6 0x580e4348826abeb13842658fed2c523f2aaf5c073013e56ee3d08796ab03223444b52818cca19126e0cde50b7e56ec6e09603250257ac6d380432c5a100441393e52b021b84b1686bf1bd60c2459555eba5023794afa85d12bd60114aa68dacabd7580caf7879b113657acac055f5ac5e375c6f296030b7e37acb1084c92bea1002b17c57d0af6586ab10d281008a577c6d65281a50200e46ac528185c63794b0185bf1b765884200882f104e1f4c9f282232b0236b43778deb06420c5c6d392811b6d58866f285bf2c5a369c2be857b2c4236b419081231bd612cc2648dd6ac5b13842658deb1bae58a63479494ac430b8c11187d10f3257bab0dc101096558661fb9440ab7756ecb01d6031b75584e0d3856eac07099c6ac55bbab7616fc1ff882f104e1f4c9f295812c0636eab03c30b0445580e37086ef1bd61afc171831d044636b2afac82f0f3657baaf1d5e31b9557be2be857f1ab21e3c03b8dcb00b2578ea5f8db2abbf1754aa655bb808a010c6d68da72b6b1754acfc31b2a9956062df857d0afe56d46e594bf27aa36caab1c6450c6e11caa98c72502e20e12a24c76b0e2e5122a84c06d2a1154b63b98710aa0f28fc30354df8de6097430454678396541a7fec77529bd3fa62de95ee9f9f0d8c1414fb580c608fa6bcc0811af13e7604080f102fe14dc08e87af27e621442258f818b3212927a0c6391e813d6e2f5842890b321643fd4f4f84b2181a7a3c307051a08927a0c36b05053c9e37685169e2b0a643f14ef3853250ba76dc1690aad3b4600680769d4b178402d84109aab17846aa4e758bc21822734c13f0a15397e36e95809ca710fc2124e4d808a089271dc03d006e3ff271ac3192a6138963b78e1b87b622e437b4e159532095478147ad9dc22a6411bc3311e0508d61038235046e1eb26fdc1ed2ac537c607b8689094937b62e886c29b530e445cc4d998ba256ea45cc82111712e3e5c78233161136261d38bb49ac31fcc1634aa38b3e1ece2d786ba8b2703bc02187b2850b0f3c1e895e3050a164c5518e471b52397c6c48d991cea0c6434883131bda0b8471f84cb002e00946f880b3153203546b0805904b6584a6f8c1d103b211c40d74c6d873631b26ccc2851546391c2c98da91b123664ae48ded00860f3c1e882e101d2578c72f84c905c637862018d9f905e1ed408d4d999b32578c72f8683099216bc6cf8de11c69379e3c087ae9bc311c42348e691ca602143188537094a4f842254d99abc6397c264868305c6001471d8ded0622390c6cc882b111a1acc39484711cd1366672f84c9080136261e783d1079a543c16d8691077639d46f681d103b2390c18484711cd206bc394818115652a8e6b68aa329ae379a6b6c3cf07a21a4418b82da9547356ca6b8aa31b71356e1e783d1062a543a551c3cf079a2a8c18783ba954707440ec8dbd03561a7c1e7874f0eba0f34aef8de10e161bbc5514593850a164c2de85c31eca391ca138dc28b270a14af183cf07a2356c2df8d6d0d220b8416d8317063203a472f85931bd935b673a8de7284e3fa22c9c4cb0086164c54c8207079e0f4434882db05c60c5c6d495d71c6a046c3d784691ca602143c080591ac1356e15f8e471f0e0c5c7b54285abc60afc54c8215050a16ecb0185c70b8a370c7aa8f871ed60b8c18983190d22575c7818f2d1c063af412a80411db60a1cacf87d128ca046c2608ef31eb50a166f88e4d1ada0a14af18a991b3209546c48e251c2a3b44af18e15153209543488d5b0b9612f47798e1a9b132a646cc825501aa393402295e305fe088c3e894650f323a946fd8f150996362278acedb1532011412a82ff2b853b6e0748fce9bf7578c270961b1b1136667268d6d050a36646fd80452bc60f3c1e88f1509963b6c793869105b60b8caaf4ef38e0a1aea76dc30b1d5a088a768ce2b0992356e06a8a991ab60164b094d999532095c1e983cd056a19ec6cc4e4d9ada380c7268df09d5b133407894669c9b035415f8e4d00822a64781825504461f443cc8d731d4b01640384e4d85c60c2c7c34d6d850a2a641e783d12b92543c2d782e3062235b47b28dc31e063cb46cf82551d7a0a1c10f87d10f3235cc01b8e4d07a60f3433d82b89c9b2a6402c80d500e108ee11d82710f6d367e1e783d31d5935b61e883cf2a1e0b8c9e495e3153239346cf8059008a35b4ac84e4d808a557c6b6ca9904aa095c6b64d9f9b1213246cf4285abc62a641e783d104b20a1402295b927925724a87868105c621e43e887cf0f3222347268e9380b201da726cd891b3e3b6c26486b09b5f13246c2c6ef0d610a1615f83cf07a20a14171950f1f0e0c2c7014285abc63d541f78dc31532178c12c8207079e0f441e98d8505b2543c16d80251c061a042d78041050a21e475e87c90f6e18c42348f469b0b370c54c82591b0a21e410f80411c06575c18895f49b0b35cc3e593e50fa21e6454c85e304b20f4c1e68059006e3a926bcc537089535a62f0805b0c0e01d424984109aab016c7794a99953211bcb144bef80ea52143034a999af22fbc6c28d551532581c72682891ad136167268d7917de2a64b038d7f1da217047a796189aff370c1448ebc97df3e047268ed10b822a646d78bef04ca4afc3e88799105a58643c78f4097df3e045f78f811c9a3b442e087d1105a0ffc6b94d6b8de6)))) (q (q (ReplayFast.packedGroup 6 0x45c3a685790eb613bc70f87090dda3f8a277c4ef1c3214dc04c81e503a615ec7098d9d1abe039c7d64d9d9c2602640f281d30af615fc2178e0b1abe039c73944ef87e202041f6857d0af651046fc94950966082c2d480e9003e512c6af8e0b1c2600cc23b805b0f0a20cc75244e9942202640f2857903a615fc6ce8d912c5e3e942778fa11f1610bc0738fdb142236746c88fa509de3e847c58f7b098a13a27c5c74d0eb61c2ca5444e99f7e02640f281d3085e3e2c0738da308ee036c2744f7b942236747d2853709de3dea7d0d62f0e9a1d6c2bd87091f423fb429b84bb1a453fb62bc8fd31fc713446944fa18af63f7c7e184c51f4113be6ce8a111b223e94b178fe309dd3eb606d8a5689df15e42bd84ef1fbe3f4c25d8fac89df045c37684ef1f853f8e370962f0132045c0f285790afa074c2bd857f0a6610bc0738fe31fa6368c7df8f8b0a6e39ca7f1c57b0afe1bbc78c8f131e16131429b847719e53e9608b8fa51fda3f8c3778f0e9fdb1d343ad870a9fc73e94b178f93098a15e46944fd78afa15fc2f185e11d2a52fc7b94fcb8afa15fc2f185e102f73a34a5f8f4481b305ec06c8e29013d3dee3a6875b0e1615ec6914ea38afa15fc75194bf1ef53eb629b8d1e9d6315f42bf8eb1297e3e2a7d0c5371a45379607f82de9b3b28447f3962f1f8e3e6c04c81e503a615fc7d08f63009e174c9ee8fb11b3a3f5c21780e71bc9367625f8d9c9f4302641fc84729f3b1754ab54d839d4e52fc7bf4a119422360c6c84f8f8c7219126c8c09908e5360eb148fcb1b0636447e38d9d1f6202640f285790afa074c2bd80e71b2e036c7f68a789b3b3ec404c81e50af2074c0738d9d1b2d3646b148099022e07942bc81d31b223ea47c780e71b3a36327c7cfa9010202640f2857d03a615fc7c784771eee52fc74f80e71b1a016412f803301b601d47ce87970aba1e8404f4f8f8af215ec2bf8d050ab634426c8c5372c7212ec7d68f8f01b636427c7c0991f41360e04c81e50af2074c7c98f971f363e3c25d80e71b3a360a7e5c0992c5207942bc81d301ce3f8c7c98f8f1b063f2c06d8a6f0af215f47f6c49f14ed3f8e04c81e503a6039c2eb804f27ba10bcb14857f1fc63f1c7d88de59b2e37947bf4fe3813207940e980e70bae013c9ee842f2c5215e42bf8fcb0a6e3f6e7d48d8d1eee036c533c47714cd3f2e7c1809903ca074c07385790af63f2c04e8a789f9702640e9857903b615ec7e581b115f13f2e2eb804f27ba3ee618f85310d7d3e762bc857b14f12846b14809903ca074c0ed857b1c46383c0d68e190a6e3e747dc8d5f1c26039c06d8a109f73383c71196291c3214dc04c809d1f4307942bc81d30af6039c53c4f9d8a6e3e0e2bc857b17b93da62e0803d04493cf629b8df09e4b0d94a354ef58d2203fc18c82de9d57511c72b4e4d8b8e3932714d5bb00e9379606d847709d229826cec0db14dd229e03185e5082113a62be857b0afe298c24f8a6480bb01743c04117822e37942be857b09d23f2c1fb94412c5e12ccb148ef51c5203a47f682f708e23f8c26f846f1ed2170c55f44ef8a6e13147ce44e9822e37942388fe3022e37942778fa10a6e3e74261846f1ed1045e2778099022e13a423984e91fc6174404c84ef1f4207940e9857b0afe3ee4b148fcb0a6e229c714804f27ba58ec25d8fdb085e36740738f831ce7036c23b8a64914f02640e981db0af6043c0bf81ad0a6e131c57544e9ac7a13a471488a705c637b43488ef505d23c92453c4e91c5200ec2bc857b0ade57d40ba84ed023d13a604c8eab03ca15e40e9857b08d658bc2b78fcb0252069c7dc86bf1bda3cf42d4869109d23bd42988f251b3a039c17280db1471045e7f688a71fc6045c73996331e4939ceb178fcb08d63da4264962d1ce6171401e8401007a17142bc857b105e1f4c112828d2c263cf2b16c5790af61754b16856eac670c0417e9632822f3fb4714803b2c863f2c08b87011056100cb1e411781e2590401d85790af6045c0ba856eac8759042be857b07ee51042598ef501d20bdc235811b1ed21c044158402ac831384b1ec46b1ed1229e453803b2c7a38a2453cfed2c7a229ab1fc5a905b958f62778fed2c5e3f2c262963b9f4258e629b8f9d8af215ec68f48a789de3e842be857b1c5205fc26f88a71ed20fc45d98e730b8a0c2c7ce811f1f961c04a2087cf1dea088cae78f24914f137c0bf88a708063bd441796310f6a3f2c078811689df15f42bd84ef1f9615fcb1c845f004a12cab1cc4ef1f9616bca4a44ef89de11a46f244e98afa15fc7ed8e5309d158de18f86c29da715e469544ef89de3b4c71456358af615fc04a863f08bd3b4e2bd857f0c6e118c2338fb908be3da47f1807d012a00fc2618ed307fa20bc3d296350142036c6ce563585160a24b19cf3d2b6a39ca277c0f10076118c2338f691fc6132c0bf811709db1c0441583fc88fb13bc276847d08f650aa05ec01d016502ee05d80bd0f0108be2ec822eac6315f42bd9618ac431a4436144e989d23e0aaa8c0bf2aa13aae2bc857d0af658847558fe31a66526cb178fcb0a6e130c7d084631ed13aaeb10846b1ed23ee42338eab1f4158b6094954c9d573c940f085790afa1d6c2bd857f13de33fc23b8f83297e3aac1a38c6506623bd4a208fcb0996132471493c91fd958862be85791a35) (ReplayFast.packedGroup 6 0x373c6eb87f5085e35646e5803700b611dc13288892bde1f5e3cd88388dc7281cb1785d10886045c37187d71b6638e46e38dd71bbe013c2318dd327ba373c29b8b6508ee1fe46e54db38dc258bc234846f08e23d2c7ac8f630a6e2d942348f4b1f9617042be857f1ea611dc7a294bf1d1a0964304889b0fa6088c01b8d7696cb15e42bd857f1a091f5e503962f0886045c2be857b0afe37042348e0104c609642388f211d0a52fc7858f191e1e3c4c23b84c30a6e33ca371c1170b821b8c6f98e070dc6281cb1785d10886045c5b287d7009e11ac231846f1bbe4f746e78dd70ff310bc3facddb097658e23ebc5c12c5e07843ad8fcb1eb23a341a38f0727923b8c34480f706620b1c3fa87f90fae1f3c12080010445316602c959096cb381c3718a072c5e110c62c8da716ca3d6262cca072c5e174422181e10eb615ec2bf846b08c611bc6ef8dd31c6a373c6d98dcb1bae11dc6db83490a6e36ec1988c589c0f281cb1784431c0e383c6eb846f1eb1383e2bf857d297e381c37184430af215ec5b28e391b96371c6ef84631ba6373c23b85371a092d962bd857f08d211bc7a58f4508e23d8c7a9853708ee2d92703c6e3022e38062e08df3808a58026d3cdc11b8d1b8e3718116940f382c22181171b4e37bc2e08df308de381c02283ff105e1f4c7078a071c02088a707c1171c3e382c6f784431b4e17042378e07008a0ffc41393e50dc21824700c2631bf9281e2348e0f08de381c2e0804507fe209442884711c46380434786911c32281c6fc4e0185c61af26fbc5d31e5d37ce71784431b4e045c7058def1be611bc7034df39daa11a470783ed0b82081470f804507fe209441787b70fa6189c3188df701160a0c6f9822305ea0c1c7008df89be7096407e8df29e9f15ec2bf808d08bd3cbe02593dc9c030dac7004ed58afa15ec34186851c3258646fc4eb5885e4f7271ccdc108d6371a719c0492bb1382e2218daf29ae369a50ac5bf09b60fec4158827111a4f949ff4a078a6e130c6f844438af615fc22196351d6a18dc231845f002a3b547058a07291238e2503ca070af615fc31b845f002a52246b14a0788c6119c04c811703ca074c0ed80e7142a1e9441784f11c963d8c7a995b501b63cbc0d8828b0306281a50ac57b0afe18dc22f807d08ce285406d8e5d1f6256d479b8d698516352e0c180a2942b02640f281d301ce15ec2bf863708be01f400a846308ce045c2be8ea9013e0a2c0ba8d4b142a397472583ff104a20bc4138e4127e21e6c9f282671ad201d47288059297e38ca50ac1170e9a1d6c2bd95b52c163cfc79d870b1e021bbc50a4ed5a91237ba51fc55f1a3d198651f86609d8300cca434ebb8d061ac275bc49f19e93ad601e81170b82110cb1a84631d760a2476083ff105e1f4c2e08eb71ef6098c111830105ce3b543848eb49d77110c231803d022e17047a7882f07fe3aec7a94f4f8af6110c2bf863708be009403e8015007a045c2e087a50fa6028c95f8f6902ea098c171812f1bf93aee2bd84430afe18dc22f807d08c600f408b85c11d761e8c3e892bf04c63c1a75dcfcb007a17040508ebb1e0e098c74392be9d7715e42bf8e1389262f42453c477114d21962f1805904be08fa355c5c1284113c62df83fe89d32bc404e8a72888713a4221846b09e21aac01e8e0a8d5736bc2bc857b2c26384c432962f1cc6045c2358d4b1c8a0a2c71c8ebb07fe39e441584c90d0622347a786b107561aaa7a7c6ef1c813aee31c846b1a961d540ed85d1142219141c18665117a0ffc71988270bc64f94303825d1c812196709811708d6352c3aa857903b615ec144828d10ca1744508856f034e0ffc75d8383104e18e445e93e50c8a3a2433285e31e9d21961468e13022e11ac6a585790af60ffc43296131e7d2196415888d022e11ac6a5962f1f3a3ce44328f009f3b15e42bd96129ef70b8c37188789d570d141254e1388d615e42bd8daf1c960a34b098f2e9a97170470944f1888613a4235811709e2382c6a58e138b7e16f472594471edd382e018803f2912392a6a5c44309d213c4705882f1b5e1e94709846b2c5e352a739c6390505384e2bc857b0ade05d405180811d55382e278846b07fe392c6d7c04d291113c6278846b022e15e42bd85c1007a15bc0ba81a71b5e20bc1ff8f4b1dc63cbc04082ed01461f347b44daf807a17043d287d301464afc04082631e1d36762f185e11abf38cca5f8e5089e32844b18846b09e23e746a5c5791c9639e473184c917a9284634883191bd9219634183011b5d13c627881168e131a446f644f189e21b8e13182651add13c62bc8b1089df30541ff44e9888613a42358e0689d3110c7078081022e00fc2df83ff105e1e942bc857b0ade05d404f8e1301b6357a221c1170afa15fc50884e91c46383c71785bd09de381c01f84db080220bc3cd87090886382ca5f8df31abe016412f8076888738bc7118e0709b616f401f8401104a4fcc04085130886111c23b8e128887387c26d85bd007e1004415888d104a4fc41f68d4b0afa15c42bd85370a7238641fb94411bf2082c3428d9d0dc61ba43db862908861f1c4328e7309e213cc03084109ce715e42be857f19fd387e2be857f0bc617846f994bf1c15367634286b105d637f2384ce2f1c46381c26d81170e9a15e43ad8e1f0e121bb469444ef9c5e)) (q (ReplayFast.packedGroup 6 0x132495755a5808a56927dac5e51f690db6083836cacdb21d440c55a5ab4a561a3e6c03d1d521f3495f566b82be311ca6e5669acb215520c7c36b065106360c681b7031d599e2ab856eaccb0dac1df4b3f969e0d4c59f459389c20cc43428592acc701a4128566182e20e1ab2fc06d285d5976a1e807aacb70164b2548378bc6219441b86068df322e437c565982e205a41e0565780d61404215436d86da0b7ab2ac79300e902f600980bcaca749441759202aca3148ca7b564f81fe0b72a42d48500e92e765ce8bd90d4a2f5ab26c0250165592e01c8075287a22b25dac82d2b612eb6352835925dd0e2e5d683a107162ed25d6cbad072a2efa6f3cde70239592635486a717c9591e0f981aa913307cc2b740078bc6181c44888990fee20b400383feac8b1a1407782c8ac871fdc4325641aa0e0ffa543cb53075e2a1ab1ec11d001e028ab1dcb1715060e9c5855639803a0a02605c5bf1815573e18195ce9b0b16f46c24d6980fe35a23d8c2670f613ace17f8eb2aa471c94a91563389aa5642a04c5e728113b7e2e08ede9d170104745562d8ba21912afac03f080153162ae94c4ab0f171cafa46ab806e1aaa71dc0451c7512b636a84acaa5f0e6cac354ed83ee53b26a2c56b1a8954460f69510aa0307f4a9748c18ad6540245bc3e9118107fe0ff88b6914b08244524887840a221ab05c10f1c155806063940cabeb01141ff55efabde57d44cc838f122157d61c883a711ed57be4c389b5073623eaaf1c2130422570e1dd95c18786059c1c355b18b7e22b2ac8c5c30801557e02681a7063604baa86c0fb025d224e0f98892a9a3114c065848a9c3f16fc0228e1ea9971b74a8645e98bce17a43b14ef38bda3bcaa57c6c9066d52a62b48974a93f05a42a9549583ee1612a25c2ff06064112a20c06b084d50860ea81cd0359502631985c90b714ffe03381e69fdb07cc06181e69fc703bc7514fdb8bc608fa7ebca9904b209547914fcfa9264efc1284fcbaaa60b7a7dfc5751a753eb632d85b89f4b159c22794af0b12072c0e785550ea61f6a23fc0b90926193423f4f8b8d221aea7c0c08b05053dce2bd94ca9e1f07d41f24ee7a79e053a50ac6ef0602098c50a4ec58d0a0b1a758c3ff115a01146b14ea3808250241114e958346527a50fc0db143d3a462ec831d04513a362e88f8e9d170bfc1114e898ba21af473ec5af0c89386671c86e29c1f0a6413e4e078a6e3e046bc4e01800210026e9c0350f1d35f66be8d5f0bf6372e71c8e0a9abf15f42bf8d5e9afb17ec7458a071afa58bc70c4d7d8bf63a2c2218dcb1afa00dc2e082051ab20fbc7078eb10d06374c7488e070f6e3802703c6271e9e3b147b94dd39c1e3ac434183ef1d163a342fd84431b9617041028d7d1ab215f42bf94bf08d23a5477387b70c4e18c473e808b0506374c3e8882d118211bc0bd4dd39afa00dc2e08edf1ba60c1c703836b1d1138063e48e011dbd383e7458e0e82f715f42bf817a9d1b17ec503857d0afe58bc70c8e8d297e1b8c75884c509923c3a746c5fb140e58bc70c8e911c1e3ac425f84c91d463a342178f8a9d1715f42bf8fa51d463a2c7d68e19099a132c2638eb11e1e52fc746842f0bae587c2134fad8afa15ecb1484b3292a3ac400f85a909be1384a258f0f9efe11ac7a24e8b9e1e35f401b82650b823a2cae14f0f81e203bc7878e190d36381a744c57d0afe3a227d2c10f03a60784ae04fa18b5216743614f7b8b3a3cf62d386449e631f44a3281149e1f15f42bd80e901e212e470c4ee9834630ea762c63101fa3b12773c8910b7a35647738ddb0dde1822773c2631bb53b8e26686b09d3f1fcc10587b70592189c7e74e8b85fe376a740c1e103a6055a703c57d0afe3a2a6acc5e10bc6381c0f0857d0eb615fc2fd8ddb1d3e3ac471c8e0b140e35641738ee3297e0d1c9e48e809dc7381c17185e10bc617ec2218e0b140e372c6ac82e705f23b9c3898f309d3f381c2fd830106063a7a76fc26504453b56ad882229d3f382c6ac4e899e6252fc7444e8b9dce52fc7404e079c72381a70cc57d0afe3a7ca5f8f769c0f381c707c5fb0dc5381e2f185e11bb635f41338e0f2c6216342ee85fb1d6238e42218e0b1b96356401b82230fa21f3c3cc888d08de381c70c8fcb09923dda71cc10f2935387e13182229c3316342cb8d849c1f526c0f0875b068a178c2f08ddb0b1a17742fd810f1c1635641318d7d006e088c3e887991c0e3a4403b805504a1381ea25805500ed35f62be857f1afa52fc6b34e018602376e2be857f1e1652fc7424dd384ca3a2a6e5c57d0afe578a6e0c7f70f253676022955e9ab315f42bf8d9c8dc7281c7058443022e58bc3718e631b5a11a423784711cae392c73685bf09860fec41288511e7a356471e4db381160a026acca11140d1fd631c80fc8dc7281c37182e30fea2d942388f2105ce0be477887131e752d962218e391bbd1fd637181170b82281c22187f51b4e11a46ac8b651e9601142618401104e4f947878fd705c6170413182e70c123ba437094d09ab30b8cb178f1905ce0be477687131e712d9629b87f50dc615e42bd8b6519be0b8c2be857f086e394c2d4874d0eb61c4435e4b658dc615e42bd8cdf0a622d923fcc7f905ce0be476f4b6585c61afa3fccf0105da3b623faca072c5e17442218117009e118c2378dd327ba) (q (ReplayFast.packedGroup 6 0x168c322576d9b521222b93d72726e15daebb48b9b176e0e845e75769aed2303c1d28c26aed30e741d58c9aab53124cad45767aaca02bc2b69765ab0a0af2bb1c4251b5310ac03387da972f2e5c6d48ba28df31be41ef555583d60ebc04e966aa9df18d432247ed876e3c3a0dcc38d04d61dc432787ed052a06e40df95548fdb1fb4a1b880d102e0da40db94eeaec307f4297811f8eea500a08cc11f000a046279ec5c90cf63cf430f401180220872bafcb791706157c54656ad99d232541d38ad4975b19cc5d642d38e4a0b4ab19c0392c653b7e01b8edeacbf1b5cb5641498dba0522256c5f72cbd050e0a184ac9a8b1c846a2447d8aee11f206cc03301b15c76b8e8ce6aebb198c32b82b4ae9f5d3c62acc5506aa0d746254c5598aa0d4464c575ba62249b412c9216a52f445c94b8289242d5d669428255249d5c76b8e8cce8a9315240b95757a45a44a414492a8aeab1344267935eaea751e423957518ac64a964408828a3b70a249524df38b8e37ca897c4cd225d4386870828b23b55c9e9d984cb23b145868b0972722c9458626484e122c15cfe021804522bd5ce61a8835d18d14a36b9f973904ca095c94645f18be20932455c8ab2df95d3e5a58b6106a62ceaba6c5cf0c3d419e2e0805b2b1d411e833825d208d3fce805825d1fe55be6864905104b240fa637d07924d2097c9764abd957a31ba455c8ab2df15d2e5a68b3d06a62e02ba4cb4d03da2a32741c0851d055d1e26084d327615d1626c84d1097e473aba1c28d050e43caba0c4db0986431ab9fd053208209648665725a1de095c87e502dae4a3fc4145902cae4b5cf41449724ae7b3fcc12c900aae7743bc12f90e0ae73497412f91e6ae6f01fc0bf809eae6b4f3ca5657338b864982b96d18b233613248c9527186ba0d545d24abf81e2132c55f51e9899222ba82ad1e920aa410c815825d20614156938826304aa4152938d72d211147a6938826704b609848f45271a4e2477c12f921ca4e3099412b9270ae6317c4a17572f8be20a84a17572d84b24122b95c5e304b239fa7edc2591fb55ca601c88aea62b14142ab52f3a5e613842659314a5e74bec26692f2a0375ca480d9023099240a2b94d72909c2132c8635729a142133484e57278996495ab87c2572e1d5c968338259208d1ace34186b2ae475c8c84c903304b2412ab91d723245a097c8f0572384ae099493c5721907611228aed23322ba133491c571f8b92187ab8ec51519b15c6e842921904ae49baa9ed53d0a652cfe59f8b84ae2f2d84a558b56ae275c4cb8b5719ae32099c12d9284ae334c4412f926cae275c64b89903aae33096c13091e2ae2f49b490b825721015c56988926d04be4202b89c25520995c46937931704be42128fad1f504be09948ed51f5a3ea095c932570f80b2563e01b958eae1b4f3c0ab565d915a00e4b2e56ef8d365bbaaeec07f05125772941c05b00b24a0ab84d70915862edc1cb8c6aaa870624aa194eeae17149ca185709ae120e8c1c78baeae132a741c68ab8ae0f053c0aa813f0a655c1640787ef2aa15c0e08284b2a367473c26491b2ae0311dc4dc56ff8b821f32b7ec77107bd5bee2e395a4866b1b2419a56f98ee219a2b7bc7710cd222aca7756f5814e02b40a047cd85121f32b79c1cd03ba039a646c3f307e210e255ecc8d07220e9c55e4c8d991a0e3c57f551f8e320574a8f8730ada7148ca0154af83aa077404b93ce86cf52bc0de8366ab5b018c120557fada650a245cc6a50ece07bc1ac95ad117255fab78c52302a54e8e18291caa7434c443769312a61b4c349d186ef274130d62938c34addf042c25b56ed82525242b75c12906595b5e16596d7070539ee73d8076ad271d4c3ac969287b71dbc1ed4c6f958e31bc1cd8cbcadd317bc21656e7818e122ab72c0c300dd5b8e2f78424adc3324c64c851519212eb62e496b692e328044b8808987422eb2043c089010e079ab6fc63b05015b7621d843f0a4e10b2b6dc09303cd5b6629394f6ad6b4f3cb5a802eadaf07541a256d58d4a1a8c55656d39682568ab68c3f72b1627dab67c63b04fd5b363c888649ca7394c21b493f8a5e566a49dc93f127616e22f3c5e70c3d5b2e2168438ab9703fcae556b58246053a459c1ed074e22cc45c96b4ad93056c1c356c7839a1432ab9ce3506890b4e1699572ad1f1584b4756c58c661912b61c20f04260d0ab60d5ab0e320e6cb5fc8bf0e5d5af62ba94c50e2e5aee43a888aad73179c30e4c43aa5e0e6c0ae8c42ad6f179c30d4795806e1e543554fad8cbe3eb2b5ac7670d461bdab59c3f707e61422b58c21307ee1a6c2dc56af827a520ab56c2cf2a4d5aae3a587590d6e1c32b54c2bf0d395a9e0b484b6ad4b05a40d656a387221c64b50c6a30e5d5a7e06981e6ad3b1aa408984e2ad371a9c3528b70ad33023c1405697a916155ab4accef19aa1a9c61356938aae075428856918e2e057cb47c72f2a3f547c0c4568d8d520382b45c6a50d462caab44c3a715415a1e1b5827ead0b147c2c556838596504ab40c13509e51f5e3eb8074acff45143779146acfb07541a447858f061e12b3dc5550a9e05b4a455679a92e51c20a3c14704a5563eac78070acef178473f5675808a1002a42c05b290a589a773c5a50b463b9ab39c0370d56016c3ca414982920d1ab38c5210e2159be0228222a55f) (ReplayFast.packedGroup 6 0x285422088a1088e1114001800b00fa02142cc8e371bea3724761828101fa0a4c7ed8e8e9beb16ec7578e710b3e393c6fa8dd51d920a0407e82931fb63a72727cdd91d960a0407e82931fb63a826fac5a10b3e56bc27c84b129e60a0c7668df509b60c2c6f98603115d38de2bb85bb0baa36ac41293f12bf639c42cf85730aea39947278e611c6e13e4141828129e6123467e4dabab0e0fec26d8e6a942b17546d58e4f1efa28547844dab8b7639c42ea8f171e1a3e8c6d58e61008a3abc2348dd49cc35ecc7308e7729020fea7d1c4691bb13c761858ede9e1b39547cc8a151e193c5e2dd8e710baa026401f8eaf1e3a3c5c6d584729e2f39847e28a151e2d3c767328fd5142a3c726d5c4f90b421674258948b003e113c21648a98ac6213c2d085bb115236ac01f8e711d5e0ffc41293f127e657ec45085d51cc2393c72a8e650a8a13e42584dab915211c46d54f9f906a4fc441f8825088e000c1ff4e718aea135437683fb2c06145a6d5c5d51b5522a62b188a90b7601141ff88250fee4fcc2cf85770ae611c42338dcd088e002c03e80851b6a0a0414c82931fb636c2454c5bb008a0ffc7e8882501b64fcc45088a89bc7027457648a988ce3602450c5770ae65f6a2b1c84f0b92158a443c1a5187519a66ea8da51b9256bc6ec45638b761d0c2bb8573038206ec39e8d9b1f463f8426d88ad10522094417882b104e036c9f987d31106212c6f185630aca125473886690e5222a445087bf0fca11a40c28f9f110e111c042828e9f4716ec01c8eaf1f9216847c494971c4e13847b64f898aee15cc2a28f9f115a20949f98447010211c46f14f6d8aee15cc2ba8ccd19e6346468f84150a3e10da794c293056d3abe2648eae9ce317242ea8e709d5f1004a408e778ae615d434184a0905315dc24b882907f538b622286311d7d37a600f948a9b434fc420744c18aea130428c8fdd10a2219a427cda11e523f947b68eaf1c5a15dc2b997d11fd6213c24a84970cca036c6f494271cee0984bf28839108a3e243c187cb1d16163c22284631f453e262e68dd31f1210c4bef484fafa23fac7948fe51eda213c1308e772fcf01449ef57e58f3609846e98f89086237dabe8cfe51eda15dcbf28f2904ce213e7f28f6d109e1e6cbe88078afcb125cbe8c0db2fa15f8e3cd884eafbf5f7c30f85eb1f1157ee2bb85752bf53f967f297e30b923faabf1ceaf1c5a010c7f285bb07fe20bc3e985d51cee3ca4bf0c2631d155f5e43685189fcb3abc71680430aee15ccbeb8fe509ba0ff4412882b104e4fcc441884b0aca12540bf86651bd211a43228fa30c4e1112beec4f919955f5ebeb882527e65f72befc5770aea10342ee861eafbb15dc2b9846708e23e8c6f497db8102111abebceaf1c5a010c2bb857307fe163c23384711f4637a4222883d10965f5abecd4811fb95f560bf85649fbb15cc2ba80f109453abe7578f6d1fba3e8cbea88490aee11bc6f497d7892e036c6d057d58aee15cc9f9844701025f462378de8af9f1b44a3857af80b6103a7eeceaf08c63db2757c5770aea5f4473b85c71b423abc7c4805b081e4fc441288ac9fa315dcbea4eafafa239dc6d085770ae6561c7578825104e3f749f9884b2f5e125c7f580db04ca37a4be5800b088e11a47d14eafafa239dc6d097cf1d5e01b41f9820f0aee15ccac38825104e4fcc428884b092e036c6f480471fa200bc03e808d088e3e8a7e8c5730aea03a40808fd1097a128abd7d7d11cee3684be78eaf08665424bd786650c463ca4290826116b95f56ac38829092d5ebe2bb97aeafa71a2425357d19b4201342bb97d1092e212c41395b127be3faabe8c0db29ae37a2be7c0592f9b095cbe5c5c72f9300e4b07d60f07fd5f1e2e382572cb55f1634482c6af871bcc30657c1806601d2b08c0592c215efe21884612dcd5ef637086a30d7e4edaa1fc657287e1f8abddc49318555ee61e886d30ec55a5603696948b0b07f42c246158c2a183c2dc57b78da21c2a9dfd3bf04a55a562fb8428aa331b642874a0586e654624f3d6952d1a306c3528cd292ef279c4f48a050d4e25da4f3d68d13ce1a944b6568d8d465a3234bc6970d261d8abdac6d50ec61a5c2885233898a48cabd9c4db24a7132492957b186163a8a8b1c4db09c2458abd7d587105212525a0c5ed04a10da65a08368a8531d9c38c942916821cbabd6c49b1053213441457ab8d1a1a2c3b157a983d60ebc04e818aaf4f1c5c2ad872aaf4b07bc1d283dc9e3f049409680c88f7b02fc3de4f1b9e3e3c6c0f357a38d9e1b342dc57a18c723e02bcfc7770fd95e7632684930cd95e6e3689799882a4fa4bcbc1dd091d5e5630c952caf271054ab8407b8da2143a03cc07b000201e2117c31d045d5e461da9576af1f1dd42958582af1b012cbc5c5cd27b95e2635386a3184d5e1e31b845eaf0b1094b7197718be61d8ab4dd69b2ee15e0e23997818ba64f722edc5db27b9161e3ba852f0b0d4ece26184db27655df6093812107a603240f381652a355dc60708b6f0d522e22bb3d76703ee5dc4bbe80c501cd5dfe10782a8aefb15b4ac2956505795dee6118a392ef3124c60c57778b3a4f72bbac067084d5dc62b695652ee207fc15a577383de0f72bb8d565056d5dbe2ad849f2761576e2bb83cb0ca2576c14b4f3180823cc411147b38ba21ecc32245b18b62))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc2ba86a31a6d14ae2b985751a6614ac66b4871aec234d2435cd3b0d4634f2433c42f0866366c7b38fc90072212e2e18eae90935adc30d85eb091d20ee3ac84810a2120a66668ce30d4633823c5c5e90b71125668486a31a1501f614c84ac8007000c2388d5d00fa12547b084691e92213c2bb85730f1620a431385af088a225c747883c9053357403e8003092a11c42348f490a2e20a23c5cd5d000601f424a846908e2145c427878b1e9220a62bb8db31d7e38dc435883c8f1711c47b084691e9216f42bb85730c4e16bc31a8639088a3afc420883d0f16220c419884b1cee1594afd84971eae05d47a180d509f256bc2588e051cca533c72480490165125623484710a26213c2de85170aee15cc41d83fb10522094417882b104e03549f888510fa6220c42595fb1cee125433288491f323dc47c8856509f205d432294ef0b5e3b242588d81299e3c7405980491ca921262bb884f0b7a20ec1fd882710961254332882527e6145c2b98fd0907716f426d84e109923e647108fc50cd257ec7be95af0b5e36cc6ca8ecd115a20ec71b46698aee15cc7cf400380fa357442785bd0aee15cc4248871115219a443395fb106a4fc441f882507fe000c01f84471b9919a642785bd0a2615dc20586690cca1254425882707fe22b401f8d568cd3213c2de84c909c2145c5318f0d1cfa19a2531c84f0a2e3c2432248719aba212443888a99b8a3d24450883d10963c5c6ba48719092213c2de85170aee15cc1fd8825104e4fcc42584950cca3f6c1fd8827109620949f9957490cf37247868f70909301f46ae884f0b7a145c2bb863710ce21241fd882710d7212c6d84849909e357403e88670c6e17ec28b85770aea37144358f431aea3c5c42488511cee3d5c27c8dab1ed921ae2bb95fb1b6a20d2433c46710ce3d842628f5709be38140808dc50aee15d4454849710924fc4afd8f4309f256bc25985a9089e298c67f820101ce019c21648678b7a136c6ee803f07fe209c425948080fb3574427807d10ce119c75a886b1eba136c7ea486b8b7a39c42688f6090cf16f42ba8d7b0dda39c46e28f4911423a74420407d8b7a11c4234807d1ce23d8426888670092011c72488711c0901f62de85fb0aee15cc7ae8f951faa136c7b683fb29e620949f984471c6e01f47398eca90cf16f42bb8e711cd63d247b0886710d64fcc42688811c6e125c7278ebf01aa501275acd5d109e16f475a8f5d1bb220a406d8d8e9d6b18dc42785170aee39ac4358db5909a36c694084949af73d746ec8f0d1f2935767f5846f08d6118c6ae8dd91f2a228441e884b1e2e363a6aec517109e3f946ae884927e24fcc6bd88a11bba137c6da4d7b8aea3e646c084df082638347b8804f1d69357628b8fe5109e520426f8db1107a20cc6da8f171aba013c9ee842f2bf635ea6dac5751aae3694209804f1d6a37226d8c5770ae655d46e68d571b4a111c71b804f00fa36d49ee842f1b9257ec3f18f1510720a4cb668db0a903377478b8d949fcb145c42794811cee214c42a884b107e3f94abacf17114236027f2c5771fc952062bb85752aea3754a408dc92bf620d4426883f1fcb12543328fe4aaeb15d4aba88a11f22360478b884927e2104ca408f70aaeb210441e888310963c5c6ca85730aea15940bf8d5d009e4f74aba85271a353c5e2bb8f16a90310bcbee4db38aee15cc2ba8f811b6653cc2468cfd1986147c682540582ea50127f5c46f08d6118c42785771fd613446ee8f99114220f4425849701b636527f5c517109e15dc735886710d64fcc4268497092a19947f288a101b636027f2c5770ae63f6e6e68fd1888a189c3224fa39b1e13646ae4f699c4213647ea4e1d89a2137c70e4f278c6e16e278bc0db092d3c3601f88a110760ffa784c4d509c213247644f058cea1d8a764c5af0c6e3e447b88f952b5e383271bc5770ae638da730c5770ae615d469984151a0921c62de84d91cd6398443845178ba6145a761c84b10793a76436851c9c9f15cc7274e6b8aea3c9a727c4d10ac938b606d80788ac715cc2b5856d19bd145e28b8563109e38b42338f489c5b175472485c91ece16ec71688a108e23712716c8450fa611c46e2803d1e0a37d613196148a2f158c28b85c91ecd146643485188a2f158c28b884e942b1bbc1808e7f10f2165cad94897898a137c7ab95af1c09145e7b085bb0aee15cc2ba85d51c9228547ae86ed09a2145c433887110d621b49f987d3109a220444b84970aca37d46e2809d1ed20c047824df58aee15cc2348f49088a165430482651ae928567b085fb0b3e15dc2b98575142a3d5c34184c50942214c42a884b107e125c4548dc508d239ac7168f48942b37d472785a10aee15d450a95fb1e8613e46d584b0942b15dc41a884d142a125a727ce4f08e53a3e41995fb1e85393e7a48df50baa39242fd859f0b76393c7028e6b1cca3afa735cf8129e63db2732c5770ae6021422388451cc31f4cbf08f049c9f3d242d0859f0aee15cc08095af096e3d0ca7995fb1f0220d475f883f1c6f02142234df58b423d842cf85770ae6137c70294972b5e3d0cafd8835109a20fc24b8a151e9253cc45084471b8a02147c08ebe942b11a46e288a981b635d22b1c84f0ac622a450a4dab889e33c250ac5d50b3e16ec2bb85731b56209441393f10fee4fcc42595fb092a) (ReplayFast.packedGroup 6 0x125422a844f0daa000c236869308621224245875903ba032c06793e908aa0fc436a84950a2e15d44f68fad095e101c01746939fb21364713446d889e04042ba846d291634f434986a31f7e1c3c386843113bb1d2c244446d882a30d43ac848888bb213c295849508aa113c36a80030aea3124236845d185612fc7e489dd1b1530ae22a86d50a56000c2ba8fd91b1e277621897bf01b6142453b445d9baa12fc6ec44558daa34344ee86d519c610c42bb8517000614ac24a857519fe274c4ea845519ea213c38e845d095216e46158f791b1e3e5402d840f106a20fc71b86391d9530ae2bb884f0a561b5467a8ce309a235ec7d18c2b1b2935ee2bb8517000614ac24a86d50aea33fc4e989d513ba115467a884f09b2134438e845d095216e43138ce3086215cc6bd8f991efa016c2078835107e11126bdc5770aea213c29586d513ba1154671843108da30ac6d28e091c1a228402d93eb081d30ae2bb8c2a99c715dc001852b13ba33d44278fd909a211ac7f0445d8aae075428584311fb212fc7e444558aee115467a416d82da00ba22ac9dd0aee27544e9857519fe1b5424a852b0006145c42784551fb210f425f841d083611747e444558a2e15dc4ea89d30aea33fc36a849519c612a468684550b7134362ba8577250e33fa671c6d513ba10c42bb857519fe14ac734445d895612a42a285b908ba00bc0278e1d1ed127762bb84950a56213c67a89dd19b3336426a84d1097e3d842a28f5699b33d7426484db1f8215147ea49dd8a5605542bb89d50daa14ac21c843f0bd6274c28b8495109e1c744ee816f0aaa30ae6888559021e15dc67a857519fe07040dd86a30d52343c61586191a1a04a4571943319460e9caa149dd8aee275436a852b0872274c2ba8cff092a3364255884f083a33d40178d110d52277266cc577109e145c29584950daa10fc21c85eb0aea33fc20e8cf513a6275438e8dab0aae07540b7816d0a1a00bc3688d0f0d4e27760958c2a8dab15dc66284950a56000c28b884f0e8615c40dd86d507ee35ec25489c3199e3eb4454850308421c742dc84590fb6075c0f185550ec62774672856319d21a8c6738777192a5ab4b7b49dd8ee633a43518ce691533eb4244848f08b20774a8c85b88dab15d466c84950a56142436a875910e31d4c24095930a191b5609f852b0a1210841f984950a2e14343a886d510521f6c22c89c30b7120a60eb84830aad1426285850903ba1d6424744958ae61254671852b109e350c2b985751a66347c35197cf1a8112562b98575092a21c42ba8573092a34dc6e4884e892b338c29580030a2e213c4148db310ce125420a84211152186c2c5c1fd0b15219e08f86d12d8d20a62958ce3109e219c2868509039a047c2b98d81082a20a2433c52b0aee15cc3a487592806073c43387db19e5219e2958ce30e92500c0e6850b07e61b6436886d50a2e213c2b98d8113ba219a671c5730aea36d469b8ce30aea15cc6da8db1109e51543ba8d351b931a8c68c4db58a56338c6d8884f1b661054bb08d809b6707f408f94030e921d2c28797971b0136c6671852b289e338c42785730eea20a26c0c5770ae612546794ce38ae6337c29585170ae615dc6828e610aea34cc4f983f729a2338c9e884070871338ea8c93e90eb21b54244886788a216e2295c5770ae615d42958ce310ce34cc682848d1b0213e424496e70cae0ada6d5cdab1eae138470b4dab899236aa454cfc9099213344544d8190ce338c2b9852b0aea34cc2bb8d051a76398466f4d3b8912122c3ac8b5183ba1442433c52b0006213c69d8d8116a2219c6cdc48909161d4c0eb855696a334ec2958b511b6212225a8cd8116a2000c4278433085e3d9c6cd85c309b63e247f04db19b0234ec5a88ce30a2e213c2ba8db11a7a1a8c2988fbe9b630fdc25485251f5a27ec35189fe9b03338c6c08ce89b5713347024d8199c615d466c884f16a21a8c671852919cd35ee2ba8cd8985b12242458753185931262a785510ea6312269dc57719c615d467f884f16a234443518d3a9aeb05c4a944b5196a2338c6954d5d8ae6347a5a8cce30ae6347c671857719ea145c2958ce31aba2d4424483f313c2298a5a8c7530eb2145c2958ce31aba1cfc39e89e113c63eb4254854f1db6155c34e855915da05c415f8c852a5e0e6c5a84d5d99c6355e2ba8d1a99c75d8429685230aea332c6ab884f0d46338a6abc57519b5338e2ba8cdc892b15dc2b9849494c712243ed84f90842075c38e85568e435a4c244471d8e3a1c842dc49d78cae1f6a3c5c5c5098a1ca418386b28a5715dc2ba878b0a56113c4eb8d01109e340c3518cf093af15d42bb976119fd1e2e295844f0aee338c5318d570a3e148467c8d170f16158457294a90c451e2e67185770a56113c6ab852113ae147c67c8a6308aa119c28b884f0ae2354c6ae8fc50f161de43114d5d899213347b093fb1c411e2e1fa878a9aaf15dc295844f19c634ee687852519891e2e2a584a90f15298e671852b089e119c0018517109e15dc5318d3b0a4a343a531c5770a3e14845318cf89a7715dc5318cf499c714ac2bb844f0a46213c688844f0aee1a8c67a452b8a56148c2b98d1f0ae6213c6718d410d46350a684c0c7091d338e294852a94c73f8426d84df11533d9c7138897809e4f72295c5750ae6213c2958d351a32)) (q (ReplayFast.packedGroup 6 0x15cc6a087032f36337a0f1c10100061a7c348845d03c61dd43be84870a26148c3a487410ae606ec39e85751a6e32d469a85031c3615d42b9850f1969121e08081e30efa1dd422e80030d221d2434f873f0ae606ec39e8575090e34dc65a8d350b0a156428183db0a1f0d4ca938c628a0715cc2ba8389074e0e4457a93c519110f6e397953307b5121e08080030d1e1d24a3841e388ba15cc08087490e96000c34785751a66078c20a8cde88bb04043a3874b00061a3c2278455891220a43ed41e396a2123a080c0030202121c34981e30d1e115469d8415199d115600181e30d1e1a4c243810108aa04fc41d44558d2215c4bd583d11532353422a8c5c83c71a4c24381010e5611740f189e1092a3eb453184590b721b64287852a83c71a4c24381010006078c2eb85cb2a4a333a0f1c6930e56117424381010ae227840f1445d87ee0fd41f9872083c73eb422e88a90e3a16e422c87db03c6140c3b1472b890e04046ae4693890e04046ab44878d2604042ba9455199511561988d4e820311547d28100890b0d4c459410188aa04042b9857528aa335a22ac4850dc2040400185730aea34cc22a848715ee3bfc2c1c68d0d1e527a243c5751a7a15c42b08d530b0615d42b98d330e7e07040dd8d391a7a1a7c22794f51892322c347839b0d76121c2eb8d9088ab04042ba8d3d0ae634cc24286e100061a7c3a0873f03761cf42ac8eff0e561a04346868f118a22fc45a880b109e2bdc227846b08e2155c6ba81d7191653641cd8c3f2a3e54bc69c845509ae132c37a8f910c023c32427c68d0ae615d442746d582e235d425a8bfc890f311ca3944858202000c34f873f038206ec39e8575090e1b5457b88671872044c24283892d1e34f2242c4870aea040436a8af710ce30e40898fbf0ae634cc0018571115635446ff955b185645bc24280ff03f24ef453b8d7101b636fa615c5730aea34cc63293c91dba0b046458bff82e22ff63928382890b1b4c8b7813d0d2237940b88d7525ea12140f348ab875a34f2433c4870aea040436a8af71a7a158443388ab074e32dc4f6c1fb07c922ae08084871f7e15d436a8af7000634f42b0886713de1adc4f686b91f5a15cc699869f0e7e1cf439788cb1042113c3ed81cf018e0f9453b9773196d219e2ba80031a7a1a7c39f81c10e7a0e2439788c9117e232c3df880b1042544465b83b117b6322cbd4953f14ee0aac5fe46d5890e04042ba8fbf00061a7c39f81bb0e7a34f4433979f196e1b54438c72d10d7232c1eec82107b9219e00184950d861a342ba8487020215cc427c8c11a651b562ba8d3d074a2f6a243d455020215d4bb08cda820315cc08081cf03ba121c36a884f2806147c2908ce08b07195c2c1484f8ae6350466f86d10a4a4fa236ac4870202077400185730dc21a4c66f84150daa213c28993e90d161aea427c5730202121c3498cdf082a03445ff81e3039e075c2b88527250e532c9df8c671d4208cc5bc46d58bae172c29384368d2704040e796d2890f04040e796d3090e040428786d103c615c40018583af563bfa281c7510a0620a2287c1e303ba15c43b1850f07e6108420a80031386174438e450f8a22152c2444487820207743ac84870a1e14a43ac810103ba121c28893f5000504060808c510006195c2a2c5d12d8914262d285b70d7504060808527020215cc284452b8cbe108424745098a46337a22ac5730aea3d247ab8dc501ee129c9f088a08203000c08084550eb2142428bc68f28e114263ac96b30006145c2e88fac88ab040400185710fb6123c22a84210a11145e2b9944f13e5142628484670b051426001857313e612be1fa85d11e4d0406001857102021f6c24783f508b21054210849508aa16e44e185830a8a219c77f4455af561a3c34581df0a19040600185d10006115434787592d66196c32f81010b7112562e8800288ab1d64438850882031d4c08081d5089e4c5424541018eb24fa47d289c280070404295944f020214ac2c2852b092a040422a8779288a000c3a18577037615a428b8c9d19f633dc2578adc8a2f15dc42781010eea11543bc86930a5651140018517194e345c5b4874303760d7445545178aee213c080877508aa12543bc86930ad214aca2280030a2d1a4e68a86a31a25145e3a1857703761a8c6528ae5095f0e9cb7b446d8e961d24bcc445d8b5216b421088a888ab04047d2849482031254295884f0aea1b5422a845d08da3364257841502021f6c43584a98e961d6438641018aea115436a84af082a11b4427810118721aa469e41018a2e115406585750daa12bc20a89ed09520fdc20c8101025600ba28bc52b2a2d12be25483f708aa213c295849508ba11b466c86d50a2e15d4244848b0eb207749f489ed1a7a3eb435186a91f7e5aac61c44a9909e14ac24a845d08da336422a8d9b109e14ac24a845d08da336422a8c490ab236ac08786d50a2e15d41f98415082e27b438e88291db62bdc2578d3c88db115436a857508da12a2257c57513da06ec6ba87db19161d647d696a9188512a625484550a5615d434944a988aa125429585170aea0fdc25484550daa15d4236445d88aa1b5424a852b0a2e15d422e84af08da0fc42ba84a99a3612a44f088a8895f15d429584550daa117425784310d27142468d44af8aea10f4236c4151a35117622e884f0a56) (q (ReplayFast.packedGroup 6 0x140c6cb457181423aa40408ecf2c6a3e6a282c4e1099215c471145039bbe14147f385031f3616142318f628b0b58d4767807f0b8a00f407e85848d27309445645038a0a3f9c2e28ddf0afa15fc34982571d4e52fc7bf8ddf03ca15e40e9857f0a063ec40738a668d27160c01e80fd257e1f443cc850300e9141628285838afa15fc02c805b1b0514166ef87131f3658d4767807f0d263d8c2eb96291f8e0fbc2c184af01ee141471147139bbe03f41f680810d263d8c2c184af0e25141677886910a09160e01e80fd040a1e243d085828e27175c6ef81e503a615fc7118443009e4f742188fb101ce3dfc06d8477145d1a4e01e80fd0b8e1616456882f0f4a160e050850381b63ec207ec20501fa140c7b183e9008a171c6cb85851f361a4c3898ddf0b06110c04084af115a538402a80591c323bcc75347138d2655146cb85031ec6171c02282991d4e095c359c0592c1d1a4e2c28f9b1b2e140c7b185c7008a15f42bf8ecf010a18c47d8852b115a11dc4178f7f0f3652fc75386931d251616b1a8ecf051211a46ef44f188ee13c4a0f88888b070a2476785178c72143a281c0fd08de377c1448ecf0c7258b433d8e1881fb3f9c07e8ecf050e0a2479d8ddf0a060b8c18582f51c461c4c77845039d9e11a47cd8631010a3f9c2be857f0a063a9ca5f85171efd14aeb9095868a2f3ec42348f9b08ee171410a846f1ec65c8475845039d9e11a47cd863107da3f9c28185c5040a1a4c6f98f631b2e00dc11187c90f6e17742c240fd9fce58d47cd85170a5603f46ef80810c720c2c02084af0a06171410281e10eb6160c3e482230d263a9c45e82991e2a0dac00e8eaa8b0758d47cd83ed0fe61e042c188bd1d4e01646cb458386c60dac1648ef081fb3f9c295830b095e145cb1a8f9b07da140c2e2808b0b061acc77880fd0fe63a7c16485dd0b0a0d8c7078ea681fb0c2c02085c50f92088c395869301fa3a9a395c5c5061601043e482230d6607843ad85a70d263a9c14c834504991c8621a94a68d67022c18580412c6a3e6c1f685030b8a08141b5828304fa189c2d382991d4e16143db87c904461a4e12b8d968b0b15f42bf8d590bca045c7bf84310849160e04585171ec6160c7a08ef08b0714ac7f384af0a06138418580410b8a39cc1b182c9285a1fea2b8d62f1f8d14ae7f385170c7214ac28781168ad3171476a86b28a5717ec2218ddf011639cc237836b1ec63bc417a8df304ca365a28bcfe70b8a3cec14683071bbe022caa286391e2a0a4c753850f022e356412c8f210dde4fb473f450f8b9219ec32244af81e203bc25745038d0a1a0c257cef12c623f1a255d38509924df224ac0f1099a1a0c2524487890e461c2649184890f138426592dc88ab170413286ab2a9239d21b3c34f05821c643b386a506ce22fc39643678ffe202c1b343db8ab6230a123c7390e6e127c2798541023f21d443041018bd61092001c2470006148c2ba85770202091c001852d1981000e12394450202000c34f873f0aee15cc0e081bb0e7a15d408f8cfd1942330c1ed8d0b19e615b457083a72d1e043c09f948e87b71614123411f800617441238487288a0404001873f0aee06ec39e8575023e115464f83db15bd121e2b4949487b7340c678869f0ac20e9cbb086bf1a02597c1ed835318ad1156001868b0a2d047e123800303fa047c35d42478202000c2bb85730aea341467f89d313aa1154243841d048e10cc09f84ab0a1a1a2c3689569092a05b4095946c892b15dc0808003092a121c2ba8cff08aa106c1238433027e12ac286868b13a627542b98d050e3a12bc2ab44ab8aea15dc0808cff000612542438455083627544e9868f0b721aec2ba8577020233fc0018495090e115420d82470ae634144ea89d30e3a15c4b8581d10c661bea123c577020233d4243857519fe140c29286d1092a15cc68289d513a6115420d871d083a091c57180030d3e1cfc0e081bb0e7a51c4255850f021e10fc027816d025e0c6418f8d1128661a4a287c5030aea15dc0808cff090e14940aa450380064fd424385750aee040467f8527000651c43458efe82db05bc0b644878aee040466244558aee040466281010aee15d467f800308aa1a2cb6c4455820215dc2ba8cff0a4e04042bb84950aea33fc001813f00f61aea123c1010aee15cc682856b048e000c08085770ae634142c18495090e320428184550365140e392858302d2140c1c1850586321b0a243c5770202000c2b98d05092a05a42438503036207d46518d1100061a7c39f81bb0e7a0e4443845038b0658da243c1f103591176952856488ab0ed436142478132000c08085770ae634142c18169092a27544e9857519fe06ec0e38d45015202c42dc8bd108d2542c2a894f30956320414186bb0d8600bcbcf824719461cec5fa41e3988e1cba080c0030ba2140c080850f08da121c22e81e30e961d1c001844f118212243ed84550d761b0c28281d7039e1ddc6678ce9090e140c080850f08da2b543a380030d3e1cfc0e081bb0e7a14ac0878319063e1a4eb478383157914ae28181528a1f140c22e81010e961d1c001844f0fb611540e781dd2ab6054a281c00302021c0c0f18efe890f3e9422ec0030ba2117437081e30d76000a22ec101090e1d242b9845d2ec230d467044878ae615d469987751a691176080874b0006) (ReplayFast.packedGroup 6 0x24e24d1c5730aee26ac7d289a2931326bc4c489a70a1704fc2854989996a26cc3b38d1511c625541e5897b07ee0fd44c48d7513565af44d24ca587ea0fdc38c8ca49a2b238c4aa83f307ea191c32884891345344e1f983f51915238e2d882af11c533f667e8a0093830fcc1fb85750aee27544e785231cd1142e1f983f70a46142a4c5c3f507ee262c6ba89c09a1b5cec13297249a17260c72f89ee9a07072c1f248e391c60ab42d84d01a4be4824175921a99fb24342af89f4933f24342b089e292f70fcc1fb86c90d8e25ec72f89a691c7267c47189ae99ef1a8cbd348e391c633c44db85671356559447e8559127255543b39761136533c6ab2802907e2006c1fa80b308e5338e08986a92d1d33861f983f7027e149c2854cd983fa161a66bc39b2b45267e4cf8ccb87e20fcc646843b0a620ee2660c3f107e632de1dc84368923198c2484cb5aec226ba652c9890e2e35d44d5449187e60fd4068849099470fc41fb8ca1a7564da426493b4993f05a4a754c8b8cae1222644d5650b61320606893f898cf07c409481ae93b725f472f89da98cb46848d385372349051636983d1068a0d0c0f081452e5e1d8a631c717298a1d9c35188732d7d31760fa83b7035d063e0c7832c98af2c2c58b8b1501122c12628c1f12af131260f896a4988f4c4c92882f92669310e3b1854b157930e623387da986b59641ba94589857148ca224c25a396132c9cf4c158722568a319c6330c6a1d8a50bc3a3142d08e62468238981b1d643a5871088b7032c22d4c03a4b21bbc92d4bfd8be61b442164bf5807e0ffa5f5d4470e1d1436368850c81430204050485990b20b225e8cf8b06452e962e185bf263d001e2df8006972b00fc5c8c5bf0bc6590222dc45b0fb52e3e2e38d9c971b031c4eb4b8b827e1b44294850c96a30d546014b19827a598a04dc68505d6026a581d4630231198633095b095eb07ec9fb4ae18bc6537a56fc05915bd08e611c94be95bf096c03b463f812a18fc1404abd8d2e12da54bc363077d29de171969a8bb3597c8b78323064e176435d4a678da6234a531c3ad0d4a1cd24e9c55f2cd524ce3bb89ec91cb167c2d786c291830994b3948ab981a305c1c68ba2915302046a5488989b657d211ec7f3040e1a1407787b70f0208f476248758afa555a433d55305c1218634180f1298d213e14f942e9077141c216482981f604bc0a594d28fff17147a347fb8ed6057c2af8dfa8f5b02e4ad447898ab256123a7cf7b28751d063b495a28e77093412585a72c710e561ca83668e7309f404796da8e574bccb964713ad162cd22edc0f72f89087e2e0821e8b0b00fc1ff8c15013d160ebc384728ae35bbcade83248a0b171c2e092f889e316fcb9944ab8b4e167c30e43ef89564d1a1dcc5ab0b461872142c5ad0b4a187211dc2112efd08e6a0593cc846f17342f584310c4100462788e4707a2160c11b823b050a3a5c01e82391c0600447708f870616176c5ca401195320f4417983b900222e5211cc4f11c8e0a1401e8e97046e08ec2c18a99079e0f44a878ee1077200442b88b948023081c16182c1046608e4499801087730f441e98b8b05822e32142c2370476160c1e783cd1b860a14adc95d71dc23af41b283b91e5908de2c1874f03a20f441e985050b0a3cb46e195d7046e3af413595f10b122faa11dc3d10e261eb4171858309e2391c54c8207079e0f441e983cd2bc20a147aa803d07de1cac70183112b920c647818f2d0d0216bc7b5825504fe171410e8ebd0f921f3c44687390e7608ec5c8473b87220d4c356473987a20f345d2838f02522a5a395c3d105c6176c389cb0709e2385472345db89e2391c54c83d3079a176c12c82b50cf63d922edc3d1079e57847aa83ef09e2391c54c8285007a3a5c078820707a608743e4878104722c0a2c1c58315320f3c1e98b8f046f2a642c28285046e3b822c2c4f11c8e0264ae88d7e8b070f441e784f11c8e2a647818255166d15c61738f028a0b13c472382870b0513c62788ee115323c0c1988571079e0f442828b37160e09ac2c1d5d11d7913c62788f028ae32a641e883d31e0613c477083311632141654c825b1ae513c654c83cf07a257841428d6d1ab63d5474b8f6b1c060fbc07884cd00760c0c6b9820700b2565a257c03b02fa028a07ec70529c5026e2f1833104ba182444887f70fe6090400682c6809b365c28284af1ec6026c07e8e6d009a382c01a8583022e3ec412f94231afa167c2788f4f1f3514160268117095e3d8cad8882f0f3603f47368e0b006a160c03b44af81fa2ecc736409b81fa39b45d98fb11bbe036c0e981e501ce076c07e8e6d009a582c0d68e0b006a160c25781170afa15fc7b183e90b7e56c4b258825105e097c3d28ea70ae252fc21d88e5141a026c3c0404d9f6203f473685cf0e563d8c2c28ddf007e365c06d85db105e1ed43d2857127be08a402682e30a0a388c2578713013604722edc72b1ec616146ef803f01fa39b42e788ad07fa170c2828fe72c5255342ed472d809a4f7a395c0fd2fce39b2389c50505c60fa425787131bc23f9a389c4af05c603f47368317063a3bc479d820b02fa04743d787810b06365a282c0fd1cda14147f383212c52176e71184cb1f8d161607e94271cd9140e02885da81fb03f47b1846f0a0503f66cb85c701fa56941308f208a07)))) (q (q (ReplayFast.packedGroup 6 0x16d42d186bb138e0fc41f983f507ee09c41b38369077a1a8c48996d10aba4d8c9a4849f08ee25344f843bd87e20fdc9b793670a6e24242b096d086d316d42d186bb0046271c1f8899b13261a8c2ad936e86cf16d42d186bb0046271c1f883f307ea0fdc6ba8c2d1336263c351934a84e316d42d186bb0046271c21b83f107ea0fdc138936726c21a8c4cd8d7507b509c601183f507ee09c414bcc8d0add09c621b83f10b6a168c35d827126d6008c2858367093e0a5a1b3c43707e24dac29689bc84e3008c4e383f507ee1a8c4cd8d7513ee15bc24f8270803716d42d186bb0046271c1f883f507ee006c9a793550d4613144bb84cd13360d9c8d68d7513ee127c4f881290a1615ba00dc5b50b461aec1fa83bd06d20fdc9ca84c306ce132c8e181a5227a0fcc9ba801b025242dc06d805b11a2171c9eb9246877b0da41fa83f712ee1324270812923810da62da85a30d76271c21b8369077a1a8c26d898506ce0f6e2b7852d13950ef61b485b50b461aec011843707ea0fdc9ca939709860d9c2b7850b0a5a0ee64de849f13150da62da85a30d76008c4e383f507ee35d44cd88f90d4615849cc8567132d0d9e1f883f507ee4d4c9c984c927310a5e296898a847b1b241a986f683874c8c2649336804708f4644823d03860a5c4068391138e008c48286a30b6a168c35d8367086e4cf4296890086cf2a5c14bc0230efa5154480423d847a008c48641b7836e0da211ec297193e08f214bc56b047b08f467089c4847b08f40e189c7086e278c4f78d0b13ea260c123c9fd023e0f6a11ec9e307e60fdc72f89eb138e070c3b387190b6a168c35d83c707ea1a8c4f78d0b13ea0f6c24f8815272a4e0c3e3847b194a275468989f88387008c4898131aece2802075c9f1005b33844e5402381d628044e380eb13d2070c0ae817506c600b40148579052e08f43b6876f1406238c4068d1319e2080c2b3817313ee09c41e68437004600a4123813119690a5e1fa83f70e2a1c6c4fb85670a9d08f64e383c701d627a40e1893907e60fd41fb823d13b212446898fa512ce280c69d89eb13ee193c6c189f0847b271c07589e9038624e40ae823d140633c42b389f7052e259c47182af071e23b44db8948852f15dc1e386510f8e205446182718a1627c211ec0eb0cca272c2968cc083870fd41fb85590aba27dc0e18a0081d705d41fa83f701d615644cf855f0ac2277c0e1d4eb0a9e072c3a3858881d70e6c4e387670e320d8c21b85b5005a0ee44ed80eb12ee0b7c4b6872f06ce23144be88b50dee0d6469b40eb87720b8c07581ed13c620343be9455137503ae07589c1077227344ed839b138e1d9c0e1895911c60f744e387671196335a0e1c719078e1944445888f19ad03ae1dc89db0736271c3b3871902ba0f1c1f3849111fa344c4ac88e913ca07ac05b864f077a070c3a296c10f821fc440986a10316355ca2982972a5e01fc01d80eb04e208f4aca43bd87e60fd41fb89e31f4a34ec24489eb0c8e50aa1dcc5b50b461aec38c89c70ece0e6c351872f117e202ca97817506c60fc41fb83b9267213941de83d511c60fc41fb872b057e49f4a51916b12360cc41ad891e89cb0e6c35187670e321cbc45f880b2a5e0afca5e8328877316d42d186bb02ba1c644e3876707361a8ca14872f117e202ca9788c90f7e231445a885d086e05d4016801b021e04bcb4784e509c60634a5c82e303d603dc471880d297a00fc03f820907ce0fcc1dc95dd208a490402d878500e50ee64e3843724fa41542fd83b90b561bd43bd94551a15253669d89d8923725344b482331235360eb5d88c293b7271c1f983f713b535ce8968d73227d3606ba190e093fb127cb4049db8d8e1b244ed49c7938e27f26bfd133229213248a94d7da7de39d26bdd1cb099246ba678d59d19e1271e2d8877928aa271a6b9c4c9228d35c60f6953492730fcc1fb86c7127135b61d989a69abb0a2488c4d4d87ea0fdc3e195ab0e2e35322d5c5a30b5618826adc77b0fd9342e1f983f70d8e1b2468549eb8aea15cc4f54d57873652da6a9cd75133524e636489389aa30dfc1c081cb0e8e0f926a7c3a70ff51f7e34487de8cdf180c337495f878a0f2c471895e9a9b27d4646cd75132d10de21b8513191a2712652c64d0c9e2754248895e886f144c21b8ca513761454bb089c6994b144c65289ef0a2610dc4de49dd93ba515221bd51507e216ac1f99761287610da6a5c77528a932de1f883f32a2a32da6a2c8172df934e690f929f0512447269bc8e324fa528a69ac76b07b1345638b876b0e5d09d604082890c6209d265ac2b12d3d32961f983f71cd126de04e8dfa9367076c3b149af8b8e59ba4d5c31f07851f7e07b836505921f7ca3549a782ce0dfa4d2c0f11e61020e17c8e4c80bb020c02e49a38aea15cc2534989892223f468982b6924f32344938989210a268c8648263297a40fa4d1c3f521620fcc8538c8d0b4616ac30f8d132e0242ea4c4d4bd191a262449383f307ea4c1c97f971b24fa1244a1289b89313249c2d185ab07e60fd41308267248648f492c861f2496344cb80498587e20fd41fb935109924e424bdc5372bf117962f295ac92ab0f5415e4939930a397c4f848fd87e60fd4b73480d936e26bc406976711f9203665288e312aa0f2c65a89b312f61d9c68a89af1312268c445880d2a7e) (ReplayFast.packedGroup 6 0x5d6c106820f2eb116c6106820f0bf65d6c12e826323c516ae901921705d2457a2d1c5a50b661912186c94512de085c1864021843216942d980210c8908ee49b89b50732261a010c23b0b6e16942d9820f0b5a084415682af0cb21de4ab282a9039e16242b380211276239c47f89bf133a272404e83af0ff500863bc8589004216b4b42842d0cf6161e235843a858b08341078d0d2e7a3fc2136c3912ee508ee06886630475047e08f88c2848f1b2c12342198b560b142c3821904da256c1de856b077604a4624426d92ca09b42ad895684db259410c895304da168a2d5c9650b0e086447983bf077a08644a9826d12b6157c2d1c5ab28910b162d5858704320b142d183bd077d0b1605782c48b5708644a981ed12ba5d9c47945a392ca256c10c89530ed6026413689d311e602bc4ae95650571161e10785b30a1e08341369723122d1426107834d21ee0964894434d841e0844144926304b24aa2162c21905650b0e8ed912284db24c410c8953074a259211ac213041a4d0491582f52599086e2af8d148433084c10782192946253a10cc1fb0a1216c42d58951043208d44a5821b12ca23cc498871902ba0b0446e826d0f7e23242d18732858316942d9826f85621912136d7a90ab2161c4ae42358b5616d44a8421983f6086448b421b8426083409483b7064508664b185b10b660d5410c8961050a180cb16931e843316ac4a888d704260834013820f042200643bd82b107ca24c446e82c112960edc47980b3013a43d4880910d21ca09bc13682c50586086c10c823485830b041a64509871216ac4a88213041a1a844a5832512ca0e6c479979f0a111a862d58951072624c22dac2c11262245c1a6c213041a0d3410b91f88b6325942d8976112b916c64b186a312ad16ae10982110b560ec46a845ab92ca252c10982111ada23cc2db802b0b4a00644ab86c3025e044c3548213230e083c8b894a3129e0cc48cd43bd82e20ef22d1c56112ad142e00d81f9024e546cac480a501cd13ce39a87370e6513963a887490762340c1c144bf80720cc42f296050fb1124612f826523c911ee37e87030ec511e6a558b6a886f33a456a855f19bd0fde2f185c104b218221fac6cf0bf10fce00d871f0e4618521f8c4d5097e4d8a1f7c4d1099e12ec9b343e78aba15846a143dda2464cc40bf91a287b707b40f58a4c877b084c1088725070d0ee61dc83a1073e2bca1dccc37074e2ab21b4d213242a11dc90b43678d9627f2138c67b20a9006e00d9761138a006c21b8531124d04c623b924481d720143e5402d8eee1dcc15c40298da60d1a011c3b31e1d006e00d802301d62802011c02d003704c401489c70d461d9c1388577003616d42d186bb00460fcc1fa83f7132e257c6858d7513ea5e9c9bd88bf1a9a11ec9c742978596549a0dec49f09e606f4a3e4271826200a400d85b50b461aec1f883f704e24d7c9cf84c309964e9c6bd89d50b6a168c35d89c707e60fd41fb848b0912075c0ee874b0ea6155c2b796ed034e3c3c4b8880c84e304c401483bd138d04c628580eb8052006c2da85a30d76008c4e383f701d6272c1dc86a3273d00a601489e28037006c4f1801b005303ac4dd401b8046006c014850b077203ae2968cb6805300a4075802307ea0fdc14b401b805203ac01183f507ee0a5c4e381310ece0fcc13885b50b461aec1fb9383003611dc7e68437275a03ac01183f50a1614b44c589b9120226f424486c70c8e5af2098c3f304e216d42d186bb07ee4e0c00d8477005203ac01183f51336272c6ba81310add09c64e386a3139603ac4e386a307ee0fd4011899b1aea00a42b7801b0b6a168c35d843707e20fcc09884770a5a0fba098c3f307ea27744ec402981d609c400d85b50b461aec4e3802907e20fcc1fa83f7026211dc1b383db06d21a8c26484e113b2473c23996e718750da607582710b6a168c35d836707b60fdc1b493b087b7008c1fa83f719fa267c6a9436984e203ac00d85b50b461aec098847706ce008c21b83f507ee130c651836907ba263c6ba83da87bb344c665436987e60fd41fb85331a7626e21b3c5b50b461aec011843707ee142c1b383690986328c29689cb13165dbc4de4369886e0fdc9d893ad0a5a272c2b0890086cf16d42d186bb138e10dc35184db139614b4651413187e60fdc09884db09924dfa098c3f307ee04c2075c36901d625d42d84131a706130c9c440eb86d204c41b38c9f003616d42d186bb138e0fcc1fa83f712be27d42ad976f276227bc0758d3b07b70f7424f89d086cf0da401189c70d460d9c4cd4369938e15b41b483bd8d4628021b4c271003616d42d186bb06d20ef402183f702ea431c1f983f72706016c1ed847122990f6e04080db2bd50ef613883f30b6a168c35d83f706d24e0c0ba801b23a606948a68081007e431c06d805b2bd50da62b5856d003616d42d186bb138e0da41de849f07b50da62b683f308ee3e144fa80eb88f214f424f80eb00061d9cbd388bf1a161f0a138c27106d215ac1b48271138e0f9c351856d14010f9e2da85a30d760fc41fb936704e20da41fa83f326960ef424f856d07b70f6c1eec9cf19c226e21edc3f307ea0fdc69d89ee877b15b44fa436984e2006c2da85a30d760fc41f983f507ee327c1b4836726de4d2c9b38537131227421b3c16712ee0ed463342718036)) (q (ReplayFast.packedGroup 6 0x1dec4a3430d8e8a008c48a830d1271251e3a387fc928b009c00c80b3046a24dc109820d11b62454477809d1287439488e82f522192506185917e92771b4438640df8426083c06f493984260834108928f23da0bd494f493785c616dc6f6493584d65c14a9f4931846a2452493d5850571247e3be94f88d87172c361491b8b92191248bc06b27fd244e2af9554922305c4392958b096a0e0a487c5312f29243604e94e89213058c0d6490783e252740d54905a92617b470c4903819e00ba152c38703ce0a94a6a490183e207540d588ff814a02ac44548fd895a1234b4a411b89262892000c001001a046a252c0f1094923ee2d685ed0bd601bc01748f98eb21d2c385450b8242142a47bc0a701cd1836209805b2c1a20e2305c60d0b1a182a38ec03500ed17be2f79770823f047c1b3401b80361c720b6c01b02d9058e00d816291eb006cbd148f380363c7a478c01b2ef9185600d861491db006cb8648eb80365cd2474c01b2de9239e00d94ae91c7006cb5a48e180363eb246fc01b2811237600d9588859b006c16648d98036546a46bc01b2831197600d865c919f006c46748c3803652920a0c01b0281222e00d93ce9113006c9e8402f803600ba2dcc01b0b7120ee0fe950288db11b4a2a48138ab233620ffc56703fd204601f83fc901f2a64737825d1c7d203633a867d100b07644d94235841a083c11a905484db1dac136421b874e086a1f8c4d107e1031e0638c38828b1ddc0a247ff8b8237d23fed5e303191fee2f9883a8fdf00f43ff47e58b862222278c5c709e11ea62e097e08cb704eca41445b8cb6116a3cac0031c211e160018f508e83000c6c3473780063eda399c0031f5d1cbe0018e988def000c78846f58006396a2d9c0031ba116960018f8c8a87000c7d3450980063ef2279c0031ee90dfe0018faa8193006c149802101910d362af9690865709943ca42c58ed65a8a137c26520cd08ee26c9746846b16cc2874219818e1f6a0e5c0031d8d06e60018eea836f3ca4010418d80420a4c13782b3031a15640db959d0b4506de0e5872f04de00844d6899504d6168c39b81b7031a1ea40e5823b0e5e00843b58219102e50dc405955129ca2634a9f8902836f08ec3978021041a16942d98211036e09ac8f786452aca1e1405791030a1e0d3449541b7839606e20c6c1cb036e06340dcc5a50b661914ab28994836f08ec39b872f004208342d285b3042209ac37a91ef254e1914238846b0cca440c950850f069a171c95485e32a0e561a0c6c1cb04761cdc397826f0042063447d88f704d61c643b58c15036e54d20c6c1b9039608ec39b872f04de00840c6898704d60574a9f8811101e202c3df87ef117e5ea43a088e113625394284418d8e5e008439b9511102e50dc40c87e5101654fc162888f103e1efc195823b0e6e13cc34f81cb0e5e08349158235051206344b5432b8372072c2b38994858b06e40e5823b0e5e00842d285b32aa22634147864529ca0b120dcc26f0e5e1cdc11d81cb06fe008447d890711ee1c5c135951d02c206e4408880f1016243c40a87ef102e150caa8832b08822e34481437f839608ec39b872f04de00841bf89a913221dac135957e86ff072c11d87370e5e09bc010871702be0dfc4c3826b2a7e2044407880b0f7e20543f788bf2f52150c3a088e1088226c45c68509aaa226821bfc23b0d421cda0e5c23b0e6e084c10883bd06fe1bdc0b38509039625fc39988f48f531ea448541cb8a121cdc3b5821304220dfc0e583810e8e1c540b383bd04761feca9a873103da232c477882106a234d23fdc76b0ab2162410c8819111e242c39887a98abe27ca284c26f0dee25e4284821304220dfc13781cb07021d1c23885891359142611d872f04de008410685b3041e143c49182330a12478211dc7370e5e09bc1098211074a0ebc11d89a711f51cde397826f042608444da8737071a0e8c4cc89a712211cde497820d0b66083c287972286571dacbb9951111b10636109820d031a13cc087832a8e6b000c79a472f8f0a1cd413787a902ea57bc4a38737126e24d44a2876b2a2207b438c815d2b3a207c40c85590ace1efc40a888f12821cbc0c48943099a15023f8c83f1d051ea6137802105260ad4478956512891e16137874580420a4c15942198426083c1ec821912551cde010829305691cd64a3821304220dfc0b388f104de1cd41d389368e6b084c108837f02ce0ef41378937128623c4399c55f0d4307b4a24426f8b4a16cc13786a08def084c107821107020dfc3a8967c8deb0084107821104d60e6493146cb839a0f92350c021052616d615b85b18ef627b2186c26b12410b1647b809d11bd08661a894a31301037ea51891c816b084c10794a2804302d4010892a816b168c05a867b0b6102d610c85a3055e008447582190b460ab40108945135a1a8410c85a3055e00844a28027003202d4059890b013a037a05ac81f0f52206c3fe82190b46083c32c8211055a0aa40ee8021138626b44f080b501b60b14a488945041a083c0878129034625bc1ce83572e460c3430c86a713f50b162d180df8cf60b1205ac9ad03de02d406f80990b691a864ff876b2f4916d64d681ef128a073c0eb89ff0ed60e94bd28819111e16d42ac855b278606b44f98129077a0eea2dac76b2b4651244ca83bd13e516c62d8820d041e) (q (ReplayFast.packedGroup 6 0x9840a98711125a07846f98f5e83c3526c08781af009a07842bc857b04521c1449b41d383c2074c0ab81e103a607942be86e10d86358c0a98def0ec2198408b870527f639e4725891509925ca22bec6c31ac606bc02681e10af215ec33081170afa394402d8e391bde4fec7258e5d125239e449bc6bf2dda15ba494c1af009a170c48284711b5919863618d6303b6099c6ac85fb035e01342358e4b0cc238643778e78920b036c46848ef8bda2472443c7cb27ca589a177c04505dd1d86731962f1bdd1d5601b8e7e83b707840e981db03cb043c0a741db8d8639046b7803702a606bc02687610eaa07940f0874d03a6076c3ad8dfd0e223c6c477892d1e0e171c4948f2b1c3215f42e58f0b1c6a3c4c02d834512723a14482893700e6035406d82511b760074443493782a61e0c3e58937135d24e601b825718b124b60d7846b009924a60d7804d2c5e3c6401b85790af61324ac882ed105e376c3cd856f00b6069449c807291df37f4b178f19006e054c37088ef0e0a4fec7958f070d0647a2477c03702a6045c6ac82651cfd1fe62e189468d8707840e9814f0e5a582a221cda31b1a13246bb42f18bd610e2177c1531aee22bc6d142ed806e560ca1e8076845306bc026847116c901de01b805904ae01da0a9c15305c60bb479582291e020c1c1848e411bfa5134705422982a60bb479582ef1252054c17182f1088608a4720444382a60bb4795830b088624b46dd42f18baa054c1768f2b05df06bc02685790af6390418596131bf90bb60a982ed1db20b8c38442ed82a61b0c17882ef05da3cac4778dfc8d8738e40a986c30ff237f2496c1af08e20132361cf0102a7054c361892985c6501a361cdcb02a7054c36147118a263a02361c94f0d8606bc026894b060209846d146c385c606bc026871102a6253cb1786c301fe24a47318e791abe0bf472281a7025e358c018804f00b6392c03b84c92b1924a60a98949129d1fe60d78f9d00991b0e494892d1df9054e0f0875b1c32172c0a98705293655cc3fc41538eb607840a983450d220b8c361415383c2074c3fc81528e230b8c4a6894f0e220bfc1738a071bf2172cb104711929a25444a782e31bde0ba471e86910d871d343ad86bf0d861c424a8c94f05c61afc3828a0705fe0ba43848e3c929f253c73c83031bdd253e17f83011c5d25360d7804d0eb6078411883470ff225244a5ce7905fa3e747224949835e013418082f91f3a3cfa3fcc1af009a4f247ce87f91c7a0b94722494785ee3b924a2d3f310a2381a49ccdbb01b63c4a49bc5c904ae19eca508e84925f19ec3a7492d860238f2494c2eb05ce39e2491c5eb085924862f6861e923b19eca1d491980862c0a276c04309da04722bfc0db0d2515f62be857f0866040248ac6830d0a398cb188e3c91df511c72048db86ba317a209c41319e91aa6b0895b0835f06bc35485790af60f9c46d855b15fd236e2bd857911930f9c57c46e38ab6157457f46a99da606bc2bc8aed0af215ec51f41afa93606bc37186a8918b039c15e46e386362452354c5790d521b8c0948c328dc715e4354810f035e068cb17857b1a3e1b8c462850f0c6e232446d48c5888623bc2ac8443118a118c6e748c9842e2daa354c1292c5e06bc0d1810f0af21aa448c8c451bae110c78c88c91fa6134426d8fc327f63d62464d62f288e1b0c731869105ce3bb2354c1292c5e06bc0d1810f0af215ec2ad8c3d0d5224741d988c92c5e24844918fd30976130c7ef93fb1edd248eb178559288e1afc77a87051cce0b9c77684bb1ddd2486087960b088636b46f582e71dea36da48ec57b025215e42ad8c3d035e068c65c891d0af615e42ad8c3d0d5258bc08788c9919207940f081d303b63c646dd8f2b0976110c3828f1a8dc71b8c7c1855b0af22f8a48ec35716f1232635f8f2a8dc715e45ea41af8dc606bc48e88c91e6d24762bc857d0af62f6c5ee849f17a923260d789190eaa15e41d583a50732232429b855b124630cc64296352f2123263a685790af623220d7c6e30ab2074c0ed81af2c5e3ea2371c55903a6076c0d7962f021e06c43a68579123a3ce449486e317aa248469549298e9a15e42bd8bdd1a860eac1d288c9987a1fb465c46e38af215fc2ad8d1119d211a47c984771eee11bc7ac84db099e3f4c37188c8923b15e42be857b0afe24746828eb719fd24760ed85591232074c0d881af0af215ec48e8d1f0a6e11a4491c57917aa1d34799892187320e9464280231959247648c810f0af215ec2ad84bb098a130c66f8469123a11dc2378f5f1ede3d14371c4330dc524762378f4a923315e42be857b1a7a350c24f8d2a8cdf1b1c3b6866e922b55342e7960a91df14dc6eb48db9cae14dc73148c99f2e14dc7e148c583a6076c0d68da7021e110a407cfd7101d1b2e6c0926321ee0a248f041bd9192205446288630379139627296d7068a1d1c36548618cfa3c123a2c6410c8616e2209c4931a4d0ef635c86b70b710c3620982671af906de181886081bf08d406f891900420a4c0c6830d01be246405a891d125e245446d818d0042084c013820f042200640ba809d016606dc1d8892104d643fc879833122010c3647783b7056506de0ba818d12460efc6a783bd1251037e0db830d046a24dc06f834f125a19ec387853112490c364a28235036e24dc1718021061a) (ReplayFast.packedGroup 6 0xd40db449988ee12647618e82959708d44954ab7ac3e3d6a492c23512490e3669b838d156e0e64565463d8c7a08a26abd14b24aa0a2495b4501922e14040f34d538b3a5822110d74f044115361878ca28a234964133903e896f0754288854d096d2d4615280e106ba2d426a8c13f0dbd353682a880f088609326a1c0132a252b060fc88e329590e361c683a5158134de1d183af072e31ca635cd3719360e646354d37874a0e3463f4d35873a0ea41d58aca9a271a6419249cf886a11ca4cbc9cf132e0c048e54d0b810e3ba2681c6370fb533fe36b834499fb1b5ca934cf5834e11ca678c04f2f01338631a87268ec352749fb876099af024c1414ccb8b923292660c04702a932e605680a711d52a1e54983868ec317b43b048e38256238a177c3cf04520bbc54349ef93de1ce265bd2f10dde4d7a65ac5d1194b18cc3224c8f8c7a323a651c7252cc11af646a86bc993f245c2164c8f86e609fa646c697291532261c383be990b114c3ed45078a0e120c0f34c678eee254262fc7772985316648b842a81a70094069447988f22e02628c9650495313eb1f8428989307cc0d64c438ea20dbc1a44c398d92121261bd67b0961305636b8228980f1d441b78344809b0b2c0264befa43e47e417b915897431a9490f4b658cb20a4c01083d30ee623d41144b2188860942581c22908861b5c12845058a0a37cc83d92f9106e49aa55ec4dd09c2497a556c4dd12b12a5e4ac84e115912a4e31a8a878e3e16e2527c8750db216e24d0c9a1197529363b389128e47106c2fc42d785ae0e1c39185b894870b5c1c38725096128fe0fd874c93f7169c4fd4a17899613848a64a0b8d2e281e082948a9407436486f84c921b9280650084dd09be4bea500d2f709c24c724ffc4db232d1b5e36d86d70b71155600d816d0aa927f614185af05c127ee2d786de93f318e42dc49f7a422486c26e915893eb0dc44f8c0931ce527be1b881e693db0f4c445897092ef073c0ee8977029d141e035850693c327844f693430de24cea4f6c6ef0de64cf24f5c8f50e1527a60a5814d03cd2796b3f911693c7049446e49e1a5de4bb437692ea81371bbc2de809a93b317547c749d193b227424dac9b52251277e1188a990d860cec31985b882c709440b1814103cd27763a887470e1527064ed89c11585276e1d283a315b527564ea83a507462bca4ecc3a5142d275665983af1589274650583af149d273e4cb915e939b2a1c1d183a51525272e332962693930bfcae249c781e25ec24e2c1f110ad270e977830b23112606b1986ed1302209a4c7c98f266927061d78c9a8a03140421349bf8b7e59024dec5bf2a0e2fd24ddc0590bc62fba4dcc303245d26d6377912a936754b438785d111e926c607f802e935b039407181e683c7057c38b81e29353290c52e8353149126861a78c4e933f0f0cb3283288973007c25c499d8036153a4c3c9872bc1266e01d94650f4658f24ccc55128b1265e17f830324a10876afe821c8eaf1d5c2aa49958b8a0104b0349938c725a1a050c03d014126466478493192d263e18591a2931b1b0c16e48058a9a20123d7c01b0aa90fce1e783f304510476078817f007625143d7811c931719ec3114989a586261ea79961888af05b422b8096930b261417f82e7230526168c882f32581260e22b855093034f9430545078a0e2e824bfc8dd01cd05460f98151120206a4b79497d839e54aa4bcc3d1027a079a1c0d5c1070125de091812b019125c60fc80c503cd139616583b109c925be0fe813f2de125b61d8945692d7171cb3a496981920aa24b3c2990c7d2596034806503cd258e1328b8e8aff00e42bf496180b6099c38e495f8b7a4f524aec1490969256e3a681918322079a4acc95912b6474c26d91b092b7130c26291b692b346cc8eb49578cae1f6c246969892a7024c0f349518da61c2a4a7c1f502ce0ecc0d548b18b8a0bcc02095b72b9e22c43e98e8a929b1724a77494b8ba237b4472868b0d1a218432244ab8ba219ec28794ef2d8a0ff425542a596722c8407083531649013602682a4922f013448b45ef809a17ba430c04d10c111ee026847a8c6701343194949809a310a4a3c04d157924de0268c5090530134414492d809a500239cc04d0e71219e026886692530134b814915809a5ed2478c04d1f95235e02688f0810f01340434697809a1a5a46ac04d2f551d8e02697848ec301349df475b809a5ee23a6c04d2a191c460268fce8df701347f645e9809a17a2361c04d2aa5198602695788afb013446b4105809a04122bdc04d28a115e602688d488870134a4943fd809a1bea177c04d282103ee02680fa845301343b141e7809a079a0f2c7672d4107860ae871903c5076e2468c0683a7013448b8428835f16f435895810c1105de01a80db2e6d03b60768177023905ee2ca844882a7367c1fe41178b321122026ce81009a045c0bd81d303ca076c0a9825511de359a0a9c17b125a35dc0e981531be50136026817b03c2368c0e981db02a6356437782631cfd01360bd81d3035e0134022846b1aed0796370817b03a6526cb178d8d03ca1c149fd8da31aee110c34182ee83cb1d343ad8e190e1505ee0ed81d304c2054c6f9892d1ea6074c0ed826102a637cc49681e51ede17140bd81af009a036c2388dc682f7054cac7970f00b605ea0f2c1db03a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6344e08c6b2ed207ccb238661025a278a063c0e50c8619ec15780b50cca0354063846308d656740e284090fc50716bab8b5d1a1a12b437182651b69031e0fc82af016a19ec06384730c7e0394ace946716ba343425696011256190c320867d031a039c628896501821b5ca17858310c2152c2d480c1031a5abca9e94c312fa238c6f640c7816a19eca33892b01ca190c320867d0cea0abc158818d0cca03542ac8467018e0714152838d0fc654e4b4c801d01ce092c10081f30dae1ff21c6c7232eae1b8c2df8db51ab236da152c0d52e460a94b4c8b5d0693080407341c5831a12b4b918b4b16362d545b1876b0ca207145a1857b0e8a17bc38a953503da2d74ab28a88854b1c8cbab86cb1ade1b8a072c67b055e0ac4152846f015e10ec25680e520aa2732072c0d5016a0a942378471055e19ec21d84ad071a567407180e5015a029c05784690c8619040c688c90eae155436b834910c2107c00d4555816a0abc33d86750cfa190c152846908de02bc05380ad08e20394071818d2a461d5c1ba888b1972366c7b993bd10ce0c9220ec41b083a15523abc1d90ead0e3693b932324565f1c84b42a58c8219ec15780b50562199406a82a508c611acace88931afa12b41c687e32d3207e447b4dbba456425c132933e871b0e34bab86e31b6a358c6dbd12105124a8a6dacffb05124172371d1ef244e488c24c9224871b0e344ea95310dc636ac6d6d0ed051647ca6d5c28d050e441a6bec0b505620a94235959d0c86190433e86750cf60abc235889308c635f44e6838d13aa4a34a7986e29afb118c235889328ce36b42d48d7d0bf2363c3a8967b03f2039ca648daa9afb10bc6be411d898e04726d6c18d0b721ebc2bd9539071a36ae4648d4c9afb5bcca414b51a5d648641469118854b190c320867b055e02d40c696f3087612b41528ac18dae0d1a44cc3792a711c8e88f922105124a82152c2af0cf610ec25696f3016a0ac40c686650e4611cc31f8d0d1b56107c1ba81f901ce03045a88ac105491c8e157867b087612b433e8675016a0ac46d585f30e46107c6d688991b6a273244cc0c7095a3434a9c8d7d25ea080444c4dad8cfa19ec21d94351b5617bc38a841f055e12b405a82b12e4636b46da95150add36d6a33818d1b67142cb234dad8ab2159c2b59749169a54d45c14dab8cf610ec6d5843e8283075404b8140955334d455483a5156524aeae8892a9b5707e429381d29a1b5c8c81691f5051634326cfcb63074a2d2a1bdc37b020e0b826b6d113241e0a249494d4da54e449c144922a9a3f1c94b4b434987a2050401781e7020e0d225a8c6cb1b2a2d442f18d6d21ca47b4145920e971b17446cd492b9c8636f41448eb8817f02fcaed40b5856202d433d893f171a083c82a892a988702bcb7996ec971b190c32080b50ee619ec5c689eb188626ac64fccb92de652b2621c0af28ce5bccb768c4307753126843931b04ca486a621d46f1bd92e3615786430c820844ae88c8f11ea2182406c94b13d51ff697a856e89eb497414492b8870f218c27a43758a6210fa0e9d467286a056464f4151a25a0a2495540b58562190c32081d302a202bc17780b50dad05460e9813d0c8207e433d946701ce0abc33e80c101865a640a883752dda1ff41dd8c43041e12b4285843b08d631221bac13d077e301c1c342ef87860a5c1df41d38cf60e24406951505de11a405780a7015a11c41df94f3055e347c6cf83750cfa35340e98b6a85df19ec406951503f250d4a3380e7055e030c62882ef171a11ac6248acb0a152e360fc80e701860564b6e85ad1b591ff60fc80e701860564a3394351b4a11ac624850b02521ff2177c2af0c8207e407396990186030433e815928ce5bcc33a95150c860efc1c387510e4a5e1c2b7847305de10bca4142ef8bf22b2c1774387877e0e1c1098daa901b190c320815108d202bc05380ad08e22e341df959d079e347c6d981d706ea20340b582af0cea19f45658a4f005e1d8c03785f5049936ce0578d9f877e0f3c4d64d1f9596222a0a8c1f901ce0544678897c9193347c371c6e31191347e6958d9f1a3d074e5468b79169a2e0c0f683e7289105460fc80e701860304b7981510b5a36b46d541519b661d440fc80e70186030433e815928ce5bcca1a86750c8619040e989250b72006c17789150b060efc285956502a136ce320867d0cea190c4929435045207e407380c30182519cb798a4f1b56142cab28c4902a314cc0a84db1a0aa2d726d6c1f901ce030cb79850b292136ae56083c29b4f4ac4144924c9b4b10ec2f796dc9b47144ca1897169b3f157c3718aec91d323a4b794d9da87e1f8c00e842c9af70f0c1df8c071af5366e46a86ba9b2f2454a8c85b89b2b4a7488d82892439364602190d29abb4a646ae92189b1f1b642fc4d8b8b721b643914b51a52a445414492109673451c14492b491d72ce45a8420d8092083418d814f11d6362c0468b8c9b1b011c3a64c89834632241e14d8b80d604fc2164d87806e17044dd4d5fa4d2357c9724d83841a52b456095de9afb519ca1a8d7d01cd3606b4c87d49afb245ca6485a7085935ee16583869adb01146b64d77af5a2fd26b7c0450bc635b612c89be9acf0e94a734d638b8235626afc0391375356601b8d589377097c4dd4c89862232226acc2652909330666088ec836f) (ReplayFast.packedGroup 6 0x55c415d42b587a60ace15a82b2954b16bc552439198860e446368cb287430e841cf8ada977b2ef421545f98cb2029406f86410e8a1b5c12285f8990f19d433e8d9a98d705fc4cd4c63860e4e8a4c7c98f244d310e6438390988345848ae4c178c320af260acd4714fe124c6884bdda49213249284bdba7364ac49c587df25b10ad605282b493ab27545ec8bb9074e2a7a5d5cbab05512ef6a2c85ee97575d74b74453f82be14fa228c67d0c86366a20bc41708a216e24acc6410e4e2182449c48d297d0b5e0b6855682d705ac16b41a193aa2f520cbc1a1032e079a11cc23909591ff608187fc8cab19542fc46538ca6256426f8892965703845d58b2b2f7a2cd25ddcb0d179a180c5e54105900a04125d5c0e1164e180c6114b2198825eec51e475b8eb62c825d4c3af0746305a5ccc3d10da618ca564c04515912e5e2858bb697270f4460a4b67a662450c0be91c6961f169c2cf861e960f00fc6c84ac9807a010486c469d8eb21d4c34e88e093f727ec1144aad89864eb21c8cabb15e60e445624aa58b42191208dcb7f02362d9a54dc8e1091d2a5ea2c841e87e71dcc1f9475584ca1d52486c3a3121906de26681b694c71584b4e41bd8ab606f24c1c1cf28c101761f5805c91af07c446b42339a6a08ca076c03b01d908f63b7823c91ef030447b42c18582037a3fdc16f13051d16527874488db147c236437b8d320dea035c06b0ff5293e05280de883f08c420f49e38bea08a24dbc0a5056526b62ba94cc8d2700e43494997875a338a333c76d0ccd25c61d189b6927f157463149318ece298a480c2672f8520de12f8836859b5b0c16648e9891a12b2182c305060e466a0a9c04302a5236e46d8c4d06aa32c246ec9972b41234667f820f0681224e2638aad26cd219e2d3801d285d203e65983ad15892036a4685568ffb041c0f34723831a237237dc7730e151b8e34883828d9704fca7b875d1b2d0e5659e8b83165e2e041ca8b4684df4cec914909504de4ca235bc6971339194e5648a97296a2562328caab181e0e9c6134105820a251a2aac3a1162d0ac65278228854b2e8c3298b98848f0e2c5cb4233854a1942100cb1903f225944b8942e835706ac5dd4199849a354c12540b592ca50ba052c0b5056202945858201162e07e41c4893107420e9c1c88b0515062c2409483cf02ce240435b40a5816a029415882332b3614b45db40a5816a24c4100838904665674acd80a5033214b4285419987a21b2c0cc9466814b08ccacd852d040202d42aa8233016a0804acd852d0a1608ccacd85230a2614b43bc959d03f208041c480b5126253b405283cf048d1b2e09e86fb135a36ca119c2b1016a08cc5dd465195360eb45df4357895a10ea119c201016a06ac10080b504661942157c35706ba0382119c1f904020e2405a8931055e04a44808b9317c608cc1c88bb102ce1ade4d6957a871f0e3c6c44653874e2a52328cbe307422e7a2aacbcf07422e6a0d5d68917c5029605296f328ce039c0d586fb01821246092812d005d029605280ab0332222c4d641f3adf21244944825724b102be0f980af01cd142e5e783a715390a961d0839f154908ce1e88a9904662ea2100c201016a2c3410080b50549080633d81f90a16080405a82b10af615542028daf27ed1556100857b17660abc06a907925da4b9412f85bf24d212b4973805b11a1142e33d850b127e1552285c201055e199406a850b095a10ec5d9857b8af619449168261213119461318267206515ee976920f04ca41e2285d0551766142c2a5c54b2132096c93c454b84ce0974825450ba5da4b9483c85bf1abd0f663b783d8893304ac091802e8403126405a854b162a15ec1588201160a07e44988651160e04f4285814e8ca302d41588b0b06b21dbc1ec881b116a08f43538b0e8af702d4289959b1621152e05a8499127e2c4224cc67b040202d449882b10a96203c82a8499193e04f4285c3c30776142c06189368a9707e411393db2de6550224cc2b1055e092c03483c30776059c37d44098c82190c4064405a4e22ef41a88baa840319ec100420da4324c5c132908484030834100854b016a24c415884052b3a55942b38559077e5a0c204440591d215ecb76849905dd0a96588852d2b3508361068201016a24c415888e9080a5bb417786410dad080605a89310562194c10081f91886327c1df812b02460f3c46e82a513d108062a586530a2602d415881f92e1654546218200854b039c0b880990549083615780b5087612b4a8a865103f20c6ca5696f3284616741064653816a24c42bd4651a0aa2c422a5c67b0a9515ee32d81f929060554b7980a711c5152e49f854b0aab02d45e4454b8a62152a1dec6530caa0ef447c454b816a24c438797950d6e1b3c3a244998dba14ca242d58b096a328a221c231049a107e54c844288132f3c5e68a9d178a2f0c6318bc6871b17bc62c42a5979e2edc54e8d4f178d091e5e78baf178e2e9c5e28247178508065f18bbb17c22f6c5d48bd515421b1c24241c58ab62f7205ac0b529ae5bcca4480150026360a072c5bd1375031e935825f20f502d605a82b10cca0354157867b01ca031c23480af08e25514ace89c1038a12b410082a50dc609945ae42a5a6564aa49998499265d08068469091211e126482e41c5ae462d72063c0e5016a0ac406394672de6)) (q (ReplayFast.packedGroup 6 0x55c09d9417011a07445528f7b04a21b7c32d9781165629dc9db90cb26d64c649458b6116be18046e3465b887e174c1f18ca484df05540f981d3286611e40ef83b3034604a409395b503f6055ca0b808d055a54e46ae88e708c610fc10641f383e602940fd808d03a6168c2548b5c83e7077c04681d102aa07cc387831f129507ce0f981fb011a07444c1815504de10fc30bc04f0e9909be0e98b5c83e707cc06f81fb02ae04eca19808d1306074c0aa946911c611e41378dcb0ba6118c6c4426f811a11bc6e641f382aa07ec4c181d1011a074c0f9826e87072cf45c0834f165d09be3a6804f1b9507cea0b81fb02ae04ec156824b01be05540ef95b5286602340e9812b076211e4a9c826f03e6239c231843e84df11bc6e541df82aa260c0e881fb01f6505c04681d328d224cc2d883e50e8e2a940ef812702521ecca4482dd23f60e0c0708b05166a2c8c1cc89e083bf074c58881fb02ae04eca0b85b11ef609445528933031a05544c181d101f650cc04681d303be0adc06a84a91b4610ac30b95df1d120b748fd8b35150a0ebc137461783a602340c684a91b4603540ab813b02aa0b8c09588e329125e043d980a716a209bc5b08bb5051a300a0efc1fb02ae04eca0b85b11ef6094455283e50e961d1c0aa898303a203ec04694690552077c7c789d905c217442e99559064a10fc61044a982aa23dc254843e89570c7c35f44a9809e23b221cc98302aa185c04581f9198108661568ab10ef6008c647827f2d9e27ea046c92f0cf602340e88439288611a410c84ab09510236046867b125e260c3ea84398b9207444c182bd056e07eca0b815709563e3c09d84a916820aa2046cf3d011a196ca41813f124611bc21c408d8cf624bc06f81d1057a11bc0468f3c8e1b068c0c688fe83bf084413c838311c60b720e8c1d103be055a30bc211008e022caeb888b0af10c561f18c8f045108365b08b3b069e2c9a0e9c20d03a60554a34861705660c543879475288e415414c870d135615ec1c297088e1b05549e381f10252055c7d096628c2f083415a815528d207eca0b8777062a1c3ca3a94470e22415218ac1d31e790bc62f58c58841b05546d782f10c2e0acc18a829903a651a4106813d278e35ec365cbc9138215ea106c1d3179251a415a8617062a083405282359ef60802106c23528d2055415a81d305e2185c1598315053e0834386829918aa184c4078d95135634e43769476846b51a40aa8617056608d402386cb014e27b2365c617062a4f34178820d05660a8411a81d3057a19f432086430d965c72157c2af19320d6c607470d938a5c7218ac2f103a6055482a95df062a04a418d94a317925d3c4e08c6e8c2f0bc40aa81fb282e055c09d8dcf0c2e3decb314617a8660bc40e9971d1aa50bc64c581d385e2074c15a94690c2e08042fb843c8c2f233415982f10542074c15e841b8cfa106a309cdd11ff10bc66e181d383a617b4a3482b50402233460b88ef03a723340e9865b0c2d074e4668155046a0bc430c82bd290604e40e9804f2de6029c01741d3919a08d41788619057a184ca41813f03f2074c2bec8f719810bc6466815505660ad417885cd0cf60af4b5c948303f20314b79857d1b6d0bc6178891c8c2f19ec15e408d8c2e07ec0ab813b282e2d0430986190eee24cc09c81dd286605542be8cc103462fac15b808d0d9a1c3418f93bc97d7068c09c81dd05524ef418f84a8919b35640aa8cff17d6233267fc15503f6055c6ea804f1ab2185c30c823508c63e3c23788e6811b023467f96ca9bab356430b81fb02ae04eca0b8b410c3208d43bb81dd056a12ac7c784a90e1a0aa448d86cd056e18dc67f806b0871374688d826521c935664978d59119b505c4664dcf8ef60ab41f2824b2b6a4152082c10503cd3736a6b820d1b9710fc5ae41d383a610e26e4c149084a51042f98346976b401c8a791310d5243ea3ecc865176a1f626e3d6111159354eb888dc71aa641426e2c6631b89371e12e825b2191354e133825b2511219e15683b12ba9144606d8a1c841b083428882631aa5106e05280df087e10f42e984ad083652fc231848c83e70b8c3bd87ed0cf607cc0528665143a2a2404e914f21d643ec43390069b8b03441544d97a10a486493793170b8220da433c5c11dbe178c74344e59b2e3fcc133825b21f909f614c873b0566139413f886704f9106e21e841b279a277ca0940c7818e4be239dc2990e75370e6ac90548a93007400f8549122d36fe00e817312c936f61d882ab2b8d054e00681529b6f0acc15e80c5055101ce01c80729b6b00e402190169b67466497c931f0ff24b1a6cdc3b7057925764ae95e09b2f446c7fc825f21e92f9e1f183e1191e2f9cb6793cb04520cfc4f7480f8af63654407826521ca0a2c8f648e98ffa0b8235ac173122d1abe35a85910d5d211e47494be88ff5e74423847e9b231da44894d899f1e025a6c1c2ad095935f6988908104ca485a6afc197078535665d9843e860f0c1c9744d5384c24322601c74f180534d65528dec9a230a74b6f4d0da6260bd490b4cff91c20862466c8cd20a9338e0c98964856b0f3415a4c6d8eee31b2083c107070931b63b982bc9387270c9074c43a4324bac183931898231ddc787480fa06241e41468ff887a7238424443b98772203c60843a18742326c1d68ac28577) (q (ReplayFast.packedGroup 6 0x144c052856b09661cac5378c33195a34a469588b91a350e0e06381f12b7225f433d9491027611c4abd856b08ce275c33e8da528b25b72148c29114050de6add80788523285c8979134843304840938195019227a20d4c0c703e2029406f83cd0b621dec3f681a70352066c4be949115ea215c10c94db00a6119c473428f82e22ffc1688d1e84f7536c82a426b8ac22a32110c1bd2f4d06ae1d181aa83432ef400e801f0d69031e05280df0c86190458e81a104425d3c11095150342031c05280df0c86190458e974a834309ac063c221014a037c3218641163a19f433a827b0cf6415415a84e5056636bca4494db002a005c17189771ce606841878e9106e60ac40008c8d0af10006b8a80c71b662e940008bf4834319ec82a9489002e36bc046827b09ca0ad411080a501be190c3208b1d0cfa19d40d0840518aa152c4e885270fd21144646901b11b5068633d905529b619d433e8daf056a1dfca44801704420acc149808d0cca0de40d0951511ed068633a96ad0a4e11442aa81a0844319f42d8838904420a4414780a51622289404e8a8c85235404a8a94ff0ace2682147c0a501be190c3208b1d044209ac04685130b620e2415683cd0cea09ec33d8b5d0a4e10ec14784510816219c10a94db061e0ec41eb8b110faa0a445a28b37070e1f9a147c0a501be190c3208b1d044209ac04685b103f60ab41e6867504f619ec293843b08a2219c147838307620c4458883d70faa2d1a1ebd0ff221643cc04d9108851f029406f8053029e04e44738467168109ae13d867b014a199438f8a1d2a2a2892110c1fb055a16c41e680a501be190c3208b1d0cfa19d413d867b20aa13946d7948929b608841878e91293a25f400b803105c60ec442b83d7106e0a3ca8a826a851f1c4439d809d051d1cee55a835515b11c4651a873b145909ae646871113062f5404e8abb04d62a9a3f4c0db2e310f5e0fd83cd12fa527442b9715018e36cc2df83ff000320bc3da8c8d0b7e23b40009017157e420a000c5bf04be2414000916687470e8c65e83af158d0e8e1d283a315fd0a3e5e68355174d09be1378b0c84f7029432184710cfa53fc33a867b101e026406f8b5103d2073c0fd89b716220aa44e6826904f60a3c3f4881d2e960f5c5a64b51856a023405289e1129219f4a7f949d12fa215c5a0c67d0cea1144646865316d52cae15a89e893432a245b08b5916ae2d8c49f8b5a86970d2c0708c1306a6301209fc13f1229010e021803920310d2e4d0834b06b231a2592d5650a652c8e1458ea8963b1b5c46940fd8bd603f2585cb4b16c22cec5b18a8918722d5a500c3bf0622328a4ffd457056527ee95592af2569254e0948906811f023c4a949ed856625de4bb82a893c3005cb26457991da236a066c0cd0af1270605880a91115260e5398355148925260a580871875248e07f88f08da31b44b3841b78dde16f40db48ff9b3e2c3247bc9c1172d23be27d894891db1cac388d01b04b645aa2aad48b0e551416388834386862c142aa8b0a800f0b8c18e905505660a4c282921123be001c90e48718ed621c2466ca9d07362eba462c70501191946689834884f7551413d97a087430e8432848759402462c4ff919a8c7b575c31e8f808e7709ac523471f8e761c7a0a0c1dd028120de823826704b64992407d4d720a91cee40788370e75219e33e8c8f0bde367241bc0db20f62e54824473b9ff2445401c873b21e9203e84480db22351cee2f1873a8fab09ac58e477f8d862354193473ba23626fc88a4379a5da4b942df837886870d0c5a9839d166915362a683c280232a640088f23172a36e238fd71526224bc49368b95222d1c46976907925ca49a401c8b9086f34bb483c883724d10d0e1d583a5164909ee13d8b930dae0de41a146df87ca0aca36cd2f11be6485a32dd2f71be6486a2bec513011901be0eb806e89534be483d8265242111e6845830b202d10e634b84b08837106c18082eb205d106e83b82e720890d26192954b06590abe1578b4b164e0d645b041019b52040213cc01f1b7d03ae1b080eb0445023604681d383a6260ca22858b06920af2137ca1d013a2a22110c2ad10ce50520f9c41f0169074e0e9808d288a0acc149802128d2055421c944f0e8e32220e9c08d03fa260ca2b81d3118a162c04641d3831a0234a2b82210b160af20e8d6951b91055e15a8b8c811b07cc052808d03a61c3c2e88c0d02ae0744a348f7b1f1e08046db41f3811a074c0ab80df057a19044d941d383a607cc588422183f215f20f9c157011a07440e981f3014a520c0fc8aa50b463dec3bf813d027e1b7c2548479044232920f9c15703a2260c0e9815528d2037c0f995b504de4f1c0f889c5024e04a40d188eb11da11e41dd82b304f23572137c1f302ae074c0aa946907860efc18882bd04de11e420d813d294609f46bd441b8cca02340ab86750566260c0e9865b0552106c5ae465b82ae02340aa82b3052656d40e9873b2e96365a137c1d102aa09bc3a887250e3e59e2137c67d0cea218443a86d90e8907ce0ab808d03a2260c0e9815528d207cc9e389c5024e04a4475847929121afc6218b2e83e727345c089e10ba2321c3d941df9a1a4b020abc1d3162202340e8815503e604a40ab894b0e1d055e0ab80a501be09ba0abc15503e604a435f81d3286611e409381df03f6) (ReplayFast.packedGroup 6 0xea60d590bc85374c3c85e93a7274a4ddc8a1924d00661bbc2e2948682cb0adc15e81fb07ca3dec3a5816529b636bc4ec89771632053a0b2c2bd0e9e2a947bd82b7052607ec1e685270a5a037c0b2864908e60ea414d94790532281c488905511922c445b5854b07550ea623981fb07ca1d2c1e685270a5a037c21d87572872113c2298375083224a457a88e30752232438f43a987522e7a2a5ca1707450ea62a5857b06120ea454f464981be0af415b8f7b0e9e05940fd83e50e961d1c55283cd0a4e14b4233856f091a192414d8a071aea27c42ab46498a4e1d5c21d421996420b0c5cf416583f60f943a583cd0a4e241c10c8127024210ec0b28a770ead06c6324864b0f6d0596aa781b102ca39ca2a5cb171506152c58a4413882629ba53bc663146b245446d414182822b02518d3fd1039285e1468d7e922b106448a49ed97be270e7098a30937311cc2178488936b4d6c6f9924c8e3f26e46d68d4c8daf07540ee871e87e31b5c1f8495f8706158460a47d9a00609948a2421d807a08721d6d05502350ea61d483ad17b11c464da91128af34c846f992268757425c99192770fb24cfa1cecd1104510e4e1ce8393075631ca2a5c6a50a9512ce31b891a820f0b7408382da87bb0f745b342d981fe593c38882d887e305041a24309874612cc2bc83f085870c244af82c2854f0a9cb4c49b99b5635324afc28d050e4412184d0e923e20a2c91343058dde257a17ec30513da0bf44dc915a85fb0bf417d9164860b270c182921f06124562183c307188e0bf4180922686af0d5c82a4a03a61a280c9d044bf84b612fa183cc47060e485a501c6f10de64ea21c2ca93070927b617f82f9060246aa4f5ccb726b90fbe1f7945c93a3449c06d90968eaf50e4a5f82a8812f059404b46b78b521d5c35b465f8fb6122c32f842a931f1a6c085898292b3256426f84c52389203e24684ad101d260e06588e191c21f6a449c893007601048744893a2be00f486d43dd91260f72266c959273613348e34959a3964e7c26393a6849347549da84cd275505b64ce8551049205b235ac6b509e248e42de9236820b13f427d810492574c8c5c7922a922b032c2474905879e0b62481c56f08e523b60b681a891b700bc0658c8480e300dc03848b981b61f3224bc0792fc6125a449c1810306436a433d16322c920de41b8a6e90af35242ad8d40906f29fc2ad8a78905334a43a6cafd0ac23522069ca7b0e9a034c097481d912610ea0a3c231153216a40a38914901f122c24480cf2e611fa627c84b48fcf13e4a5f47df8462092c54c8ce314f51ef65f987bd19891f5660a86a514f91206240843a852b57e414a40cb8196240a3bfc065091d067e56c851515a106560cf819503cd152e1d6854a8e77292c53a83a7141d1c7e04b88888e274d749ce84c927511c4634c95768d6b13c42e285c126e11a5652f8ced092633222a5d22f2df64c92272ca97285d0e8e27283a30a9515e613283ee8967517427282650965155666a8acf0abe3332282c69729190fc69d9850486970d2c1f8454ba46648e2282d365098a4dc2272d25f24a648d2259d3b926da13249d741c383864d021f7d741213a1314850434b87de12cc26d834a89670fbc556936a87e332841f8936f097a4ec2204d39b274e13249ad440582d215421f9caff0ab62be21ded5cd07790f5e0d9947b1bc90ef61268c5106f6107a1d1c4db0986495a1cbd2ab25a24d343ef9356870f00fc874438395f6284c2498ae286eb55c49e68dc4869713149b04343931e318c928830922bd0abe7f8826721dd09ee46c9490841b16742d385a91bca33f20d5c26104ce4972008c397075e31fa000c0110cf6023429785310002536c6d841a5ae4e52cc8e884c92369031e3b980a501be1022000c011011a14bc298800116b9001e1d88932800319ec82a8011014a037c1de880f1b5e522400a80c7000207c4abd8e7313d90006008867b014a037c3b990550baa001c06380110cf6023482a852f00020c740d5854a818f19ec82a85d500221dcc05280df12663a44003c64113d5000605280110cf602342978531018e00043b980df0cca2d7482a94db1b5e175432089eb000e31bc48396ac818f19ec0d280c68353006c2ab41a586ea0042000c67b00221dcc1e689330cea02342948531034a06a482a84e504f636bca448e9105c60c3c00b800083530044052808d0a62069433d86650e3e28720d2c67b018f0044bb0880f16b901ae33b83f280cf29dc38980e08023031c33d8665034a04a409095df0d7e415400889e700ce083415794a311a61dec011869480cf4bec98f92731ade487a008c1a5011a01ac00880c703e2049c094867b014a037c3218641163a10ec47583cd0b6220a40d18067068611ca008c0c703e219ec0d281292bbe023482a806b014a037c332843b0352064c0d1801108e627a448b8343812223620d4c67b018e069409495df20aa19945588504834b031c0f8949d2922029406f806b027327040d6406b818e19ec0d4806b0252069caef81a50d7e41540468c57068624ac10c82b280d706a406381f127ee04e4ba7867b087654540639491027656e40f8897d27ee15ac238846713ae5b7403585a912b255ec1a54139818e56e40f8949d12fa215c0aa8b25018e06a41c181550d7e5454a4881392b7207c4a4e897d10ae)))) (q (q (ReplayFast.packedGroup 6 0x306057802b03f2039cb7980c10186249413d40af805607e40578129024e04840ff81858e1a06120ffc1f92de625fca608aca815f00ac4be80ae830b0f5c362872282b7335c154402b8056023207dd2d9261e0b945ed40e3992a0d4462940ad8b3a225a053c427084a004cbbb408b95122b643018ad680ab464497884cb261500beb469649174500ae0fc802b01c600bcaeb857b1b1a27a40458d1104fa02b402a8a670686029c6de8a78815b15ec015802f2bae038c0fc8d8d13d2535c05297a113ea0ddc3d98324814f535c1924055abae1bf4381847b06fa18f2017c0a500aa14b4297862300aa14bc29685230056038c04c851303f20294056804702960ad407d89e91b1a021c0ad818508de36bc2348471154a1ecc2d185892b0a523401787650e8e0acc47b96e52cf6090c05383091615061615a81f9142e0acc3be896d03fe06820a3c4c5273902b602a852d124a32e401540a799222b3c2aa8dfa80ab00ac07181f9014a01542e480a7008e052c15a80fb010e23eca1d85310c3d029e02a802b014a32e405385310509029e0fc80a5014e02b465c8ee70b5a187a08fc4352f19015601594d7005611bc07181f9014a035415a81470a62149c0c283dd05560f941ab874708e22a943d9854b014e02b42348a072cf61ad414d811f11920b8c02a89fd07de2daa1eec185028e149c29882b5005611bc07181f9014a0acc2348471146241546db8753154a1ecc503967b11922c445b589cd038506160a38527056a00ac23780e303f2029406a818505560d5c2bd804702960a6c18f808705c611c435a811f154a2dac02a8a0707b915ee015854b814a168c65c4185828e149c29882b5005611bc07181f9014a035415989ab0a960f0c14986b5008e052c07d846905c600840438471146200bc82a805516d62a94500975f10ce27f484f4147828e15ec49981848af7051c3a780a50a6606141558f7b16ba41542bd824d2d0600420c2c6cb16b9051e15a802b01c61eec4f4815b03f2052c0438469021e1d3c04c831f0622051c29488f913ba45bc3ed81850556047c3bb876308865b920c2c3890309051e3a787bb06220ad401580e313d2056c0fc80fb013214cca0988e305560f8c0a38db091c70e240878185814a06123ddc74f005607e4052970714ee0ca41098cb88e9f0ad401580e303f202946c693f72e0e29dc4f183c305fa30822a5c43b03f24fdc0a7813b05664f345d544b797c615845504147895a17c42218147096d061664a8ad503da06143dd88192a2253c46a34385a6424ccc84892750d524ba2062c5d7112d00ae015852d0a5e029431181f9005614b4b7995010a5e039c06294ad286a519c05282b31b5e515c1c48f7b03fe02d482a89a0805700aca1a80a5046b05643a74201831a0e120acc5c90dfe1c1c652402b83f2039c06280c10fc607e407380c501860304b7994ad02b250d4a3380a5056608d408f82c10ba6013c015854b04010b067bd96dc80575bcca568daf20aa149c0fc80e70186030423185d308d6013c2a583410055047e16088e2805707e407380c12de652b4061854b28ce144c052812f27a615440158b6b16e62a3459e8b79168e157408f402b9ef600aa11ad6f3295a36bca1a9467014a2d7411a9054840307e462882010b4e234253cc371077d29de2e88a6f856a1c0c37e8ca4835706ac62449ab8ba226ac69a83bf1ef6168ca4e8a4386262a1a4fed65d2b1e48d21eec3a32b1e0fba1a1c0930ffa0ddc4fe42a585860f741a18a94846708cc15249e3a93a0f340fc82ab18a236c24c2c0392b1a01ca466c0392c2d0a964f182a4802323340088adb07322ae2466c8cd179d16ae4c285aa947f0c0c76b4a17aa120aa46e296e293f31d443a38cb4821b077408680ca80df155c03782d68a93152421645f38be610b21cdcaa117c60e6c5d8449781b6125a4f8c5bf07f5219e6f98abd0746523443349e397522aa24efc41507a5263687491470616436a482c9051319276e15a8ca488a30ad422842b1856a0ac20a8c151246126ce3638220922b004c00f8914935b305435184128daf26b458e426b84d62e0a03dc6d700f526c612685f128b2278a4d6c3e719f925de47a86fa92bf40648d4826522b5256e5e8832c9253097492749119afa244485f8263207524461338261249d06ae0d590cd04c64102473c95f0825203633d89b28f4f46a48ad91752032435c2e088b88ec31e64768475d900e0d7a368ccf914e6124c6964455986631142ad8c3c87934ddc85e924d08aa4e921c9c42f156d0c163b483c882d70974182402b805605aa0b2c4b502c90e2e1c9838a8cdf033c599464b815253f2324c3b32a9d18ee3ba86d0854f18ec153454b842626c21e8c21113f101361e8804c82c7083c0b1401b80362032285c5750cdd141e0f587a6896f1d4425b43f3ab721d820f1c55f03c50f9e10989de87af011c4ad43c9892655721d5c3c913590ea64ed850a85370f3451f42198eba141a0b2c109148503360b28469056e123415a846f08e23dec3a780cd017a5b72066c0df138202a4b6e80cd293105960b285d308d610bc21a840708c60af40fd94892d8a1224293852d01be2a94a778f8f2cf6239c10c83a905350866b7683d723f608621d4c9ed08260e0c1f3871e85370a6c2bd8d7d075220a44f2818307e62bb214dc8c90535) (ReplayFast.packedGroup 6 0x1f443d1882d17ea46dc2318731a386028406d9028848309642e080630482229a391d4d721bd0cae31b850e80ef00dc8e5917104be178c2e0821500b21c8c86f80db13765bfc19580750cca45f414687930c7246ac3fb823f05265a1c03b4723a2e21acc23791b68d6700dc12f85c10d650ce619c919b0e3b0b9c03846ff96724942072c0db01c919ce95e9155051249820d6c1d7039e06b230dd59912111046a0983e7029105ee9f993f100b611dc0bd84108a9754246e29775142d13963bd82ad09c9121615a848504e60232242c129044d117e1e78f0f15621d2c2a543cf857a0acc32c82a8838b07145f143998b2e16441338d6a871717247bd81590c350b663af874b0eb219cc6654247871622ac1238399074a3022153c53102a901ae035808c818f00ac15c409189120a9c245406b83e200ac06f809105b219844e0894f018e037c03582bc818f024401580df03e20b6433089c1129e0f3cabd80c7057901ae37f806a85b325f4048c167079e048409389e90192117c2988529024e059c1e789e90242032401580df0196024409481f12aee269c3a382d914ce1c7405a445f829607c404787e28123068c0d39783012218fc242845f0b06167c44b471d9f42530a386c0250fc605920ecc1d503b227ba380d3a5217a49344b1935a8df3422c17a906a8d974ba499986ef266918be01e82891d5118ae133965c890f1a0c77144658ede0d7437c4225851a00f423b808111521e743d193f30fa211242c7822484a75424ab88252828b175c797411f89a6060408c407380e60ada03bc5c100e20adc06a970f05ce34e4039c6391b0101c6039920d00e24b8c0a2926704b2178c83b85c100ee24e43c9879b0fee226ca908609069e4b22038c11f00e24b52176c0db2f8d047e0a2926720ee0164039920d04ae00dc96d811f25a60bb4317807485db047c969907725b601cc9068037028a499c06d911125922b7c3c993f1114e119496b411fa0ee0514933805900e65f349064071828a499c83b805900e6483412b811f00e21734218889680e341dc0a2926700e6483412b805900e2047ebe592d280e301c423592e080e3461c23192d7028a499c02c8073241a095c176804125b6134c96f811f2222036c040817f013e1e7c3c1807085db461c24386cb20ee0bb496984310b9a4b5c3158f2f222118ae2e6814524ce0164039920d04ae4b6c06d862b05124a4433d8f8e8d9741dc176846325a50bb60a2926700e60bb4906462b808238a40504487890e4b4c31592d520ee4b6c0a2926700c6461c38e862f8f264fc4453846325ad18ae0a2926700e6483412b9076890f01cc90691870082051493385c7080220bc3e992c904aa3a2a0a9c05b2f8105160a992e30bda05141508ef9011a2474496867b1299054e0a28299252201cc906907704ca1c0404692c902a60a248888471090e461c19482ff0d9605d41e19585165d121e77c81a304e705342434153a0ee051414c9291052601cc90686ab0f921f7445292d70f964f943e88799259209942e08efb1dee11a4888815304e61654317862b0c12181c3b686e71c5a1892380c073241a4b3c19291fb050e2c1231ec5c104ca221c35543738b82099402d8308828b41dc0a292e300e6483425692d506e61aac46087cb01aa1c021b9c2b30c7a4444039920d1df20a34144870d259e4a441b8837307c20f8c0f94701a7ca1c02386c073241a0a24a9c92908e0305149718073241a09942e084ad25aa272c15b463d8c7a1b3601585b505651b2e039920d008217041328edf1e621d843e84671805604844f0463da59205149718073241a41dc2e08ef9095a0acc04692d507c2016c75991870346121e015894887ef00ac15b41458bda093433d891d129a05141594153810201fc0a992d68413029450c407380e6536a0a9c967252104465d9800080e701cca6b911080e70b8c31e929107ee0a2c967882320ee00ecada807f04122ecc96983e90ce24b8423392db01b6054c24384d725be1b2c03987930f2e1e043d08111013d1b2e02d805925aa499c27c884682a7054c4c2467182fe137408c8701105620421fbc3f70c7a4a442ea948920ee00c4015807f0c8a189c15b829304e64b6c3f080db1cb10fde05292c90cf641dc97183f704ce286231ec5d504fa2ecc30cc0011f1d0fde06d92da8483178c41c93f10f221f4c448824104460d3c1fb4589819619c22bdc4890fb610bca8b40fb81f64cc22aac05904ae0c221c6c4ff0719152e4b482b686ef0ddc200453d807a57fc1a144fd8b8a0c04638822283171dcc30c83dc81af06fc06b818a82e70ec40b944ef85124a72096c12d00a5056e0eb816702b513364c88a48897300ac15e44a5953a2a84226c52d01190f7638586cd0d9e1d12136c82104d90e76502839c86fb00fc277954686ef2b2458343578ed61cc2135c26b16d50d4618893d8868700f495f4309806e39ea140c21111160a0c14080c9126d0c1652e809d15b10bde316853d094a4f84226429b85ee5912142c29904fa5052129cd650efe094a13dccbf0926294a086c1d7021907fe0f5830483f33dec7c78200826304c491f41858852147c21640e792b21332061c4fd140d0306af68bbe815f12e421640ab8bc60902015c2b5005602bc0558129018502ae057802b03f2030405580c302420612061c925193d)) (q (ReplayFast.packedGroup 6 0x25b4a9f8c7480bf5d9c02f82d5159e56142b380b719aa22a4668405f816e5d9c02f8aef158a124c0f78acf15ba20ec7d2855915d62bcc38b8ac513aa54d202fc0b700be32cc69787710926335467d883b1f4a156469280d782be25c45ec405f80be035ca888cae81af02dc02f951101ae36445dc40d780be02dc09b849303923e94a888caa80bf02dc0f5805f0056037cbb081fd0006206c40f88171032218c40087bf111e03cc09b8493039255c47d2848d0cc6102c6668cab1a46114c41d852d2f2624541e283a70ab2346406b86c7126230c424c87eb18b60d4c09a83370f1a13dc3448df101ee057442c41c9805633cc13d81898ace20ea09bcd210ace20ec66840f39032223c40f88152ec200ac0af855f2a0a110424686d10ece03cc65783a729b903ce2af81eb0926229c64e40b7aece00ac5078a75026e29b40c482d514961cec05b80f2831300ac52940f3805629d40798a0e826f00ac53885671f4a20ec13d40f38056221a05bc55f0e2e2064447835680bf5d9c015805f141e29d4538888b08ea09ec16a883b14961cec2ac856703da5124536405faec25d9c00188ab05aa20eca2a85590ace1d94079805f15e22bbc5628aa715e62bac24981ef0c9e1c5c56e846d15d21b1c54587c306ba351202fc0f328aa1d243b29761000607ac02f8cb31a5e2fec6988d25092602dca7883df07220ee41a9829718c102de67d846d1a3a1b1c0af89710c9e02dc0f5881f102e20540e494370f86514c38d88430a7e2dc4275860308c9017e0f580f328aa1d1c3a487652ec2000c02f8d2119562fdc69184932a2202dc3278cf31036205c40c846d100250dc4478d1928a61b1c13489312b5630c4641829718b60d4c09a83370f1a0afcb64405f83d603cc02f88a7195d03ce1e283cb17d9017e24981eb28aa1d243b297610006017c4538bec80bf1c5c0af81eb016e193c02f839107720e9c14b8c9d189a11b41d58ca880bf07ac02f94491961017e32780b70e2e057c0f5852d03fa017c3dc8817031254440878c9d08da1fac65483ab1899017e32780b70e2e50dc439878d0f86514c45d95050a821b1c3648e8300be03cc41f813691575d9c0158cd5159e334413d8fa5115333346c88bc2914f0e9ca24488b8056298453a8fa514da1c5c4458a6b08da294a445c02b14e228dc32783cb14ea5d8453987672ece283c00186c70f86205c52982d5110f54445254791951e0274589408b9776022c04e826f0f220c12433c8df11f1217e3e0885e890f1f3c4468486909f225c2d095ae909316fc5fa482d8d1e56ba411c4f92c392046ac383ff0b7e48723f0c31106d91eee37782671ce91ed6292843c8917032c245479f830224623cec25f1721093e3da81148477093c11d84df098e4eb23c9d12d02fa4c823c8c60314b5039686b91a9234603948b4475d886a140a2fcc0db2345115e13589b487af2d8c5a18b55126a2a2218ad6cf06290d0e02d834287270cbc3ae4027804e115a139c2b507ad07660eb81d8841f0ad4139419d80722b7a0c8c5cd072502ce31c94c8808f011c059819d056a06420b6c20f02d90f364778c8c862b0f3418a45ad8c8617e222bc01d08ad084e109898e85a70ad4685420d8b5a0832080c5eb02010a3e169828e8f07013c9e9477f984e28e45558b9b149a307a3b1cfa516b51d863b6876919dd1d7e26290228e9f5e84ba940af89f202ba277c4ef243905ce1db8172896f12dc5ea47319b4e450a391cce70ede3252355c6ab249e16fc91846ab8b82171c9ae469394720274555465f86de0cb219cc413182a156c41b8d05092634fa127c23b0491063e194818f2bc101de2df833880e701dc391824f1c5601cc8ec862b846a0232039d19b00e646dc81485bf2396036c315407780e646dc8e591650b8e40a48cd82612b0e37cc41282e305fa0b9c9f9807100ee437c06d82ed0f9a45c48be85118532264a03bc47123ae11a48e1807729e60dac8be897b2dde474a03bd7a1258645f44bd91d280e701cc03b82f1886a023203bc07323960554281916500ee00ac8148e2b233625f4a4e978b0096437c06d851103fa5d84291897905e246fc02d83431352470c23095848a23472c039824f02aa5e2c009802b0b9a569c424852908c6197a03bc073205217341278257124245c2039d02900e6118c8e14073a3b22ecc8b280730d561f443d1846f21be110439891ca80e747645d9916500ee11bc86f824f051245f414c80728687020401980db02f6595219cd64b00161a4a127d029049e19ec8ec82672335093e33d91d92052093c86f866529ae459401b80770b821fd48be83430a22181c44d87d30d563b7c14391ab067211bc21d433985c619ec8ec902929ae459403b8e2b0bee01b425693cd109e0ab419c8d5e8a2319ec8ec902929ae459403b867d0cea17742f091bf095a4f34237864308d2104440e43439bee46dc4df85e108d223f48df424f849e459433d91d90cca0d0c8b885e3137a2ecc8db4343a052472c06d867b23b2093c8b280a50cca0a142888a191766536c8be91b708760b8c14585bf17ea26f4b2593cd235620942cb800d065e3584411424f8cf64764814866500ee472c06d8d63049e46fa184c2610611093e127834323b1093e715867b129a4ff4127892d01190d0e3a7834304c6466a3a7c28900fa45f21a1c5c10686) (q (ReplayFast.packedGroup 6 0x1cdc1bf803308d61ccc30886f50a3212ec0ba872f0a3b21f49f9873a8a3309942ba82e310f21bdc3e886f310de147225dc5750f061d6c2a18853097614623afd4470de91d0e27987430f091d6e02781c70ae615d43c182ef025e150c0dc80e92fa51d0e3a0874306291cbe0e385730aca12ec33cd5bf0a851846a2381c68a131a2407b89a286571cd416cc1a3041d0966217884e838f14240e3832b0e5e1e142e185b3007e3c3442585a50a8618dc233873304b21cdc2e4891b05b2293c3088679079216e2397c32b038e1cbc21a842f0b661cdc27995fb0e8720d441f873b88c622842d2472f838e14242ba85b306fe118c23585a50e66228426897d7108114861e48505292e13ec2a38228865714843c2832b0e5e14242e18f0c8e5f071c2d945e38aee15d441e93f310662094700840e86570cac2d245a790da146a290c32b038e14242e985b30b4a148423587328a4315cc45088411106225c3ca84df2fa90cae0e385090b660cac231878486570cac39b825908ce1cca12cc03f0ae61f9426d8521105e20ac39487d311061cd42b2817f0f2a56d412c86f48a4315cc3f284db2ea1100e2e19591115e209c2cb93e687bf0c543a041cb8a421dd449d41c7838e142423483df08e2072c39985a509b638dc9f9882512d6100c37a84850f290f7e237878484b31ffc37b41c78a125514015809900061d0c2bb85730376071c39e825908d212341ef8a65283a341a12cc66508de1e1433d87f50b861cdc39794d70bc61bd402282590e761bda1efd7a108e253ca18ac5770aea5eba13fc27f062a0f7c2d385af027a35420bdc08102f51bee23b86fa8e771bbcae987fe8e7314fc272471b8e92513a385cbf107ee54545fc46fb9d4a016c3eb4249a31a46441a1918e8477092411d974500e51b8e14488a48d271a4c37142f397de1bec03982f300e11bee17a89408dc728e46078c230f5a3062364d45b00e61d7c81242498476092403984c523991b0e76f80370f0d1af64f286bd0d861bbc7a092968d8749441448f4125691af692782891e824aca12ad75b0d7a095413192848d7b24a48f142b5856a23a20acc2b502b108d615a823487170ad41c5408f856a023a1c6c2b507191ae615a8be6873b0ad41ce4617856a185a061c2b50185152615a8548816b0ad405a46b3856a26c2082c2b50209141615a8504832b0ad40ca40d3856a034a1e6c2b507991aa615a8922827f0ad409f4439856a10e20d0c2b503411a5e15a8c8c84f30ad413c4633856a1ff2315c2b513f1065e15a81968c2b0ad43ad45f9856a32d2280c2b50a0117be15a86bc8bd30ad46284585856a271229fc2b512c9058e15a816289ef0ad44a544eb856a245a23dc2b50bdd119615a8860882f0ad423d43fd856a251a1f9c2b512590f7e15a873887970ad44784087856a021a1e4c2b50d2d0f1615a88d487730ad42f443ab856a1b0a1c8c2b507f908a615a822883cf0ad40f3438f856a282a1abc7790ace53fa1a9c2b516050cde5298bc3013a2b3a177c31927b10b3e6f983ff24ba4104b0891e6858f0c6c1f242bf860201ca0ecc1d9179507ce5d7809d1571076604e8ad6839307248b781d90e1107260f98933039107ce0ec86d303e60ad43bb8b9903b2143c4a58c6683e70bbc03583ba83b30ad4533916f0da607640fd89332afa0c4c1888c6707e60ab411a41d9856a1b4cb2f916f0056037c25c877303b20c5c0f941d994ce076412282b283b307648b784b914ce0afc19687730056037cb2f86b911860f9a15fc2b50da612e43b9916f052e597c01580df1dea07ce38586330c2907668b7831303931b4c01582bd0cf61bea060c38f0181054e98793a707921bbc9d2413783fa4fda09ac41711c1039652183be812355c431f80908087406407290d708de467407290d701e6535c4af91a90b7e010cb2e40e581e646a40c680e522b6175409a919d0b7e468c06d8bf5104a20bc3f993f30f365224a6d8013002a462404682e304ce1aa4b25815322d2002c006919f1e2a16149e685f722ea05d419781370c6e16e434082cf058e460209bc5f72342203cafc87e7030a14d42b78c64826b03945d9915a81cb03cc8d48265042a02648d187a7026e01cc8d180f3235204d42e9826508c646841a1919f1f1e03cc01980990cca01f40724137a346036c07991a9026a174c13285c1042a00cc04c87a7026e467c1a18463234104de07991a9026e45a44dd86651f1d04de31c818d1e2a17dc45e80930b722a4c371413581e646a413285c1042a02648ce91a301b60bb4b2591690f4e016c03e919e81e70ad433d862a81af0a84a894043a2b6010c06b91688087406402185f921ad010e80c915b2b0e09942fd882727ca20949f985c700860fe43fa917501e626fcb1385dd233e01b42388469234e46844bd8e83234a11d43f3843f085103ce8ba846923423a0c24991a281af1acc80c40b7856a0a6464782b307c20f8c0ec81f280bf00ac0fe976100be54ec2ac8567016e03cc09a8cb31a6229d4692876f01ad04d60fe805f2a76159ca8a8ccd01e602dc0fe805f2a761564a8a97670056275409a8c9103d6512209ac7171ae2292a079c05f2a2a5d9c56740b780be5454bb38acf00be0ab40fe953b0ace1564a8a9761005633545f88a5319a633345e181eb0ece057c1d7809d2f52078c3dc89e71016) (ReplayFast.packedGroup 6 0x2fe06d90d508e2465c132844100e60214318845d231a11bc05f918b10ea12344f8852b104a124c9f98d6f130225ec8b391950fce464a22ecd5508ee1fc441a40bf8c620214238919700e61714237918b10ea27c4295870b104a209c24993f327ca35bc303860b2bf2177c3748539017d0bee10a808704ca110403985c505fa0bcc17d8475091a264c8b980850c6222e429590d5081f11bc8c542fb842a021c01b82650df6463403985c505fa0bcc171840f21aa1f348b9836b1ce60bec01283cb05be19f4552440f842a0bf4179840f08870dacbd0440f842a11c48cb85fb010e45cc237918b10ea27c4be3882522ce4fccb4a94bf12f610fc27c9192849b09342f48c350885058e01f8039008a3fc2043c163010e11e20b1d0312896403a036c5f700da058a200c42f011909164b98244873b2f0c04e8a5286e32a145828a1b16622cd46c88b2c843312342a58095073a51e41b8821887bf4aec8a9828924bd0836094864904190c2e37680410616265473f87cf0b2e22347f443dd898a3aea1e6d793056d04fe09f8532874b53e40f89706857f010415f4391a9fe14ca1bfc3cd0d2e0ff43d784fb10090afe4ca87d128ca1f24428830b0ad212542af940e846708ccabb8246810f0bfc15f40478296053404380df041e011c03288d886fb020429e95f70b1e5892195c31900010c8634883130d810c6620f942e862b00ac22f42bb9a120aea15cc0df0571008614980210cb90bee14e96ce8573230c15c42f582960232001c00328550a060018624848b000c3e241c980061f1a047c1f1011e0a020e3c53f04a106ee98e921b05ea4b120dcc9dd0c29038e6748a5915aa32545e4876b121a06fc4b8408399d22b542b08cce80d319ec05280df00d219044064069814a020c156846f00020724125806500d202f40cb8ab0810706e43a2846f136e000412281b90e8a11bc00085f70876020c2978b5c8107020c23781b90e8a00042fb843b29ae37b42389761199e071c07181ba838f04a410741bb835612a426e89f72332099480b41b981061bf40c1c68d08c903f61d28c94810719ec025c77307b9002e2948426800b172c1e285b8800715f41bf8003001610cc07e81c6800700142798741037615f4041837f0dea1cdc37b804b0f0a000c0c185430372130c3ca896305f20caa0c1c57d06fe012c3c281c7105a208c3ca80e909ba1ec2001c7370e8215f41bf804b0f0a06ec37a86f7000624440e381830a8613e441684b50b5637ca0c1c1b90f2a060c17389af1c621422172c2ff01e2131cae2404b8106071c025842f2a6d07062df82fb09ba1e7a0ddc1c71c66020a0dcc4cb2fb222da062c02b008d002e2798005800a031404185770ae615d423884690f0a0dfc39985a5099e002c2c7858d088a4fac206400b8aee15cc2ba86690bc6103c0058446800b071c2e88741038e00142a181b9018a1e1418a88390f3600e43c782670ded06e6af38736800b00143c280c588de020a002c0050986132c0dc80c50a1106e63ca81838106071c0dc87330632572a002c005104a4fc41ef40058ae615d406284a3094200142c88400818b214c41983de80d73bd418c82ef00d61afa041c1c708ba1e540c180c50b6615cc2ba8a11037206ec39a83210a8603dc17284a310b61f4c04185750642150c2b982e5038e11743ca8183142206e407b84a310a621a442d87d303761cd406286e10382146c1bf432188ba060c0dd818d038e17443ca868f2b7a147474d854707221cda172c45d030606ec39a81c70f2a28440dc80c50b6615cc2ba80f70d1212f4253837f10b61f4c0e080838d7e0c8437b86f5051a020a0e0c1c70e0a1cdc37b82e51c3e1d7a0ddc1c70f2a1a7c39f81c103761cf42ba8389098212ac0d38b8b2ec234f457b968f1a35060e22e8795018a071c2b9857506fa060c39a831f2b6a130437a854312d6209442884a10d0237b20c1c37d0e66031422e87950b66071c2b981830aca220c415896b0ebd130634784c086fb1ccc22e8795018a071c26185430d1e0df4260c31f1bd90df639a87330b66060c06284c30a86133c1bf845d0f2a071c34795af09e61d7c06285b30aee15d42e3828d2b0e0df4412800b1b4111760e385190a861a3c06285b30aea117439b84c108ce3bfc2d286e10e0a22841bf884109ae169a260c45d0e6e071c2e885190a8616cc399817f09823a6a22ec0c50b6615cc2df851d0e6613740bf845d2be9147606285bf0b66119c78685a48a3316cc06284cb1fba215441f88810ae622842d284672faa1cca260c1c70ae615d4370870506fe134c2b2851b10d221fa25dcb0f2c590e4646f839088db18ac230d6c5082e1eca127c4171dfd050e1dc8620818b03142d987850f2a050c235873302fe071c2eb85770ae615d4127840708c22b8c4858af915ee113c20e8c2c88c31ccc0e385d70aee15d4bc78e9b0a86131c56e846d15d1093e2bb8573159a2b547d28ad28287093c0e385d70aee15cc2ba856308c215ac2b6840713e634146998e610b12050c4ef424f89760b8c0ba85b30f2a00ec0e381b3062606e4077873b049e211225dc1750b661e5425d837f09821ccc28e81c70ae6159426386788983071c2b184610ad610bcadf856d0aee15cc2ba8d051a7634ca25dc795038e13046cc8542818b16cc0e387430f0a0314218842f0e82))))) (q (q (q (ReplayFast.packedGroup 6 0x118c0c9c48d07ed062e2b08c44830f17544ed4137a8ae080c3be82192ae1049ea2b8127055a56d409b41699a864f7a09bcbb3000204dc0cc4127aece05a41ab827128ae080c09383b104f213920b4d457011a14b415681690762061c57a812b02460c44a9394a30db6360c467940d161a0f5c58d4187a8ae05a41d882ad0efa0d5cac286b308d600020b4c08d0a5a049c0008cf115ea14bc1558b2715122cec1a7805902262d5a093d45704060ab43be824d15ea04f453d9731068a0c62090c06d2add04262b1818681932d746108217179102d60f78a58811f090c469406d8212023c0368121024e0bd40f8819303ce032401581292bbe5d9c15b82b30a1e13dc1d982df016a528c0008cf1031641541ca40b58326068c0d3812903e21f7c10680b48213023c0368121024e0bd40f8819303ce03240158641056d023e17a8121024e18e4047406d85ea048409381f10056037c139845f2f02042415982bd0192235c2bb81e7032a007403681690b05117e26b845f05ea048409381292ece07c415980c903ce19840ca8169011a14c42bf427385ea0484093812903e209ca22fc2f50242049c09481f108be09ce13980c90d99117e22f82f50252577c090812703e200ac06f84d705660af406488d70aee1984121808d0a6223ac1238d6c89af04a40158933156213dc066808c88bf1624084c93305ea0484093976703e200ac06f808d09ae2ac41f285330192235c552874908be161400e810900da54f22c4c2b3024e5e0417a8129024207c401580df0192235c0f38273032a00740b4845f00da160eab885828aff091c35f802f038a4d022bec5bd1d8115de32c896886970d2c678823a85d71bbc92840ab85d602aa15fc4c5057d011e01580468aeb04a415344bb8cf612ea060cd37018115ce2de87ba871b1d441c6456d85321ae20e6c5b70399009e00a80268187077406145698056037a1bbc3f906ed0e3eb2c8550871b1d241c642f78d0e0bda082c105071d07362d086b681870734061434185960d022afc3c3077e0dbc19441a58e5606941318c408677241419d83e885bf0f8c3f6802307960b7c33a85a12d890fd6175830322ad0ba6039807105d20bca0c1c68b0305002e00583f48a8f098c74387a8849f2a94315824e8a73029406f841712ed097e4a1825f0a7243c2155cb61162a2e042af877d0a8e2c7c1568b85055628a45c494f9152256146c885688a8f151c5c0941b2a2a2e122b4c56716f9157e25c8b812aca2a442af8b6e8ac7217c271455f814a28a42af83570b162df45c4852302be2ddca62887b0f825ea458a455f8aba2e041ab8b7c8a8f00ac51444f38d4613ca2a1d66d2a2114fe0fd97068883244422097128a3f147c0e942a583660a92204c4090e0114f63ba8950885716a4215453985d6438a1a2c751180e0d1418886a8800b19dc002438784be077a022c387008a00f4896452b8d9e183c32a4387870e48c20b1c1631c7640d401990e68a3b5d8426344518bc2302a0ddc4510375146e66a8c91159e353c666451980562c82284c1ef09e510a62148525085913ce3b5886b1a2900be0178b9c895b12b42f8848e89af00ac2da44cf959e0e76015839c8917122424580ff0d39131e01595a68987256c35f4487890e2652055c7f30fee0cc412e8ec5001a02aa0cec19d2c650c4e189962080d7013c035445986021bbcb3b42818c5a0a02147c4f9036a5864b5895e1084a0c3c22c828e833b20bc3cd819c887317ac21c44c18dde100a25ecdbb1255129e01580cc894719ecb8f445184be3402221d57107ed11062e68720887310ccb2b440f8df240c21dcc61f28b20ee21f9d4212921050e1f9814282130424b5343e984520dbc1e542eda16e11dc856425f86021c7212bc9cd2c75092621c83c91b1507160e28bd482f719ec11a40958a52522a02cc059232101deb118ea480b3016486a8077081d016680b80952332036c03b918b05e219ec5d991590b9a24848b3805904ae5f043cb87a10c5e129a04ac07723160254231918e812b01dc8c58bb322b2099406d8441049200ac2008a1c80ef128c332809502f6463c03b89d922e505ee2ea80bf8c6e191203bc0bf21aa01fc1fc80772312128c0799199202e16fc04a844300e6536c187917f0d0a082ca448013011a22b441293f307d218c40bd84490f6e463423a85dd0bfe17f40c28429085a14945c040bfa9ae025203bc0f3233216fc80b88ad105e1e9404a8db501b601dc12f9167050a2c8c8b940778b7e01dcb2d828b22ce0a148b940958946199480b80f32332456404a90d52b0e20943fb80bf22e609946f982e31a6a11c422840bfa02e55143fa829310ca459a04ad01701e6466413284a30cca12f41768df322e6459c78a80951d1a02fc8c744a79f1e45ca251c4a721aa13048b987f522ce18e4251850f2331130625390d5098245640228471202e03cc8cc881104ca20944138df327ca182c37082fb08a3114417944c1894e535c86a44bd80fe171c144857e894f129c0799198894f16fc80b80db1aed128e80b8db50f3912560158c6c88f30b8c27b4451a32e4fcc234918f2bf225ec29a96ef2325110e8c5844322e602dc0008e8c88873a448ac82650b8e023417d87030dfa17e403491911172435217dc7b30cea114205fc215010e0bf417982fb01b6435405f844322e5) (ReplayFast.packedGroup 6 0x4294006828d051211dc849906313260a4c14c823e822f42cc80f82bf215d018e23780932776021c00c85c504461f44004846b08c6018c859901f02fe3f8c4cd906f05125bbc83094f30c7222f44ae4063a776021c2e282230f924fcc3fb8081022e063c0d7806300b240848088477044a3ed42f28e8300860a4c1989013132640520d7d3f30fee421c85e905308ee179422383310a6a5bbc83a418fa15240740bf821d1fc60a34144906d211a417c1b5895c822f02042e28087022e42a480e817f043a3f8c146828920da4234288905e822f020424e93bb010e171411187cf111a1f44a3287c927e6045c8438d93204a42f407684770892111c2cc86290c5a150435888150dca1bac0e44117a776021c2e282230f924fcc031902108ee08947418043016e404a06bcd85204d018e04093bb010e171411187d1110a05fc10e8fe300c65bbc29a856480c7021c194907106b211dc0488c28803311bc04993bb010e002423584630ba640e48079045208202040bf811d09be40f408b9043086a5e2c00980170032300481b80630bda52c438380d706fd018e81c83ed2056081c0318de701de40bcb7794f312b9045e2359041201e137c2319039207616f481886ef02a640dc2f08117112a18220a9c42f16ad045e2f08477022e06ba049c00908d6118c2e993fb112e10bc0499031208640dc81d9039208a410437785bd0bc2020423b860911224fc49f9840d088e139c29a85372c3640f2049c5d3112e10bc9fd800908d6118c01e809320fa4224843907f21021784040847702a621e43e493f127e6103422384e70a6a14dcb0d908282a7013c171812f081d024e004803d0ba6225c21793fb009e11ac231815321a242b486090b70482415c04988450fa621e4171812f0835024e23190b70ba6225c21790c105da3a0c8348f150166024c5954153807a171418082230f921f3c9f9888d02a642ac85490a30dde020473f85950b2e112c6c2855b0d59054e01e83010b8a088c3e493f327e2116485a90cd217e020423b8449088e165429a8537081a4314273961a8013118c23785d3200640347f88ff9200217140a993fb112e402c21786ef1ffe11dc004845882a711bc7fc8ff108d6403423193bb02a65e044e7842f093d054e237900d1fe217147fc83012776088c3e7888d0f924fcc235900906ce3fbc26f84632002400c0098407095a402c6008fff08ee3a0c7fa84450dc252c45d685ed0912054c0c78c28888b0c042e288b10d623fdc2cc96ef0a6a1112256c5c51429127e80584591ffd117e2e087550b2e1ac210bc2170c25109e31c880d1f1d0fd6472880d1a690f5e2748bd68767556c25a8324800b12ec174802b01be172caf48aa3000a18721d4c5e51b82374a084c10919590e86bb082e9199d0e566938395195e0e7e0158954872b0b54668439180da52421c3c4f522a10d9e7f79005201a0afc7f843599fee4164144902e86af3a8c4e380ef20e50d3e036846b03650d360368350869301b43c14345aada569a1a0c4f904990bd63fb82d3a6ba49ec432909a847f020422484470b2a14dc11f904e80ef020431880768597124c66142c5976e2f3ca248bc684db2b0c56d944915a507f60fe8a8884370cdc28d41fd96b62d2c5b1826f1a9d0796337861a83c707bc3b8941c800b19fc00241bda0760a3480140e38106038a0cfc48d056501961258065095906262a683be82bf11dc22341538292234c3a486d3072104f63988152809b0134547976716fd01365bf819f02be0aac5a7804d169200ac5138b6d170e1584162826d119501360c48b75033e0aac3638b6d0a2a00ac51381eb009a2cc43538b7f02be2d3c1cf83591c4901365bf8b8703122dd40cf82ab0d8e2db428a81fd02be2d3c45983a7167e24fc09e829706822dec3a885f502e201320cfd76116fd06265bf9761055600ac51381eb16fe057c5a78b8716da1a8c0cf8b7b03122d7a0cfc3a70ed60d34087896e82bf057c1c4945682bf2db4bb082ab02ea00ac5138791040607ac5c387670ac21a8c0f181e116f62d244b68b310d7e044c039856705ea4d041699152821334a41ae8b6a80235d84084878900210426bb0802b0212297c64d8cef15b61dbc0af855d12e22f3a084c2cb2ec200ac2ad81092dc2067c1d381bd14aa336c3518508837b150ca6241098e2e04245618ad915a21b1c0de83a903c904260158109298a086c43d8c9914ba20843b583a72ee50b2e291871b2ca1086ea62887710c60d9c43988bf10ba127c351893f0436138c1c483a12e12312c08782cb0bb104266498cdb03da0e9c279401180565114615851302121c5c0088a5518ee336c56881eb12da1d9c0af899718390046008815f15b21d9c35189b28023127ca3e8873117e004456c876719ed004624f947d10ee21ec3e0885d0056298c1a2896d18fa004449f434594725ea45cd41098a2600ac52f8cdd18fe2b6c24f896d03d6057c4f38c270226042404e8bce8633167c2d7863707a50bce2b081e085d314c404642a780da0a9a16dc7772f6d0abe13182aa84f32444490971284e70d2416d41c3838612f2138c5250e1d093621284270b5237a2121c5270969086633f87072941085e157826304c2402a097c0ff00da04ba106cbdf00562f2c16a82bc826b04d454d41df83be0e1cb2941f185e60ba418083f4832b)) (q (ReplayFast.packedGroup 6 0xbfc04886e104c60d7c8d780ef25e24d7401d92310f521f2c9f287d10f321f249f987dd05fe010402b85d101221b8413186ab040a3d34199809f2c5a18acb6286270c6e105c024934d26b20a4c1f680851d0657e44e482770dc602ec0b080eb1e62134c0f68244813f19943054091a5e200ec9188057264202442e8832125a20b9c9ae82630d563a6c9ab868901ee12ac8d787a90f921f443f987990bb60b241b189a502ea0efc3d982ad00910246978803b24624d74131807f93d60aaa02bc03b2462015c9af92f1050e0e2403f912d012219ec7bd847126b61ca404f8be529621bc401580cd26b1027e9af87290cf605649ac975517b1024601d923125e20be49ae8263050e087c3e7888d0f924fcc3ee805700fe44b49af846908e24d349ad8f252bf21e2c9688535012101fe01d9231050e015c9af87ef0f921f7403f946b269a1f443d1803d014101fe1b1803b2462015c9af87ef0fa21e8c03f803d050e0e2405181750182515c1cd4057807648c41438057225a027c97882f9000a4d74131821f0f921f7413a934d008a1f443d180a188ce35a49ad409f80ae44b401d9231050e01fc97882f9000a4d74131821f0fa21e8c1b1836525a23bd425791ae80af00149ae85d10712063401d9231050e426c02b94ef0c6a1a3433280010b7218f42fb934480af00ec918828725e20be4002809900ae0e249ae8263043e426c238935b0fa251941348373268a027c8d7882d08d2083c1cb95771de9015e01d9231213600dc978935d04c6087c3e593e50fa21e643e486ab040a4d6421f86f30732240449e830900f203ac0d8805703c5027e01d9231006e00149ae82630d560be41728181023e4d5c08a935901d2208a048d6ef26ad0126197833124f635949a28961213500ee015809f007656d48d7403b81e64bc404f8e9126be0c0c04882b705260af41ea8049225a00ec9ae89eb0b7a426c13382ab290e0d84633934510064f3417a4049813e0244a138049045e00ac24291af044e08ac15e85a1076e27844f5935f26ba4bc484d808d04ce06dc155809526ad027e050909b25e2027c896942726ba099c0878049011a08acaec82270b424d7c4f58327036e0aac9ab810b0129027e04f80a19b5e46ba04fc0992642043c3c9809f25560a2c48384a4813f17547c78091a9ae44b49788091000a3a44ab0944726ba426c0009321062e46bc133827d02fa4b44955836505162c244d384a481234bc433d86750cfa52249ae89eb0026426c000826703720aaa043c43b143901d608688e080c34c7c845921f0c7a4c0a02ec62b0ba21182021c2150086003402180330b8a088c3e88799010238b42e282230f964f942b9846b0ba6017444b978101ce46e4009801709f210aca45405d8dde171411187cb27ca15cc3e493f3085e1d549bb85950b2e112c2ad84fc808700cc2e282230fa2174c02c8897085e010c3cc8e2c808700cc11187d10f321e3c97e400d800600cc2e282230f9e223400686ef08bd003604080030066171411187d10f321f249f987f7040a0fb423585d3001a127400c8043238e472421a978b0cf6004c490839518024a0c8b6866b23721e047da85e51146227c099864f066203e4a1b81bf0a760a52021c0030066088c3e8879900320d0c45c8043086a5e2c0098c010a2e45da021d1bd22f601840314019a7f6096471680330f1e4de2006c0030066171411187cf111a1f2442893f3010211ac2e9801927f6225c217800d1f664e949ce93790a6e25146bc83dd0d06016c22384a101ea18b437580d908f900363e887990f9200cc1a180db27024e1c03a800d1289006600185c5003247448e28343117246ec8bc80610321006600180330b8a088c3e7888d0d061ac43708019239210d44c540198102000c01982230fa21e8c235846308de0d0c06d88b90142027c1468175008600644e7842f237900664c591bd22f601844fa80b3133e0f84280400388d6118c23780090126021c9dd8019000601742e282230fa2024407690610512035a076d3bb0b8a088c3e493f3085e03b4586828920ca05fc26f811d1fc6418c3f4905881db40948098e830c6211d46bc80632045035e859901f09be31aa048c63908de024c9dd808700320024001805d0b8a088c3e593e50f9e2234217846b08c60184b4a80630d92045c0489083209e143c0b590c481231a0c2878091023a035c02c4091a10e36148664063885e0d02030c63908c6174c4ab8f8e80bb10bc2358463219e01cc85b817f023a020410e90c7051213e48349781049a02cc00a81da8007006423780932776002423584630ba6000c84590cf215a430403982ed216e05fc1be828920d218e428790d10b82178494085468007006423780932776002423584630006017485984df203d017636480870b8a088c3e493f30fe6020402e84df215242f40d784771d06112422390650c4e14d445e96ef06c60a6c83a405d81021b2404385c504461f249f99021203a11dc7418447202614d404896ef06522ca2001c46f01264eec04380190b8a088c3e493f3001211ac2318063022e020400190252046408480e853702bd000e04083ed0b8a088c3e894650f924fcc3fb820501da063c8438d93215242f4861847701e2503c24382f708921e0402e81790dca1bac31480610005063e2e2817f023a3a8c4cd83572172) (q (ReplayFast.packedGroup 6 0x1ed428f8a7c817f4804904920323f201c437780f90bf602fc902899d0a6e0e8469140af80f2036490480fb01f22a9405790e3005647e403886ef0bf6042c08680e1064a069c1eb83f909aa132490392052b5e10ea086c02b05c647ec01781a707860b54a3b410b81f601c42fd8271291a481426483a081f701c48fc9157065207c451f84e101ef352c61940d980f201c426d91f901f21bbc2ac802b07425d9469440af805601c42de91f90dde11a423892012412136c4f8882510564fcc44680af01b248141ee897b23f63a548f540d9a40647e403886ef01f217ec05fc02b291a0f3413886d0815f482403885bd23f21bbc2fd9157065207c451f83dd04e2277461b920480f303e403c90e3240611bc8fe8f7b154a17447c791eb08e248242349201015e4fcc41295b1205d02be4bd8e832bf2481423a84770a6a02bc8ff4079a406036423591fd1092209c9f2882527e616fc03c9157017e48042e880f923f25b147c78d35049e47ac18f92071d0657e457084770a6a47748ff85710471036605f807922ae026407c847301b21eca05fc5d101f202fa03cd203205e03e48fc826701b601e43cd882f2b6203dc8fe40af815e023207cd1f901f6438c90180f9205d03ee33e86750cca47e4237806908d211c48fe9201241203ec4f8882527e640bc000803904ce1fd44df91eb0bba25ec3a283c9240903ee26d815700e103e606d826701f21e5c03c40f981b61994426849a81ef174c7c791eb08de11ac90190e32412036c1bc817681b301440a6808c80a30ba406c846b19b25e04027805101ee03e419481f1184103e607c81550c56105a07cc7590e9623e42eb89da81ef5e04027817b02a9036606c8cf101b2013c03682ef0a620bc438740d988d600ac06f814f293a04e423581550a5212d44be949d27ee03e431980f70a62140c66c80fb01ea173438380d90bce042c32f89048217173438385e7028503ee2358cd9119103e62a9958b0d320ad207bc1550a5212d4298850308d633640bd95370d2205140a793f7002e5084170958b119203d60d58b5c815b1f6cbb680ad12f903be299808c81d3138426491c481b31734af98707077102860168085013f0064021806b85e22ecc074844d011a10bc035802b013e0284066409f88de174c231846b04e22774025809f0a9e3e3c06c406b88d601ac076c53100f503a6076846b01d201aa076c2f10d960aac178870f01d310d4999842f264e17841f5909101d22ecc848846f224600cc974842f264e10d4999922708b201ec99a40e98ba64ccc02786e101d2489c3aa82e3025e4f02074c6e12666511cab5804b266a4b2c32285bd04161a14313859a81b304f416181c4814301b42d8825680f7174c35d81830f6501ae23185d3009e01ac237807b0d1a1a2c2328aa480f7511c0e9818d1dfe2314a3a807b0a9e109c16181c501f501ee0c695bd2ab62ffca67841d1ce601ea049c005228d010e678802c803300b4678800d805a0214050804f011a10bc7dc95b5012611bc036835103be035c00692172476493c87486ef0af90036231846f08d6043c2e2803704461f443cc8043262245149d2938d001a00640a340438b8a00dc11187cb27ca036402193730ae64c1206cc9e51cea44da06bd0c126f6494436193a881770c7c05d40c18b9a529a05dc3f50d7d02ae33886c48147013c097409181224ba2050d3fb0119027e1d98348812b445c133900280af015c0164085810a00b2048d09104ce4cca042cbb300ad01feb8c9715209a097485f4057ae2624442e6867b011a10d44904041882e023201dc3d9103622d411e402d80ae00b44f585d100824aac31c803b117a186201dc07f25e2015c02092ab010a02443e487f700760a4c14c82d2807700ac3f182b3056e00743bd832a805b00b402b935d007648c415792f08123015c9ae803b24623b7c84d408580824aac01d923105f20b9c990836b25a101fe016805726ba00ec91892f104c601fc3a9874702ae00b602b935d007648c4978826300824aac35586e1010a00b44ee862b0d1a1744332806907a201142ee860511361f4c23c8222810b19d42a288f8805b015c9ae803b24624bc41318041255602cc31c802b0422021401695450fc618fc1148045003a1f6c47a8bfd0ba24d1422c935e810b01049558211010a4d7c2e88417084d0216978803b24620c0402092ab053249ec370805726ba098cb95804125560a6493d82930076015c35593ed26b9015e020851725550106020867b1ef62474020867b1ef60ba4b8f4041a5e200ec918935d04c60244370804126be0c0404291af0f521f3c403809f012a4bc49ae803b246202148d787a90f9e22343e487f304c6024437086ab00824d7c180848726ae015c99081b525a202ac14d95b724f60d8c26f83c107764d6c0fa8c5f0336071a04fc32f06bd0256020808500760ca4978923126ba098c04886e10d564d7c18091af090e4d5c085870f0d360252042c09100824bc401d923126ba098c042935d007648c4978804126be0244387809f0ffe1f3c44683010dc2098c355826926ae0f749ad847102a25d84588409f80ae4c8401d82d90089021638780850ee61dd4552948d0a4a2d72042c8f92f6e1412020c05726420104024c31f09ed010602b93210ba2010418992d080834bc49ae803b246246bc3d487cf100e) (ReplayFast.packedGroup 6 0x2daa024c009009202340308a1f00050186017867b08de11ac046842f0092012c004806120aa02dc03c897517aa01dc084835b1ab630ca03cc08d005e0124203867b20aa02dc217867d0cea02bc1a883ab0e8a107c2af82ad00cf0f8457a83bc80c32f5c69482ab12ea13a410b4009811a00bc024867b009610bc645846b08de199400482ab20aa085c0d580b700ce02ec03c806081772a045f2809d160225d46a4407988d600bc33d808d0092012c00482ab035611bc217968d00f2545441440798556415405b81ab0cfa19d44ba83b717c2215c65d82b300ee07342d6973880cf345c2b08d0f12ea2b92004c08d005e012433d842f191611bc3328067001201e482a80b701761a8c3538bd314d230bc03b809d06ba2b9c1db8ca681774cb406d80cf145d002610b800916d21a8c878913922aa178475285c12c55019e046802f009219ec217846f00ce51fc10b86a32a2a2e0a033c08d005e0124203867b085e11ac237866500f241540d580b700c21a8c26f80d301ae1bbc033805901762f8a06bd0ab08ee42d2069c0db1466034c03b406185da033c03080d384c2099c09840cf80ee099c3394079880e0124046846b0006036c51586a300f2002c293949d048628842a8976f144501e605d8a248093174c18980490015013e03c85b8805f010406795a719e2140c005846b009e37dc23185d32d8a53bc7c78bc928be00bc21b83130e3d033e2359764809f11ac2e996c5008237dc2318cf1035a1f6cbb395a6808311ac0279765008102ee2e9959f069a034a027c46f08d6174cb628463009e26e4046404f88d65d945d9846f08d6174c7c794ef2d8a037c2098c1513da0e0c01785610f66105c38f83130176002a020c5d3080e11bc235804127ae01b46cd81b28083174cb62840708de11ac23180df009e00bc4f68a3503ca049407f8040809f34d42ba87b2805f118c2e994ef08d600bca85846f1f1e1914b6280df01ae1f6c22d80cf035a4f0c248804f069a010206bd5a706720f7c4d682a714f900be06f802f01ae036417895a681b311ac55285d329de5b1423183d30fb6517c2188101046e0774b77838b0a19035e23585d329de5b1423180d71192517c47340d78ba6118c5528f8f08d611bc01780d72d8a0f7c076978101b215ec20940ed88d6101c07a40d988de11ac2e996c508c65e0406c89b9042608ea06cc9ad14fa14c438740d781be013c07f8983082630541c183510ac21c7a017c5d31f1e00bc20080af81a600ac017846b05e202bc0ca811b082630541c18561035502be005846b005600bc020846f01a60bc406b85d308c6037c02780af0c82012c1f880f901da12dc5ea8be30d4603649dc826324bd03b607b80ec81f311ac1558d290e9a06aa07bc6ef070e1bbc33e8675119209ac0e683550e8a048c943948b1aae131410b8de3148903b633983df04d6098c133904481b311ac25b93b92712497c37986c300064ed206bc02f05e211ac017846f01a6118c06b840101b24c0494d93092636117484340d9896e09ac03bc067042e13bc13291ed06d2485403b921281af174c005802f00820c947c789f50cf610040598b2b0879034e226802e80cf3fe482d828920610106017844d00160d24017802b01be11ac02780af0ba60234217846308de122c5908c330c8201b40a68aaf0c2e034c156818b29920f0c38f8b9e805f33c4005c04100ea002c19480af011a0294231842f191619ec025846f08d619f403384410356085c06b80db265a00bc04e80d91566559462240d981c25a3461994f92da9035e5208a3b0ac228f4a7c8a0880cf11bc50d800300ce2ca4a3f80db01ad01d60208075017f1de423594fe80eb002c19480af18410106015846b0ba653bc005832908de3e3c02080af00ea02fcac28c20817f570c1c0824703661a4c5cd4075808211ac231800b065202bc246892718410106237846b0ba63e3c55294ef0b46118c0058329015e0fe40158407089a01041e68c3700e9010659082a5010a59a422a87311609002e00580ed0119002e02086750cfa055cbb080d9008219d433e80bf02ae11aca9b8013078a1d1400584170e2a19042318389014a037c34f85d3015a0ab467e824a815b19d433d867d014a26dc14f8b5d192a06ac674887103d207b40f78105106e1014509400b88c619ec33a8529015a002a06cc0410cfa19d41e280a501be19044068efe817f010419186750cfa02fa020c5d30c565b1402087b2815f03640f882e3015e34d206cc0af05c634d4171834908d602bc2e983f923f606ec44b8463005600340ca838f067256147c794ef2b8502be17186750cfa02bc05fc3c51bd902be8fd81f108d60b8c1a48463071e06ec057806d03e102be17183c3024e2322038c07101e6482a03cc47b07a501c690180bf015e47e403c807119e247f406c846708e2438c424882727ca05ac8ee88fd23fe15cc81740d9815e01e407c80bf19e247f403885bd23f21bbc2fd920909b60fec6698395104e23e49f2816b23ba333c7fe9585039609eca8482ba817f02bc03c807122ae02fc27084df23fa11ac90440bf865207c460d40af81f23dec55285a300f201c48fc80af23fa174c23596c5241202fc8ab832903e2137c07b8a3e817f11ac904920308c611bc2e9802b23f201c437780f90bf602fc26884c5240e481421789b9291a)))) (q (q (ReplayFast.packedGroup 6 0x3c1fc913f1ae6132c00c4005804205a40108005228e003c39690db0bda173c15094bb011a08643fc83e7221d008604990f90e5a436c88b85cf00460cbc0239003004244dc2f58439086600a43104047801e445c87c9141033a400a011d0f92006003c88b872d21b6011c88785cf04b606740119141227e012489b85eb08660a3a024c4e10b8623346e940478606164a011d1170e5a436c181800f0b862afa010c25b07510066a2390da801f006486d80212282011c8a38085009243a44ca87d128ca263426c95e5001e04643e7888d0f924fcc2e2912d0046445c37880eb0d5e1ac40f6876b074e166423189d3089644ea024cbb32259011e8968bb3000a43a48a285c10032436c011802122820214000802b222e1bcc17f895501d500860108019803244b4021808500d5008689690db0042175c000846c804344b40118085004243a4801875d0a0610bc89b9147228a16f44f294868043451c042912d042a008489f804927f6436c449898d1d5a2652010c085225a0084023914480934514042912d008f011c04f90da804344b48a3808527f610d4bc590db0026265460087c9226e4fc402484b509ce0084060883121f1008689693fb042a10d48a3808521b62654bc58017131a1f3c02484b509f61a6cb7790030026300489b805b100e17342e286e10e0e445cac7835f06c2035419783d505c24bd401082b8809308549fd800a808f451c896804709be11ac8a14047810a008c2fd821500aa451c042830b2282054c896403b84c6445a01ac0010baa558a011c035200500263b080090ece32640938cea8013326c0938cec800717440008e8d1ef60392000c003011a008c2388be9009600040118047014a012401184691916013c004806919ce19ec0258c950a262d741ae83d910362004a6b867d0952000411880570cb2016409f85ad18a600ec3fc833480af00243918c9514b25dcc40b94370f79013e011812719d201a4673877b08e2535c33d8b5d035619d40418d5b184203242f7835b1741008e33d804b0002008c0278057024e2b5415681271792018c5ae40578cfa53fc0528ad5179233a45ae8c9507b61dac52c809d042e08546b3404f804619ec3208643014a037c2ac806711ee19d433e804f15aa33a464a83db2a6a1c5415885390a65013e025800100ce0acc14f867d0cea008c33d804f11ee156405285810ace086c08281fd00ca015c10b8daf05223a448924067804619ec025812715aa2f245ae8001055a018e0528063042e027452c40238096000403b856b00ce1dec55881f50046066c39c407780da0fca033d565014a15642b58cdf19d232540048717016a54d2032ca0d1492297c3508a5680af23dc06e826d013a0b12025c67d0cea01242318643112e11ac6fb867b1766002c1d5874500ae049c1568bc916ba41540d5841f113201dc032804b19ce0d6c61080670659019644b800b1dfe0c4c608808280af19f433a8643112e2ecc00583ab0e8a0124231846b0cf6190415980570d3e3bfc5b2852b0e2a53fc00480ac80af0acc33e86751766002c1d5804908c637dc0258057017e2f245ae9055053201da02bc049056616b4ba7404f8cfa015c02780490cae123c0ee81cf2ae2029406f83191916190c22780651726234434c8ce1180e1b7a031c2b31b5e018a02bc049009e322c231800080ab445c89b914521d211648a3404f800601545d983f9014a015c0278a1c80ab19ec02a406185c623740ef830701fe0cea02ac0611222535c02a8075812a451202ac049000210ec48894db1b5e175411580130cfa029406f86750c820d4c0318751002e0a1403c807529f223dc04883bf03120a5c1fe8c5500aa0cda03cc91129ae06e418e809112a623da03ac67d014a0e940714063855a2bd40cc4061809210ec0528087009f013c137956516b9013e5aa80b9009e2d8c47f8b4b0ed653a2027c12716b90126001867d0cea19ec04680492d2a000432085d3112e11ac231806303a2013c088905500ea0eac3a2847b06f61544393836f065a130c5ae863b014d00260048ce8809f536c00180492d2a0744000978119e2004c00b8c4f00e9012600186570cfa01242fb9509279a190c20840498cae000c33e808d014a037c00081110ba611ac44b8463001619044eb819f0756075c0e781dd0b72013c1c683e5068e10841b789871331002607e8bc8800719f433a867b0006190432180a501be10ec00485f70dae4f32004c0010007029406f86410c86000c47a890e80071134030800300f611ac23180a5176616c41fc8009010a006400596ef00922daa001c08d176601ec33e867500c219ec237846307f2190432180a50566000c03c829f0532025c05780090882006458882ab0d7a002a057c46f069d01e623584631766037c82a824902b62dac090804987f2002400c80e680070acc5d9808d00f6018433d846f08d6118c1fc80a50cca23240d582ab04ae000c03c8299015e012400c899e815f1b2c915933f24ee27446c340798cf606ac21780a5027a01244e8871f0411018633a846b08c619f40e6874500f653cc33d840708de190432180a5011a2ecc217807900c21014061839080f322f41418d8f004a522c3fd4061885e0184220826b0279018621794f301be012405782730282090c0b6404997660026017867b08de002402482172a2a) (q (ReplayFast.packedGroup 6 0xec005808d00023dec1c580210eee319c47c97b704a65db431b86450baa36c2010c001179202341c5800919d230840058ce70d4a536c1fb8b5d2ae202fc82a860300fa19ca008c5d114de1afa005c00100160084061803300ce1afc00880490126022401540498022000400580210196131a008c00100160084263808d00be148cbb394572b0a3dec1e08567084a0d8c004801105960122019c00b00021474010c08d0a6200045528ded006600847bd800b00520234296808f00ea01e4089807314f605ecb6e406189d60612019c02100022a940058029011a37b4153976700da149c03a803310ea1cac2b584b0806701941ad806a80430004005808d0a5a146200dd5850971002e005870929b6006c2e485d3005a008448880332e7e37cc928915f019e493c27084028067536c00d85c9122200842e9802d00161684384964f0076319c0708df3019d008600d800b00421c24a6d88dd006616846f2836b2c9e172400580210e12536c046891111ba03fc00084b905be319cac2820f05562c44067929706021bfa019c0210ba617242ce94db08e2069c53d8911001e5b74043401b8016008438494db011a000432296c51ef62a9431b836d00760f8c01988dd00c2028cb2780710292083c00d800f12065c4c16a808680670004010800b29b62a9401d83e313b60db432286371ef65b1401980ff2c9e01c419d86dd00365c4c05d4033800200840058aa500760f8c1f096c500fe00cc1e582dd01ba053a019c001004211aca6d803b07c6276c046801f006605ec21d8279164d01fe0008021001600ec1f189db0c8a18dc046807f09f6262203fc00b0e1200ecac280e7186501c605181a319e90086038808d0002008429884a6804301fc2e9802d00022a94a6d8071060e002c04c81b52c9e008460d409980fe1724a6d8071060e3084a2b853d2ed61b2c070407f80022a94038800b011a1914a778f8f020e01fc00084a7092a2e6203fc001154a002ca778f8f020e536c0388307011a0e2c5cd805b1832308400482c30172515c29e8761013208cca748c0e80e31c24005d4db001601c403f80010c4624445934071aec201c203fc07103be5d8435f407189ee002ca6d81df1841002e22684f7011a000400594db03be0564038400b801613dc00094db27fa077c038c911165d002e046805d00150166016825503be1b646f9807124a2478c04d924e8017002c046802d00b210cca0381df2e261b646f980712076478c25f923a80b3002c000843b081601649ed80130581016603f800103be2ca4026805908fe1da459a400b87f208b4050800a81bf0ba449740dd80023e3c7bd81d5067a08041f189da81b70dd426340d988ce599a06bc4b5291a0c9a06ac467108e10ea02ec00100b9034e00086452d8a340a053c0a71799033e92780cd85d6485a065d7670785032664083f6805700ac266404180560102061c02b2ef5000e2b48002818300ac1d640bf80560d1205ec02b079902ee0158370816f15a409a408b8056022a05ac56910cd02ce015877e815f00ac1e740ad8ad21262053c02b060901be2b4806e814b15a416b409f8056270a04bc56911b502562b488ec812700ac34a40918ad2032a047c02b0fa9021e015826e810b15a40d4407b805602f203cc02b0705006e2b4801a80eb00ac209406b8056046a034c56911e5019e0158cc680cb00ac53e40638ad2222202dc02b147101660158a1a80af00ac52340558056297a027c02b1439012e0158a2c809300ac52b404780562942022c02b14b100f612886dd059900ee01580010579006600083f680130024bb08ce480130064675803d00120114611400980762b5c672802b14b607640f5945707120f54675839512da33b40048c7b0d460bca022c35b009900f6676803b15ae33ac1ca87670d4615846729457071200ac52d81eb03b2078463d83b118461afc089911d0156016201dd76719c900661cf8c96800b4154000802b05c6023415e82b728ae00ec31c80b3053a00143ed846302c62d74b1680cd04e2119c552832d0d6a3044a46826b0742196c0e18d7f07460fbc167828d0aaa49fa002c02b0076000415b8293057a515c82a82e3075a2c440028f8f003216ec2e9802d070a0ffc6f981bd104a493cb2191e28077000415e9457056e41546e283ad05862c42019c4ff0be500c6326850a805f0b8c6f9903b063a0c6c18790c120421fe483840298002008e015802e804303a46124019807a00cc81d400f80020fdc002c08d00321b840109003000a43a488b8023228e0c040074023a22e1b84801800521d2003c17182f905ce448c887802305fe436a011c6fd0e064f2407f8fa1011e0fa43318428801f00148748261001e171c1fc80451272088c87c87cf07264f32010c0190dc205ec89b800521d2451401d800f000a43a42e383f9008a521c80140198032008c3118005004243a2011c00521d210cc010c7d905560bec4f24019803205ec00783f90875006600290e90c461f640079137000a43a42e3900300b65f22002c00f07f2001400c93e3200500160028074803300848a38023000a279488b9145001e0aac260870f11f2006427084db21b6450c24a85208047445c17183032bbe436a010c00f000a45142df94472ac2576404690db05c6005c018900300ea2afc89f961d1046139c30691368033) (ReplayFast.packedGroup 6 0x246748769098e001c041808d004601740028003075e011401581eb29f630fc0638c7905b614fc1d88ce7041e1c4201ac007006a008a016c007004600b4238800f006b2b5404e8044805b001c041930f274a42f41338b5c8057001c6748cdf15aa244c0224023800602342938bc8804344d491c82892559001e0028001000e0ed40b381f90ba21754b75400780020fdc002800708e200ec1db89530009001e0018005000e04a42938154800f00ac003829f054200047bd80050006008c01a85bb0ba217242ea8021005a123c211864b007900b600282e30006139c00084c72d2a00b44888df30db240ec927923b019a0c3201ac00505c6000c00086451242034c31b84c708e600b4a1180b10152244436c89b500c603146f98197249e457c0e08578804700041fc846f0046010c0d983b7007500ae0008f8f0ba61d3a003c005000e1d2c15187ed015d001e00080050552075c0348c5d09710016001800b000202f400840038002000c00296c529de001c0468001082e3a22003c00329b600aa002c0030ba217540154003800e00044ec85d52d8a3dec3228637000a000a013c3b107c60f840d0400587ee12343ab4003806600ec00183b72f3e00140464003800e000c046817b176610ea001c0030ade009a017c1fb12fa053c57a813b04a20aa41fb40278002009c26380071ef65d3401d83d505c6000c21b90bd274e4c3c9bb93a50ae6099c377889b10120d82013c00700021754322863701910036000838a800f00045528007005e017401d80010a62129c1d883b7004e083c095800c804f07ec013897d15ea0ad2006c03b000e00bc02e80010a62129c1db800309620b8c091803507f201040064035800623242b78001120612cc204843b006a10642408096806b0004a5f80c0805f001c06f8007087a001c200843e800f000c258803300760b8c0018001006a14cc37087772f3e0e8400381fb0ade23240ac81a100a206ac01783ef006e0e8a01ac0ef0076000cbcf83a10ade0d2a017c02f1be649741d1840324bd00be91a936d2cee4d22010c0b10259001600084a70a65000e00083f700a6000c010803900020fdca7d8f7b004a17242ea80051ca500960008aa529de00bc3224005800a000411a8003004200e41fb94fb09720edc171843b297e415406084568043000425c800507620f847bd8aa507ee000cb8f808d00ba14cc4ee8c6700a2533cb3d80211ce6113c2a580db12220092010c0030baa508c01a4005800212e40028021011900160008f7b09720fdc00194fb0072001401f8e531266247201fd4f3007200041fb94fb1ef605ec00083f708e610ec3a7881d085a50e4009801f062a01ea002c00108d218dc259864508761754a5f80048073000455284630ba653bcb3d402f8c6e59ea012c2e30002131c016802f1be600e491d924f019e1142010c9330a65000e010800116220fdc25c94fb000624cc000820d013e002c7bd8aa508d61ecc5f0943b01ae180c3898bd480070084000820d00060fdca7d809f097215ac5888f7b08d60f8401f87b317c250ec301802508762f542a48712807f0ba40244003807e000c029d4fb001501260108bc8804b00047bd86e10f6614cca588a028043008400b948900022a940108025291a12d4013803380ba0232013c329005500860108001154a522c7bd8467011a0174a4e80850baa01240154021811a0084095856b00022a94019948b08e211ac02e814d00a614cc25383bf0622557c497843b00b21064a7d8091015a09fc013405988d6000421d94bf01820162029c14b029a0174010812b00023dec552856b08e211ac233853102b202d4bb6976313ba131c2ab806f001e00b40b784b91e2a133c3bb89fb058e0a245ee4049804a119c6ba8001154a15ac194832d05c20efc1f093f6804b119c6ba80011ef615ac00b8025003e025405285d10baa1d4401582cd0ca20efc1f080490652040c0a7404980023dec233801f002e02542e885d5024600aa001c001154a15ac2338171006635d436a83b105a252340b2800313b20ca201fc001154a15ac23380330e1a35d2019c72502e2522c06c855280570084008808d00160004221842f154a00ac25384b907ee0f84068848d016e114c23480531dcd00ae046801100160004221842f0042105455283f729f6123425884670ca60e82010c011011a14c4046801100023a2425380210016110c55295af2bbe10bc2198475015601b4239844f0906232459581ab0fc206ec619840907de125c6bf4021801600040088443154a0234ad7842f08e2069c23389031aea0f02008c08d0002004404680210a5e0004046838b29b636c40008021011a0e2c00580192ae2542416d84b88043002c019802100563e94610402180660384010891f184100860108001011a0e2c7bd800b2ed6031c365957101a20eecb2b8c2103ee1982019c033004200fca6d88dd03be01c4183403f88d2119c03b403380420004046838b001600cc24680d108a611a4069800f0baa029c0ef8911060e1af458640338066008400080c72b0a33a401f8083274d00fe3528ce68067008400080090ec202341c5800b08ea11ac2388467005a003c05389e7007e4c4c7dd93a9271e1804373808107fe20949f984490c520a02010c00b000200ec010958508ce064a015c0b301c1008604680010022))) (q (ReplayFast.packedGroup 5 0x1e4b680068013002c001802d0072004c37094b10076515c0049055006a1754ada800e801300ec001803900221df43f680130dc200243b08045009e2a2400689130ec5004e0019761007600e401694b100160aac82a80351b5e1754007c037005d002e01d8003001602342969767003a0144009803f0032014c0068045042e133c35180a6801b021c013400b8066003c00c848d00160b8c0068041002a004c01f8d3921e200846f98261201900560098003007e0a6400d82b3003a515c00a80070d7e097a006c039000600440068299002a27fa006c003005a003401c8011002600fc01d84a3003a515c1db831f009219ca006c00d002e006c009803f00661bfc01480df007e003c0118472801b00cc006808c8037000c14c851113fd003600b801b002600fc007801f00e6144469c8021001a0044278867305c600941bb8825105e4fcc3e98e1f23ee491cafc85352dde495c078839d09d90096009801f0a2200fc001802100e613741ef85672dde45840d28df2802f004c019802a802b0a6415983b10ad9004e001803b00321df4101829f29b652242ea803d005a515c1878013002a005c1289413067e079c0b98567004900fe01f803b07c60f84ab38002807f00eca2b800280570ca40f88006801f003c01d4027951201345aa8b6303fe013a00fc2fd065a001e00380030076007c3be94550011007e00f976101c1007e00f803900b5007e001876d0dc2540400f844d008a30747d286c7183e00eca2285131836279c110401f889a5de200ec52f2889003e00184672b09001e001800728ae00ea003c003071200ec01595850ab211c40078467123e159c00e80110762001c2918026800f002400280070ed2568c463889d0cda191c3268489008e2b340218bc0803b00ec015817b000600ec01583e1005a56142b3803f0016161c0c28061003a007c0b9403f800600ecac28467007d0146001852d1315011601d800599d200146138b6319aa0114bb08cee808b0024370835b0c065e244c586bf263d00165b18ce92ece2b6c02a945712da00141c48bcf18fe02740ae8053008a332402880b919de204c2834053985604da028c05519d25d9c56d81eb0012011466480b90f56199a011c02301a900fe24680188003000401f402f800200ba004c00100110136000804c8097000410640498002022a022c0010125010e6c88cc28037000c000846b00350106014846f001d00fe1068bc10926012a01ec001030d00e62268002806f0004b62403580022762016c0011ef500aea2280028047147c001400783e6015a002c12707ed000e0798005011a149c0014005800e00b456a80350002) (q (ReplayFast.packedGroup 1 0x3c004803b0006001c16a803b001600145d783c70e32511401d801d179a012c291800d178a00040188bc0801f0b8c008400d80a60062005c0091619) (ReplayFast.packedGroup 0 0x76000ca2280030a5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35710 : (runProg 6 (evenMask 217) (s35710,get4 s35710 0) p35710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h68 h76 h84 h86 h88 h92 h102 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z6723 u68 68),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),(R (R Z4720 u48 48) u126 126),Z7219,(R u79 Z793 79)⟩,⟨(R Z1736 u36 36),Z5509,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2658,Z6128,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3745,(R (R (R Z6822 u68 68) u92 92) u104 104),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),(R Z4903 u126 126),Z7361,(R Z1072 u86 86)⟩,⟨Z2015,(R Z5683 u48 48),Z2015,Z2015⟩,⟨Z2912,Z6244,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),(R Z4152 u36 36),(R Z6934 u92 92),(R u65 Z441 65)⟩,⟨Z1303,(R Z5192 u126 126),(R Z7656 u92 92),Z1303⟩,⟨Z2224,Z5826,Z2224,Z2224⟩,⟨Z3108,(R Z6452 u92 92),Z3108,Z3108⟩⟩,⟨⟨Z690,(R Z4454 u48 48),Z7096,Z690⟩,⟨Z1495,(R (R Z5308 u48 48) u84 84),Z7784,Z1495⟩,⟨Z2493,(R Z5999 u68 68),Z2493,Z2493⟩,⟨Z3317,Z6590,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R (R Z6741 u68 68) u104 104),(R u65 Z26 65)⟩,⟨Z887,(R Z4778 u84 84),Z7238,Z887⟩,⟨Z1808,(R (R Z5547 u36 36) u48 48),Z1808,Z1808⟩,⟨(R Z2697 u84 84),Z6155,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z270 u38 38),Z3827,(R Z6847 u68 68),(R Z270 u38 38)⟩,⟨(R u88 Z1162 88),(R (R Z5084 u48 48) u86 86),Z7434,(R u88 Z1162 88)⟩,⟨Z2104,Z5727,Z2104,Z2104⟩,⟨Z2976,Z6275,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z486 76),(R Z4206 u84 84),Z6983,(R u76 Z486 76)⟩,⟨Z1334,(R Z5222 u84 84),(R Z7690 u104 104),Z1334⟩,⟨Z2274,(R Z5844 u106 106),Z2274,Z2274⟩,⟨(R u127 Z3164 127),(R Z6480 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,Z4522,Z7120,Z711⟩,⟨Z1513,(R Z5338 u86 86),(R Z7824 u104 104),Z1513⟩,⟨(R u113 Z2527 113),(R Z6027 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z6620,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R Z6760 u68 68),(R u1 Z43 1)⟩,⟨Z941,(R Z4825 u126 126),Z7264,Z941⟩,⟨Z1871,(R Z5581 u48 48),Z1871,Z1871⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6188 u92 92),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R (R Z6868 u68 68) u104 104),(R u79 Z328 79)⟩,⟨Z1236,(R Z5137 u126 126),(R (R Z7571 u92 92) u104 104),Z1236⟩,⟨Z2140,(R Z5762 u36 36),Z2140,Z2140⟩,⟨(R Z3015 u106 106),Z6312,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4286 u86 86) u106 106),(R Z7017 u104 104),(R u79 Z550 79)⟩,⟨(R Z1388 u92 92),(R Z5245 u84 84),Z7729,(R Z1388 u92 92)⟩,⟨Z2318,(R Z5864 u48 48),Z2318,Z2318⟩,⟨(R u63 Z3242 63),Z6534,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4572 u36 36),Z7146,(R u15 Z734 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5374 u36 36) u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2545 49),Z6060,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z6655,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R Z6785 u68 68),(R u1 Z103 1)⟩,⟨Z984,(R Z4876 u106 106),Z7291,Z984⟩,⟨(R u102 Z1955 102),(R (R Z5637 u106 106) u126 126),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),Z6211,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4006,Z6901,(R Z377 u24 24)⟩,⟨Z1287,Z5167,Z7629,Z1287⟩,⟨Z2156,(R Z5781 u36 36),Z2156,Z2156⟩,⟨Z3071,Z6410,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),Z4358,Z7047,(R u15 Z634 15)⟩,⟨(R Z1420 u12 12),(R (R Z5275 u36 36) u84 84),Z7754,(R Z1420 u12 12)⟩,⟨Z2367,(R Z5962 u68 68),Z2367,Z2367⟩,⟨(R u127 Z3262 127),Z6555,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4658 u48 48) u106 106),Z7177,(R u79 Z753 79)⟩,⟨(R u88 Z1646 88),(R (R Z5413 u48 48) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2597 49),Z6090,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,Z6691,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3587,(R Z6727 u68 68),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4754,Z7223,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u106 106),Z5521,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2671 u36 36),Z6135,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R (R Z6826 u68 68) u92 92),(R u65 Z225 65)⟩,⟨Z1082,(R (R Z5063 u36 36) u84 84),Z7389,Z1082⟩,⟨(R Z2024 u104 104),Z5693,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),Z6252,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4172,Z6943,(R u65 Z450 65)⟩,⟨Z1307,(R (R Z5196 u84 84) u86 86),(R Z7663 u92 92),Z1307⟩,⟨Z2236,Z5830,Z2236,Z2236⟩,⟨Z3118,(R Z6459 u92 92),Z3118,Z3118⟩⟩,⟨⟨Z694,Z4472,(R Z7107 u92 92),Z694⟩,⟨Z1500,(R (R Z5312 u84 84) u126 126),Z7793,Z1500⟩,⟨(R Z2504 u104 104),(R Z6006 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3321,Z6599,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z6747 u68 68),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4782 u84 84),Z7243,(R (R Z912 u84 84) u86 86)⟩,⟨Z1814,(R Z5559 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2712 49),Z6160,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3831,(R Z6852 u68 68),(R u102 Z282 102)⟩,⟨Z1181,Z5104,Z7441,Z1181⟩,⟨Z2121,(R Z5732 u106 106),Z2121,Z2121⟩,⟨Z2984,Z6282,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z497 76),(R Z4234 u84 84),Z6989,(R u76 Z497 76)⟩,⟨(R Z1338 u92 92),(R Z5227 u84 84),Z7700,(R Z1338 u92 92)⟩,⟨(R u76 Z2278 76),(R (R Z5848 u48 48) u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3196,(R Z6491 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z717,Z4534,Z7125,Z717⟩,⟨Z1517,(R (R Z5348 u48 48) u86 86),(R Z7831 u104 104),Z1517⟩,⟨(R u113 Z2531 113),Z6034,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z6632 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R (R Z6767 u68 68) u92 92),(R u65 Z67 65)⟩,⟨Z963,(R Z4849 u36 36),(R Z7272 u104 104),Z963⟩,⟨(R Z1894 u38 38),(R Z5586 u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2808 63),Z6195,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R Z6875 u68 68),(R u79 Z340 79)⟩,⟨Z1260,Z5146,(R Z7577 u92 92),Z1260⟩,⟨Z2144,(R (R Z5767 u36 36) u126 126),Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z6327,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4312 u86 86) u126 126),Z7023,(R u79 Z557 79)⟩,⟨Z1393,(R Z5255 u84 84),Z7737,Z1393⟩,⟨Z2328,(R (R Z5871 u48 48) u126 126),Z2328,Z2328⟩,⟨(R u127 Z3249 127),Z6539,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4586 u36 36) u126 126),(R Z7155 u104 104),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5378 u36 36) u48 48) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6067,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3488,Z6663,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,(R Z6792 u68 68),(R u65 Z128 65)⟩,⟨Z1023,(R Z4882 u126 126),(R Z7332 u92 92),Z1023⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5648 u48 48),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6218,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z406,(R Z4024 u106 106),(R Z6910 u104 104),Z406⟩,⟨Z1291,(R Z5172 u106 106),(R (R Z7636 u92 92) u104 104),Z1291⟩,⟨Z2191,(R (R (R Z5785 u36 36) u48 48) u126 126),Z2191,Z2191⟩,⟨Z3082,Z6420,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z648 79),Z4372,Z7057,(R u79 Z648 79)⟩,⟨Z1471,(R (R Z5291 u84 84) u126 126),Z7759,Z1471⟩,⟨Z2378,(R Z5970 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3266 63),Z6560,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z758,(R (R Z4672 u106 106) u126 126),Z7185,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5429,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6099,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3531,Z6706,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z6732 u68 68),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4763,(R Z7228 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5535 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2679,(R Z6143 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R (R Z6832 u68 68) u104 104),(R u65 Z233 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5071 u84 84),Z7422,(R (R Z1102 u24 24) u54 54)⟩,⟨Z2029,(R (R Z5710 u36 36) u106 106),Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z6260,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z466,(R Z4186 u126 126),Z6970,Z466⟩,⟨Z1320,(R (R (R Z5204 u48 48) u84 84) u86 86),(R (R Z7670 u92 92) u104 104),Z1320⟩,⟨Z2241,(R (R Z5834 u48 48) u126 126),Z2241,Z2241⟩,⟨(R Z3122 u92 92),(R (R Z6467 u92 92) u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z702,Z4494,(R (R Z7111 u92 92) u104 104),Z702⟩,⟨Z1504,(R Z5316 u86 86),Z7803,Z1504⟩,⟨(R u49 Z2511 49),(R Z6012 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,Z6607,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z6752 u68 68) u92 92),Z35⟩,⟨Z917,(R (R Z4795 u48 48) u86 86),(R Z7250 u104 104),Z917⟩,⟨Z1847,(R Z5567 u106 106),Z1847,Z1847⟩,⟨(R u49 Z2719 49),Z6170,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3849,(R Z6858 u68 68),(R u102 Z291 102)⟩,⟨(R u88 Z1228 88),Z5113,(R Z7470 u104 104),(R u88 Z1228 88)⟩,⟨(R Z2130 u106 106),(R Z5736 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2989,Z6292,Z2989,Z2989⟩⟩,⟨⟨Z512,(R Z4254 u86 86),Z6996,Z512⟩,⟨Z1343,(R Z5232 u84 84),(R Z7714 u104 104),Z1343⟩,⟨(R u76 Z2288 76),(R (R Z5852 u106 106) u126 126),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3201 u54 54),Z6500,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z721,Z4542,Z7131,Z721⟩,⟨Z1527,(R (R Z5359 u48 48) u86 86),Z7839,Z1527⟩,⟨(R u113 Z2535 113),Z6039,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z6640 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,(R Z6774 u68 68),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z4860 u36 36),(R Z7277 u104 104),(R Z967 u84 84)⟩,⟨(R u102 Z1900 102),Z5606,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2826 63),Z6200,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R Z6882 u68 68),(R u79 Z346 79)⟩,⟨Z1267,(R Z5151 u36 36),(R Z7590 u104 104),Z1267⟩,⟨Z2148,(R (R Z5771 u36 36) u106 106),Z2148,Z2148⟩,⟨(R u127 Z3050 127),Z6338,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4322,Z7031,(R u76 (R Z613 u68 68) 76)⟩,⟨Z1399,(R Z5266 u84 84),Z7743,Z1399⟩,⟨Z2343,Z5911,Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z6543 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4632,Z7160,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5393 u48 48) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6075 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3495,Z6671,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3732,(R (R Z6811 u68 68) u104 104),(R Z162 u12 12)⟩,⟨Z1038,(R Z4886 u106 106),(R Z7340 u92 92),Z1038⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5661,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R (R Z2885 u24 24) u54 54),Z6223,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4126 u86 86),Z6916,(R u1 Z415 1)⟩,⟨Z1295,(R Z5176 u106 106),(R (R Z7645 u92 92) u104 104),Z1295⟩,⟨Z2210,(R Z5817 u106 106),Z2210,Z2210⟩,⟨Z3087,Z6436,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z660 79),(R Z4408 u48 48),Z7067,(R u79 Z660 79)⟩,⟨Z1481,(R (R (R Z5297 u84 84) u106 106) u126 126),Z7767,Z1481⟩,⟨Z2401,(R Z5987 u68 68),Z2401,Z2401⟩,⟨(R u63 Z3273 63),Z6571,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4692 u126 126),(R Z7195 u104 104),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5466 u36 36) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6106,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R Z6714 u68 68),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z6737 u68 68),(R u65 Z22 65)⟩,⟨Z876,(R (R Z4768 u84 84) u86 86),(R Z7233 u92 92),Z876⟩,⟨Z1798,(R Z5543 u36 36),Z1798,Z1798⟩,⟨Z2690,Z6148,Z2690,Z2690⟩⟩,⟨⟨Z247,Z3799,(R Z6836 u68 68),Z247⟩,⟨(R u88 Z1156 88),(R Z5076 u86 86),(R Z7429 u92 92),(R u88 Z1156 88)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5715 u36 36),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R Z6267 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4198 u84 84),(R Z6977 u92 92),(R Z482 u12 12)⟩,⟨Z1324,(R Z5209 u84 84),(R Z7681 u92 92),Z1324⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z5838 u106 106),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3128 63),(R Z6472 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z706,(R Z4510 u126 126),(R Z7115 u92 92),Z706⟩,⟨Z1509,(R Z5329 u86 86),Z7814,Z1509⟩,⟨(R u49 Z2518 49),(R Z6018 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,Z6615,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R Z6756 u68 68),(R u1 Z39 1)⟩,⟨Z934,(R Z4816 u36 36),Z7256,Z934⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5573 u48 48),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6176,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3864,(R (R Z6863 u68 68) u104 104),(R u15 Z309 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5128 u36 36),Z7483,(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2135,(R Z5743 u48 48),Z2135,Z2135⟩,⟨Z3006,Z6306,Z3006,Z3006⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4272 u86 86),Z7008,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1381,(R Z5236 u84 84),Z7722,Z1381⟩,⟨Z2303,(R Z5857 u48 48),Z2303,Z2303⟩,⟨(R u63 Z3233 63),Z6512,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4560 u36 36),(R Z7138 u104 104),(R u15 Z728 15)⟩,⟨(R Z1547 u86 86),(R (R Z5366 u86 86) u106 106),Z7850,(R Z1547 u86 86)⟩,⟨(R u113 Z2540 113),(R Z6054 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R Z6644 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R Z6780 u68 68),(R u1 Z91 1)⟩,⟨Z974,(R (R Z4864 u36 36) u48 48),Z7284,Z974⟩,⟨Z1911,Z5627,Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R Z6206 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z364,Z3978,Z6891,Z364⟩,⟨Z1282,(R Z5155 u36 36),(R Z7614 u104 104),Z1282⟩,⟨Z2152,(R (R Z5775 u36 36) u48 48),Z2152,Z2152⟩,⟨(R u127 Z3061 127),(R Z6404 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z4344 u106 106),(R Z7041 u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1407,(R (R Z5271 u36 36) u84 84),(R Z7749 u104 104),Z1407⟩,⟨Z2348,(R Z5956 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6548,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4648 u126 126),Z7171,(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5402 u86 86) u106 106) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2576 113),Z6083,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3505,Z6679,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3739,(R (R Z6818 u68 68) u92 92),(R (R Z166 u12 12) u36 36)⟩,⟨Z1063,(R Z4894 u48 48),Z7350,Z1063⟩,⟨Z1980,(R (R Z5668 u36 36) u48 48),Z1980,Z1980⟩,⟨(R u118 Z2896 118),Z6232,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z429,Z4144,(R Z6925 u104 104),Z429⟩,⟨Z1299,(R Z5183 u48 48),(R Z7649 u92 92),Z1299⟩,⟨Z2217,(R Z5821 u106 106),Z2217,Z2217⟩,⟨Z3096,Z6446,Z3096,Z3096⟩⟩,⟨⟨Z682,Z4426,Z7076,Z682⟩,⟨Z1491,(R (R Z5303 u48 48) u84 84),(R Z7779 u104 104),Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5994 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),Z6583,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4712 u48 48),(R Z7215 u92 92),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1712,(R (R Z5490 u48 48) u106 106),Z1712,Z1712⟩,⟨Z2645,Z6120,Z2645,Z2645⟩,⟨Z3559,(R (R Z6719 u68 68) u92 92),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R (R Z6724 u68 68) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z794 79),(R Z4728 u126 126),(R Z7220 u104 104),(R u79 Z794 79)⟩,⟨(R Z1737 u38 38),Z5510,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2665,Z6130,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z207 1),Z3746,(R (R Z6823 u68 68) u92 92),(R u1 Z207 1)⟩,⟨(R Z1074 u86 86),(R (R Z5057 u84 84) u86 86),(R Z7363 u104 104),(R Z1074 u86 86)⟩,⟨Z2016,(R Z5688 u106 106),Z2016,Z2016⟩,⟨(R u49 Z2920 49),(R Z6246 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4158,Z6935,(R u65 Z446 65)⟩,⟨Z1304,(R (R Z5193 u84 84) u86 86),(R Z7659 u92 92),Z1304⟩,⟨Z2229,(R Z5827 u126 126),Z2229,Z2229⟩,⟨Z3109,(R Z6454 u92 92),Z3109,Z3109⟩⟩,⟨⟨Z691,(R Z4456 u48 48),(R Z7100 u104 104),Z691⟩,⟨Z1496,(R (R (R Z5309 u48 48) u84 84) u126 126),Z7786,Z1496⟩,⟨(R Z2501 u104 104),(R Z6000 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3318,Z6592,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z6742 u68 68),(R u65 Z27 65)⟩,⟨Z888,(R Z4779 u84 84),Z7239,Z888⟩,⟨Z1809,(R Z5548 u36 36),Z1809,Z1809⟩,⟨(R Z2698 u84 84),Z6156,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z272 u38 38),Z3828,(R Z6848 u68 68),(R Z272 u38 38)⟩,⟨(R u88 Z1165 88),(R Z5086 u86 86),Z7435,(R u88 Z1165 88)⟩,⟨Z2105,(R Z5728 u48 48),Z2105,Z2105⟩,⟨Z2977,Z6276,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z488 76),(R Z4210 u84 84),(R Z6985 u104 104),(R u76 Z488 76)⟩,⟨(R Z1335 u92 92),(R Z5223 u84 84),Z7693,(R Z1335 u92 92)⟩,⟨(R u76 Z2275 76),(R Z5845 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3165 127),(R Z6482 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,Z4524,(R Z7121 u104 104),Z714⟩,⟨Z1514,(R (R Z5339 u86 86) u126 126),(R Z7826 u104 104),Z1514⟩,⟨(R u113 Z2528 113),(R Z6028 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z6627,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R Z6761 u68 68),(R u1 Z44 1)⟩,⟨Z960,(R Z4828 u36 36),Z7267,Z960⟩,⟨Z1885,(R Z5582 u48 48),Z1885,Z1885⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6190,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R Z6870 u68 68),(R u79 Z331 79)⟩,⟨Z1247,(R Z5138 u36 36),(R Z7573 u92 92),Z1247⟩,⟨Z2141,(R Z5763 u36 36),Z2141,Z2141⟩,⟨(R (R Z3016 u106 106) u126 126),Z6315,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4294 u86 86),(R Z7018 u104 104),(R u79 Z551 79)⟩,⟨(R Z1389 u92 92),(R (R Z5248 u36 36) u84 84),Z7731,(R Z1389 u92 92)⟩,⟨Z2319,(R (R Z5865 u48 48) u126 126),Z2319,Z2319⟩,⟨(R u63 Z3244 63),Z6535,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4574 u36 36) u48 48),Z7151,(R u15 Z737 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R (R Z5375 u36 36) u86 86) u106 106),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2549 49),Z6062,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,Z6656,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z6787 u68 68),(R u1 Z104 1)⟩,⟨Z985,Z4877,Z7296,Z985⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5638,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u127 Z2852 127),Z6212,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4008,Z6904,(R u88 Z382 88)⟩,⟨Z1288,(R Z5168 u48 48),Z7631,Z1288⟩,⟨Z2159,(R (R Z5782 u36 36) u126 126),Z2159,Z2159⟩,⟨Z3073,Z6412,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z645 79),Z4362,Z7049,(R u79 Z645 79)⟩,⟨Z1447,(R (R (R Z5276 u36 36) u84 84) u126 126),Z7755,Z1447⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z5964 u68 68),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3263 127),Z6556,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4660 u48 48) u106 106),(R Z7181 u104 104),(R u79 Z754 79)⟩,⟨(R u88 Z1647 88),(R (R (R Z5414 u48 48) u86 86) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2598 49),Z6091,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3527,Z6692,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z6728 u68 68),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4757,Z7224,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨(R Z2672 u36 36),Z6136,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R (R Z6828 u68 68) u92 92),(R u65 Z226 65)⟩,⟨Z1084,(R (R Z5066 u84 84) u106 106),Z7391,Z1084⟩,⟨(R Z2025 u104 104),(R Z5694 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),Z6254,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4174 u48 48),Z6945,(R u65 Z452 65)⟩,⟨Z1308,(R (R Z5197 u84 84) u86 86),(R (R Z7667 u92 92) u104 104),Z1308⟩,⟨Z2237,(R Z5831 u126 126),Z2237,Z2237⟩,⟨(R Z3119 u92 92),(R Z6460 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z695,(R Z4476 u36 36),(R Z7108 u92 92),Z695⟩,⟨Z1501,(R Z5313 u86 86),(R Z7799 u104 104),Z1501⟩,⟨(R Z2505 u104 104),(R Z6007 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3324,Z6600,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z6748 u68 68),(R u65 Z31 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4783 u84 84) u126 126),Z7244,(R (R Z913 u84 84) u86 86)⟩,⟨Z1815,(R Z5562 u48 48),Z1815,Z1815⟩,⟨(R u49 Z2713 49),Z6166,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z284,Z3832,(R Z6853 u68 68),Z284⟩,⟨(R u88 Z1216 88),(R Z5105 u36 36),(R Z7446 u104 104),(R u88 Z1216 88)⟩,⟨Z2122,(R Z5733 u106 106),Z2122,Z2122⟩,⟨Z2986,Z6284,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4238 u48 48) u84 84),Z6991,(R u76 Z499 76)⟩,⟨Z1339,(R (R Z5228 u84 84) u106 106),Z7702,Z1339⟩,⟨Z2285,(R (R (R Z5849 u48 48) u106 106) u126 126),Z2285,Z2285⟩,⟨(R Z3198 u54 54),(R Z6492 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z718,Z4536,Z7127,Z718⟩,⟨Z1518,(R Z5350 u86 86),Z7833,Z1518⟩,⟨(R u113 Z2532 113),Z6035,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z6635 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R Z6768 u68 68),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z4852 u106 106),(R Z7273 u104 104),(R Z964 u84 84)⟩,⟨(R Z1896 u38 38),(R Z5598 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),Z6196,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R Z6877 u68 68),(R u79 Z341 79)⟩,⟨Z1262,(R Z5147 u126 126),(R Z7581 u104 104),Z1262⟩,⟨Z2145,(R (R Z5768 u36 36) u106 106),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6331,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4314,Z7024,(R u76 Z595 76)⟩,⟨Z1395,(R (R Z5258 u36 36) u84 84),Z7740,Z1395⟩,⟨Z2338,Z5882,Z2338,Z2338⟩,⟨(R u127 Z3250 127),Z6540,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4588 u36 36) u126 126),(R Z7157 u104 104),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5379 u36 36) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z6068,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,Z6664,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3727,(R (R Z6806 u68 68) u92 92),(R u65 Z129 65)⟩,⟨Z1025,(R Z4883 u106 106),(R Z7333 u92 92),Z1025⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5653 u36 36),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6219,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4034 u48 48),Z6912,(R u1 Z408 1)⟩,⟨Z1292,(R Z5173 u106 106),(R Z7638 u92 92),Z1292⟩,⟨Z2193,(R Z5786 u36 36),Z2193,Z2193⟩,⟨Z3084,(R Z6423 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z656 79),Z4374,Z7058,(R u79 Z656 79)⟩,⟨Z1478,(R (R (R Z5294 u48 48) u84 84) u106 106),Z7762,Z1478⟩,⟨(R u102 Z2383 102),(R Z5978 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3268 63),Z6566,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4676,Z7189,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5439 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6100,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,Z6707,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z6733 u68 68),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4764 u48 48),(R Z7229 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5538 u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2681,(R Z6144 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R Z6833 u68 68),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z5072 u84 84) u126 126),(R Z7423 u92 92),Z1129⟩,⟨Z2040,(R Z5711 u36 36),Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z6262,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z478,(R Z4188 u126 126),(R Z6971 u92 92),Z478⟩,⟨Z1321,(R (R Z5205 u84 84) u86 86),(R (R Z7672 u92 92) u104 104),Z1321⟩,⟨Z2242,Z5835,Z2242,Z2242⟩,⟨(R Z3123 u92 92),(R (R Z6468 u92 92) u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z703,Z4496,(R Z7112 u92 92),Z703⟩,⟨Z1505,(R (R Z5323 u48 48) u86 86),Z7804,Z1505⟩,⟨(R u49 Z2512 49),(R Z6013 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3351,Z6608,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R Z6753 u68 68),(R u1 Z36 1)⟩,⟨Z922,(R (R Z4798 u86 86) u126 126),Z7251,Z922⟩,⟨Z1852,(R (R Z5568 u48 48) u106 106),Z1852,Z1852⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6172,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z294 u86 86),Z3854,(R Z6859 u68 68),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5114 u126 126),(R Z7471 u104 104),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5737 u106 106) u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2990,Z6298,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z524 15),(R Z4259 u86 86),Z6997,(R u15 Z524 15)⟩,⟨Z1344,(R Z5233 u84 84),(R Z7715 u104 104),Z1344⟩,⟨(R Z2289 u106 106),(R Z5853 u48 48),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3202 u54 54),Z6504,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z722,Z4548,Z7133,Z722⟩,⟨Z1529,(R Z5361 u86 86),Z7841,Z1529⟩,⟨(R u113 Z2536 113),Z6040,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R Z6641 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3699,(R Z6775 u68 68),(R Z87 u68 68)⟩,⟨Z969,(R (R Z4861 u36 36) u106 106),Z7279,Z969⟩,⟨(R u102 Z1901 102),(R (R Z5613 u36 36) u48 48),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),Z6202,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3885,Z6884,Z349⟩,⟨Z1268,(R Z5152 u36 36),Z7596,Z1268⟩,⟨Z2149,(R (R Z5772 u36 36) u106 106),Z2149,Z2149⟩,⟨(R u127 Z3051 127),Z6340,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4326,Z7033,(R (R u76 Z614 76) u92 92)⟩,⟨Z1401,(R (R Z5267 u84 84) u126 126),Z7744,Z1401⟩,⟨Z2344,Z5939,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z6544 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4634 u48 48),Z7162,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5396 u86 86) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6076 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3496,Z6672,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3733,(R Z6812 u68 68),(R (R Z163 u12 12) u36 36)⟩,⟨Z1046,(R Z4887 u106 106),(R Z7342 u92 92),Z1046⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5662 u126 126),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u118 Z2886 118),Z6224,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u1 Z421 1),Z4130,Z6917,(R u1 Z421 1)⟩,⟨Z1296,(R (R Z5177 u106 106) u126 126),(R Z7646 u92 92),Z1296⟩,⟨Z2212,(R Z5818 u106 106),Z2212,Z2212⟩,⟨Z3091,Z6438,Z3091,Z3091⟩⟩,⟨⟨Z669,Z4414,(R Z7070 u92 92),Z669⟩,⟨Z1482,(R (R Z5299 u48 48) u84 84),(R Z7769 u104 104),Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5990 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),Z6572,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4694 u48 48),Z7198,(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5469 u36 36) u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6108,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z6715 u68 68),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z6738 u68 68),(R u65 Z23 65)⟩,⟨Z877,(R Z4770 u84 84),(R Z7234 u92 92),Z877⟩,⟨Z1799,(R (R Z5544 u36 36) u106 106),Z1799,Z1799⟩,⟨Z2694,Z6150,Z2694,Z2694⟩⟩,⟨⟨Z255,Z3800,(R (R Z6841 u68 68) u104 104),Z255⟩,⟨(R u88 Z1158 88),(R Z5077 u86 86),(R Z7430 u92 92),(R u88 Z1158 88)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R Z5716 u36 36) u126 126),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u113 Z2958 113),Z6270,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4200 u84 84),(R Z6979 u92 92),(R Z483 u12 12)⟩,⟨Z1331,(R (R Z5212 u36 36) u84 84),(R Z7682 u92 92),Z1331⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z5839 u48 48) u106 106),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u63 Z3140 63),(R Z6474 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z707,(R Z4512 u126 126),(R Z7117 u92 92),Z707⟩,⟨Z1510,(R (R Z5330 u36 36) u86 86),(R Z7819 u104 104),Z1510⟩,⟨(R u49 Z2524 49),(R Z6019 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z6616,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R (R Z6757 u68 68) u104 104),(R u1 Z40 1)⟩,⟨Z935,(R Z4819 u106 106),(R Z7258 u104 104),Z935⟩,⟨(R (R Z1867 u68 68) u104 104),Z5575,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2739 113),Z6182,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3866,(R (R Z6864 u68 68) u104 104),(R u15 Z315 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5131 u106 106),Z7485,(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2137,(R Z5748 u48 48),Z2137,Z2137⟩,⟨(R (R Z3012 u106 106) u126 126),Z6308,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4274 u36 36) u86 86),(R Z7009 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1382,(R (R Z5237 u36 36) u84 84),Z7724,Z1382⟩,⟨Z2304,(R Z5858 u48 48),Z2304,Z2304⟩,⟨(R u63 Z3234 63),Z6520,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4564 u36 36) u106 106),Z7139,(R u15 Z730 15)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5369 u48 48) u86 86),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2541,(R Z6056 u92 92),Z2541,Z2541⟩,⟨Z3452,(R Z6649 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R (R Z6781 u68 68) u92 92),(R u1 Z92 1)⟩,⟨Z978,(R Z4865 u36 36),Z7286,Z978⟩,⟨Z1913,(R Z5633 u106 106),Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R Z6207 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,(R Z3982 u84 84),(R Z6894 u104 104),Z366⟩,⟨Z1283,(R (R Z5156 u36 36) u126 126),(R Z7617 u104 104),Z1283⟩,⟨Z2153,(R Z5777 u36 36),Z2153,Z2153⟩,⟨(R u127 Z3062 127),Z6406,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,Z4350,Z7042,Z618⟩,⟨Z1409,(R (R Z5272 u36 36) u84 84),(R Z7750 u104 104),Z1409⟩,⟨Z2354,(R Z5958 u68 68),Z2354,Z2354⟩,⟨(R u127 Z3258 127),Z6550,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4652 u106 106),Z7173,(R u79 Z750 79)⟩,⟨Z1629,(R (R Z5404 u48 48) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2577 113),Z6084,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3506,Z6680,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3741,(R (R Z6819 u68 68) u92 92),(R (R Z167 u12 12) u36 36)⟩,⟨Z1064,Z4896,(R Z7355 u104 104),Z1064⟩,⟨Z1989,(R Z5669 u36 36),Z1989,Z1989⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6234,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4146,Z6927,(R u65 Z434 65)⟩,⟨Z1300,(R Z5187 u48 48),(R Z7651 u92 92),Z1300⟩,⟨Z2218,(R (R Z5822 u106 106) u126 126),Z2218,Z2218⟩,⟨Z3099,Z6447,Z3099,Z3099⟩⟩,⟨⟨Z686,Z4428,Z7079,Z686⟩,⟨Z1492,(R Z5304 u84 84),(R Z7781 u104 104),Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5995 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3299 127),Z6584,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4714 u48 48),Z7216,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5493 u106 106) u126 126),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,(R Z6122 u92 92),Z2647,Z2647⟩,⟨Z3560,(R Z6720 u68 68),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R Z6725 u68 68),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4732 u126 126),Z7221,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1750 102),(R Z5517 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2669,Z6131,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z213 1),Z3747,(R (R Z6824 u68 68) u92 92),(R u1 Z213 1)⟩,⟨Z1075,(R Z5059 u84 84),(R Z7380 u104 104),Z1075⟩,⟨Z2019,(R (R Z5689 u48 48) u106 106),Z2019,Z2019⟩,⟨(R u49 Z2921 49),(R Z6248 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4164 u106 106),(R Z6939 u104 104),(R u65 Z447 65)⟩,⟨Z1305,(R (R Z5194 u84 84) u86 86),(R (R Z7660 u92 92) u104 104),Z1305⟩,⟨Z2230,(R Z5828 u48 48),Z2230,Z2230⟩,⟨Z3111,(R Z6455 u92 92),Z3111,Z3111⟩⟩,⟨⟨Z692,(R Z4468 u126 126),Z7101,Z692⟩,⟨Z1497,(R Z5310 u84 84),Z7790,Z1497⟩,⟨(R Z2502 u104 104),(R (R Z6002 u68 68) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3319,Z6597,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z6744 u68 68),(R u65 Z28 65)⟩,⟨Z889,(R (R Z4780 u48 48) u84 84),Z7240,Z889⟩,⟨Z1812,(R Z5549 u36 36),Z1812,Z1812⟩,⟨(R Z2699 u84 84),Z6158,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z275,Z3829,(R Z6850 u68 68),Z275⟩,⟨Z1167,(R (R Z5087 u86 86) u126 126),(R Z7437 u104 104),Z1167⟩,⟨Z2108,Z5730,Z2108,Z2108⟩,⟨Z2978,Z6278,Z2978,Z2978⟩⟩,⟨⟨Z491,(R (R Z4214 u36 36) u84 84),Z6986,Z491⟩,⟨(R Z1336 u92 92),(R Z5224 u84 84),Z7696,(R Z1336 u92 92)⟩,⟨Z2276,(R (R Z5846 u106 106) u126 126),Z2276,Z2276⟩,⟨(R u127 Z3166 127),(R Z6484 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,(R Z4528 u106 106),Z7122,Z715⟩,⟨Z1515,(R Z5341 u86 86),(R Z7827 u104 104),Z1515⟩,⟨(R u113 Z2529 113),Z6031,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z6628,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R Z6763 u68 68),(R u1 Z45 1)⟩,⟨Z961,(R Z4831 u106 106),Z7269,Z961⟩,⟨(R Z1892 u38 38),(R (R Z5583 u48 48) u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6192,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R Z6871 u68 68),(R u79 Z334 79)⟩,⟨Z1248,(R Z5141 u106 106),(R Z7574 u92 92),Z1248⟩,⟨Z2142,(R (R Z5764 u36 36) u48 48),Z2142,Z2142⟩,⟨(R (R Z3017 u106 106) u126 126),Z6316,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4298 u48 48) u86 86),(R Z7019 u104 104),(R u79 Z555 79)⟩,⟨(R Z1390 u92 92),(R Z5252 u84 84),(R Z7734 u104 104),(R Z1390 u92 92)⟩,⟨Z2326,(R Z5869 u48 48),Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z6536,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4576 u36 36) u48 48),(R Z7152 u104 104),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5376 u36 36) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6063,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,Z6659,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R Z6789 u68 68),(R u65 Z126 65)⟩,⟨Z986,Z4878,Z7304,Z986⟩,⟨(R u102 Z1957 102),(R Z5639 u48 48),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2859,Z6215,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z393 88),(R Z4009 u36 36),(R Z6905 u92 92),(R u88 Z393 88)⟩,⟨Z1289,Z5170,(R Z7633 u92 92),Z1289⟩,⟨Z2162,(R (R Z5783 u36 36) u48 48),Z2162,Z2162⟩,⟨Z3075,Z6414,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z646 79),(R Z4366 u126 126),Z7052,(R u79 Z646 79)⟩,⟨Z1452,(R Z5287 u84 84),Z7756,Z1452⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5966 u68 68),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3264,Z6558,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),(R Z4664 u106 106),Z7183,(R u79 Z755 79)⟩,⟨(R Z1655 u92 92),(R (R Z5417 u86 86) u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2610 49),Z6092,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3528,Z6699,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z6730 u68 68),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4758 u36 36),Z7226,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5531 u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2673 u36 36),Z6139,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R Z6830 u68 68),(R u65 Z227 65)⟩,⟨Z1093,(R (R Z5069 u48 48) u84 84),Z7392,Z1093⟩,⟨(R Z2027 u104 104),(R (R Z5704 u48 48) u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),Z6256,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,(R Z4176 u48 48),(R Z6959 u92 92),Z455⟩,⟨Z1314,(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R Z7668 u92 92) u104 104),Z1314⟩,⟨Z2238,(R Z5832 u48 48),Z2238,Z2238⟩,⟨(R Z3120 u92 92),(R Z6463 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z696,Z4482,(R Z7109 u92 92),Z696⟩,⟨Z1502,(R Z5314 u86 86),(R Z7800 u104 104),Z1502⟩,⟨(R u49 Z2509 49),(R Z6008 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z6603 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z6749 u68 68),(R u65 Z32 65)⟩,⟨(R Z914 u84 84),(R (R Z4789 u36 36) u86 86),Z7245,(R Z914 u84 84)⟩,⟨Z1817,Z5564,Z1817,Z1817⟩,⟨(R u49 Z2717 49),Z6167,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3847,(R Z6855 u68 68),(R u102 Z286 102)⟩,⟨(R u88 Z1217 88),(R Z5108 u106 106),Z7452,(R u88 Z1217 88)⟩,⟨Z2125,(R (R Z5734 u48 48) u106 106),Z2125,Z2125⟩,⟨Z2987,Z6290,Z2987,Z2987⟩⟩,⟨⟨Z502,(R Z4246 u84 84),(R Z6994 u104 104),Z502⟩,⟨(R Z1340 u92 92),(R Z5230 u84 84),Z7708,(R Z1340 u92 92)⟩,⟨(R u76 Z2286 76),(R Z5850 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3199 u54 54),Z6494,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z719,(R Z4538 u48 48),Z7129,Z719⟩,⟨Z1519,(R Z5352 u86 86),Z7836,Z1519⟩,⟨(R u113 Z2533 113),Z6036,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3405,(R Z6636 u104 104),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R (R Z6772 u68 68) u104 104),(R u65 Z69 65)⟩,⟨(R Z965 u84 84),(R Z4855 u48 48),(R Z7274 u104 104),(R Z965 u84 84)⟩,⟨Z1897,(R Z5601 u106 106),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6198,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R Z6878 u68 68),(R u79 Z343 79)⟩,⟨Z1264,(R Z5149 u36 36),Z7584,Z1264⟩,⟨Z2146,(R (R Z5769 u36 36) u106 106),Z2146,Z2146⟩,⟨(R u127 Z3045 127),Z6335,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4316,Z7026,(R u76 Z604 76)⟩,⟨Z1396,(R (R Z5264 u48 48) u84 84),(R Z7741 u104 104),Z1396⟩,⟨Z2340,Z5903,Z2340,Z2340⟩,⟨(R u127 Z3251 127),(R Z6541 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4624 u106 106),Z7158,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5380 u36 36) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z6071,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,Z6669,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R Z6809 u68 68),(R u65 Z130 65)⟩,⟨Z1031,(R Z4884 u106 106),(R (R Z7336 u92 92) u104 104),Z1031⟩,⟨(R u102 Z1968 102),(R Z5656 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6220,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4048 u126 126),Z6913,(R u1 Z411 1)⟩,⟨Z1293,(R (R Z5174 u48 48) u106 106),(R Z7640 u92 92),Z1293⟩,⟨Z2203,(R (R Z5787 u36 36) u126 126),Z2203,Z2203⟩,⟨Z3085,Z6428,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z657 79),(R Z4396 u106 106),(R Z7061 u104 104),(R u79 Z657 79)⟩,⟨Z1479,(R (R Z5295 u84 84) u106 106),Z7763,Z1479⟩,⟨(R u102 Z2389 102),(R (R Z5982 u68 68) u92 92),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3269 63),Z6567,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4678 u48 48),(R Z7190 u92 92),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6102,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3538,Z6708,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z6735 u68 68),(R u65 Z20 65)⟩,⟨Z864,Z4766,(R Z7230 u92 92),Z864⟩,⟨Z1796,Z5540,Z1796,Z1796⟩,⟨Z2684,Z6146,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R Z6834 u68 68),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z5074 u86 86),(R Z7424 u92 92),(R Z1153 u24 24)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z5713 u36 36) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u113 Z2953 113),Z6264,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4190 u84 84) u86 86),(R Z6972 u92 92),(R Z480 u12 12)⟩,⟨Z1322,(R (R Z5206 u84 84) u86 86),(R Z7677 u92 92),Z1322⟩,⟨Z2245,(R Z5836 u126 126),Z2245,Z2245⟩,⟨Z3124,(R Z6470 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z704,(R Z4498 u48 48),(R Z7113 u92 92),Z704⟩,⟨Z1507,(R Z5327 u86 86),Z7807,Z1507⟩,⟨(R u49 Z2514 49),(R Z6015 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z6611,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R Z6754 u68 68),(R u1 Z37 1)⟩,⟨Z925,(R Z4803 u36 36),Z7253,Z925⟩,⟨Z1858,(R Z5570 u106 106),Z1858,Z1858⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6174,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z300,Z3860,(R Z6860 u68 68),Z300⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5117 u36 36),(R Z7473 u104 104),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z5738,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2991,Z6300,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z531 15),(R Z4266 u86 86),Z7000,(R u15 Z531 15)⟩,⟨Z1363,(R (R Z5234 u84 84) u126 126),(R Z7717 u104 104),Z1363⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨(R Z3203 u54 54),(R Z6507 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z723,(R Z4550 u126 126),Z7134,Z723⟩,⟨Z1532,(R (R Z5362 u86 86) u126 126),Z7845,Z1532⟩,⟨(R u113 Z2537 113),Z6043,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z6642 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R Z6776 u68 68),Z88⟩,⟨Z972,(R Z4862 u36 36),Z7280,Z972⟩,⟨(R u102 Z1905 102),(R Z5615 u36 36),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),Z6203,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3886,(R Z6889 u92 92),Z353⟩,⟨Z1273,(R (R Z5153 u36 36) u48 48),Z7604,Z1273⟩,⟨Z2150,(R (R (R Z5773 u36 36) u106 106) u126 126),Z2150,Z2150⟩,⟨(R u127 Z3056 127),Z6348,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4328,Z7035,(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1403,(R (R Z5269 u36 36) u84 84),Z7747,Z1403⟩,⟨Z2345,(R Z5954 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z6546,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4636 u48 48),Z7163,(R u79 Z747 79)⟩,⟨Z1606,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1606,Z1606⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6079,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3498,Z6675,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3735,(R Z6814 u68 68),(R Z164 u36 36)⟩,⟨Z1048,(R (R Z4888 u106 106) u126 126),(R Z7346 u104 104),Z1048⟩,⟨Z1977,(R (R Z5665 u36 36) u106 106),Z1977,Z1977⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6230,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u1 Z424 1),Z4138,(R Z6920 u92 92),(R u1 Z424 1)⟩,⟨Z1297,Z5178,(R Z7647 u92 92),Z1297⟩,⟨Z2214,(R (R Z5819 u48 48) u106 106),Z2214,Z2214⟩,⟨Z3092,Z6440,Z3092,Z3092⟩⟩,⟨⟨Z671,Z4416,Z7071,Z671⟩,⟨Z1483,(R Z5300 u84 84),Z7775,Z1483⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5991 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R Z6575 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4696 u48 48),Z7199,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5484 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6111,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,(R Z6716 u68 68),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z6739 u68 68),(R u65 Z24 65)⟩,⟨Z885,(R (R Z4774 u36 36) u84 84),(R Z7235 u92 92),Z885⟩,⟨Z1800,(R Z5545 u36 36),Z1800,Z1800⟩,⟨(R Z2695 u84 84),Z6151,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z261,Z3823,(R Z6842 u68 68),Z261⟩,⟨(R u88 Z1159 88),(R (R Z5078 u36 36) u86 86),(R Z7431 u92 92),(R u88 Z1159 88)⟩,⟨Z2083,(R Z5725 u106 106),Z2083,Z2083⟩,⟨Z2961,Z6271,Z2961,Z2961⟩⟩,⟨⟨Z484,(R Z4202 u84 84),(R Z6981 u92 92),Z484⟩,⟨Z1332,(R (R Z5218 u48 48) u84 84),(R Z7684 u92 92),Z1332⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R Z5842 u106 106) u126 126),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3162 127),(R Z6475 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,(R Z4514 u36 36),Z7118,Z708⟩,⟨Z1511,(R (R Z5333 u86 86) u106 106),(R Z7820 u104 104),Z1511⟩,⟨(R u113 Z2525 113),(R Z6020 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z6618,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R Z6758 u68 68),(R u1 Z41 1)⟩,⟨Z937,(R Z4822 u48 48),Z7260,Z937⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5577 u48 48),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2744 113),Z6184,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3868,(R (R Z6865 u68 68) u104 104),(R u15 Z318 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5134 u48 48),Z7487,(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2138,(R (R Z5749 u48 48) u126 126),Z2138,Z2138⟩,⟨(R Z3013 u126 126),Z6310,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4275 u36 36) u86 86),Z7015,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1383,(R (R Z5243 u48 48) u84 84),Z7726,Z1383⟩,⟨Z2312,(R (R Z5859 u48 48) u126 126),Z2312,Z2312⟩,⟨(R u63 Z3235 63),Z6524,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4568 u36 36),Z7142,(R u15 Z731 15)⟩,⟨(R Z1549 u126 126),(R Z5371 u86 86),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u49 Z2543 49),Z6058,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,(R Z6651 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R Z6782 u68 68),(R u1 Z101 1)⟩,⟨Z979,(R Z4866 u36 36),Z7287,Z979⟩,⟨Z1917,(R (R Z5634 u48 48) u106 106),Z1917,Z1917⟩,⟨(R u127 Z2847 127),(R Z6208 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z368,Z3990,Z6895,Z368⟩,⟨Z1285,(R Z5165 u106 106),Z7622,Z1285⟩,⟨Z2154,(R (R Z5778 u36 36) u126 126),Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z6407,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4354 u48 48),Z7043,(R u15 Z621 15)⟩,⟨Z1412,(R (R (R Z5273 u36 36) u48 48) u84 84),(R Z7751 u104 104),Z1412⟩,⟨Z2355,(R Z5959 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3259 127),Z6551,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4654 u106 106),Z7175,(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R (R Z5408 u48 48) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,Z6087,Z2594,Z2594⟩,⟨Z3517,Z6687,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3742,(R (R Z6820 u68 68) u92 92),Z194⟩,⟨(R Z1070 u86 86),(R Z4899 u48 48),Z7356,(R Z1070 u86 86)⟩,⟨Z1990,(R Z5670 u36 36),Z1990,Z1990⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6236,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4148,Z6929,(R u65 Z437 65)⟩,⟨Z1301,(R Z5188 u48 48),(R (R Z7653 u92 92) u104 104),Z1301⟩,⟨Z2219,Z5823,Z2219,Z2219⟩,⟨Z3100,Z6448,Z3100,Z3100⟩⟩,⟨⟨Z688,(R Z4444 u106 106),Z7081,Z688⟩,⟨Z1493,(R Z5305 u84 84),Z7782,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5996 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),Z6587,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4716 u48 48),Z7217,(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5495 u48 48),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2652,(R Z6124 u92 92),Z2652,Z2652⟩,⟨Z3566,(R Z6721 u68 68),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R Z6726 u68 68),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4752 u86 86),Z7222,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1751 102),Z5519,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2670 u36 36),Z6132,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R (R Z6825 u68 68) u92 92),(R u65 Z221 65)⟩,⟨Z1081,(R Z5062 u84 84),Z7387,Z1081⟩,⟨Z2022,(R (R Z5692 u106 106) u126 126),Z2022,Z2022⟩,⟨(R u49 Z2929 49),Z6250,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4170,Z6942,(R u65 Z449 65)⟩,⟨Z1306,(R (R Z5195 u84 84) u86 86),(R Z7662 u92 92),Z1306⟩,⟨Z2235,Z5829,Z2235,Z2235⟩,⟨Z3114,(R Z6456 u92 92),Z3114,Z3114⟩⟩,⟨⟨Z693,Z4470,Z7106,Z693⟩,⟨Z1499,(R (R Z5311 u84 84) u126 126),Z7791,Z1499⟩,⟨Z2503,(R (R Z6003 u68 68) u104 104),Z2503,Z2503⟩,⟨Z3320,Z6598,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z6745 u68 68),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4781 u84 84),(R Z7241 u104 104),(R (R Z911 u84 84) u86 86)⟩,⟨Z1813,(R (R Z5550 u36 36) u126 126),Z1813,Z1813⟩,⟨Z2700,Z6159,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z277 102),Z3830,(R Z6851 u68 68),(R u102 Z277 102)⟩,⟨Z1171,(R Z5095 u106 106),Z7440,Z1171⟩,⟨Z2109,(R Z5731 u126 126),Z2109,Z2109⟩,⟨Z2981,Z6280,Z2981,Z2981⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4216 u36 36) u84 84),Z6988,(R u76 Z496 76)⟩,⟨(R Z1337 u92 92),(R (R Z5225 u36 36) u84 84),(R Z7698 u104 104),(R Z1337 u92 92)⟩,⟨(R u76 Z2277 76),(R (R Z5847 u48 48) u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3175 u126 126),(R Z6490 u92 92),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z716,Z4532,Z7124,Z716⟩,⟨Z1516,(R (R Z5342 u36 36) u86 86),(R Z7829 u104 104),Z1516⟩,⟨(R u113 Z2530 113),Z6032,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z6631 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R Z6764 u68 68),(R u65 Z66 65)⟩,⟨Z962,(R Z4839 u36 36),Z7271,Z962⟩,⟨(R Z1893 u38 38),Z5584,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,Z6194,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3877,(R Z6873 u68 68),(R u79 Z335 79)⟩,⟨Z1259,(R Z5144 u48 48),(R Z7575 u92 92),Z1259⟩,⟨Z2143,(R Z5766 u36 36),Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R Z6323 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4310 u86 86) u126 126),(R Z7021 u104 104),(R u79 Z556 79)⟩,⟨(R Z1392 u92 92),(R (R Z5254 u48 48) u84 84),Z7736,(R Z1392 u92 92)⟩,⟨Z2327,(R (R Z5870 u48 48) u126 126),Z2327,Z2327⟩,⟨(R u127 Z3248 127),Z6538,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4584 u36 36),(R Z7154 u104 104),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5377 u36 36) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6064,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z6660,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R Z6790 u68 68),(R u65 Z127 65)⟩,⟨Z990,(R Z4879 u48 48),Z7331,Z990⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5643 u48 48),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R Z2880 u54 54),Z6216,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4010 u36 36),Z6907,(R (R Z401 u68 68) u104 104)⟩,⟨Z1290,(R Z5171 u126 126),(R Z7634 u92 92),Z1290⟩,⟨Z2189,(R (R Z5784 u36 36) u48 48),Z2189,Z2189⟩,⟨Z3080,Z6416,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z647 79),(R Z4368 u126 126),(R Z7056 u92 92),(R u79 Z647 79)⟩,⟨Z1470,(R (R Z5288 u48 48) u84 84),Z7758,Z1470⟩,⟨(R u102 Z2376 102),(R Z5968 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3265 63),Z6559,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4668 u106 106),Z7184,(R u79 Z757 79)⟩,⟨Z1659,Z5418,Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z6098,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3530,Z6700,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z6731 u68 68),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4761 u106 106),(R Z7227 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5532 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2678,Z6140,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R Z6831 u68 68),(R u65 Z232 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5070 u84 84),(R Z7411 u92 92),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2028 u104 104),(R Z5709 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),Z6259,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z4178,(R Z6964 u104 104),Z459⟩,⟨Z1319,(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R Z7669 u92 92) u104 104),Z1319⟩,⟨Z2240,(R Z5833 u48 48),Z2240,Z2240⟩,⟨(R Z3121 u92 92),(R Z6464 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z697,Z4484,(R Z7110 u92 92),Z697⟩,⟨Z1503,(R Z5315 u86 86),(R Z7802 u104 104),Z1503⟩,⟨(R u49 Z2510 49),(R Z6011 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R Z6604 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z6751 u68 68),(R u65 Z34 65)⟩,⟨(R Z915 u86 86),(R Z4791 u86 86),Z7247,(R Z915 u86 86)⟩,⟨Z1846,(R Z5565 u126 126),Z1846,Z1846⟩,⟨(R u49 Z2718 49),Z6168,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3848,(R Z6857 u68 68),(R u102 Z288 102)⟩,⟨(R u88 Z1218 88),(R Z5111 u48 48),(R Z7468 u104 104),(R u88 Z1218 88)⟩,⟨Z2128,(R Z5735 u106 106),Z2128,Z2128⟩,⟨Z2988,Z6291,Z2988,Z2988⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4250 u84 84) u126 126),Z6995,(R Z510 u106 106)⟩,⟨Z1341,(R (R Z5231 u48 48) u84 84),Z7709,Z1341⟩,⟨(R u76 Z2287 76),(R (R Z5851 u106 106) u126 126),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3200,Z6496,Z3200,Z3200⟩⟩,⟨⟨Z720,(R Z4540 u48 48),(R Z7130 u104 104),Z720⟩,⟨Z1520,(R (R Z5353 u36 36) u86 86),Z7837,Z1520⟩,⟨(R u113 Z2534 113),Z6038,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z6639 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R Z6773 u68 68),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4858 u126 126),(R Z7275 u104 104),(R Z966 u84 84)⟩,⟨(R u102 Z1899 102),(R Z5604 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),Z6199,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R Z6880 u68 68),(R u79 Z344 79)⟩,⟨Z1265,(R (R Z5150 u36 36) u106 106),Z7587,Z1265⟩,⟨Z2147,(R (R (R Z5770 u36 36) u48 48) u106 106),Z2147,Z2147⟩,⟨(R u127 Z3049 127),Z6336,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4318,Z7028,(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1398,(R Z5265 u84 84),Z7742,Z1398⟩,⟨Z2342,(R Z5907 u92 92),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z6542 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4628,Z7159,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5381 u36 36) u86 86) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2571 113),Z6072,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3493,Z6670,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3730,(R Z6810 u68 68),(R Z139 u68 68)⟩,⟨Z1032,(R (R Z4885 u48 48) u106 106),(R Z7338 u92 92),Z1032⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z5659 u48 48),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R Z2884 u24 24),Z6222,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4122 u84 84),Z6914,(R u1 Z414 1)⟩,⟨Z1294,(R Z5175 u106 106),(R Z7642 u92 92),Z1294⟩,⟨Z2204,(R (R Z5788 u36 36) u126 126),Z2204,Z2204⟩,⟨Z3086,Z6432,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),(R Z4406 u48 48),Z7062,(R u79 Z659 79)⟩,⟨Z1480,(R (R Z5296 u84 84) u106 106),Z7765,Z1480⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z5984 u68 68) u92 92),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u63 Z3271 63),Z6568,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4680 u48 48),Z7191,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6104,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,(R Z6713 u68 68),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R Z6736 u68 68) u92 92),(R u65 Z21 65)⟩,⟨Z875,(R Z4767 u126 126),(R (R Z7231 u92 92) u104 104),Z875⟩,⟨Z1797,(R Z5541 u126 126),Z1797,Z1797⟩,⟨Z2687,Z6147,Z2687,Z2687⟩⟩,⟨⟨Z244,Z3797,(R Z6835 u68 68),Z244⟩,⟨(R Z1154 u24 24),(R Z5075 u86 86),(R (R Z7427 u92 92) u104 104),(R Z1154 u24 24)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z5714 u36 36),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u113 Z2955 113),(R Z6266 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4194 u84 84),(R (R Z6975 u92 92) u104 104),(R Z481 u12 12)⟩,⟨Z1323,(R (R (R Z5207 u84 84) u86 86) u126 126),(R Z7679 u92 92),Z1323⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5837 u126 126),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3127 63),(R Z6471 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z705,(R Z4500 u48 48),(R Z7114 u92 92),Z705⟩,⟨Z1508,(R Z5328 u86 86),Z7811,Z1508⟩,⟨(R u49 Z2515 49),(R Z6016 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,Z6612,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R Z6755 u68 68),(R u1 Z38 1)⟩,⟨Z926,(R Z4806 u106 106),Z7254,Z926⟩,⟨(R Z1865 u104 104),(R (R Z5571 u106 106) u126 126),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6175,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R Z6862 u68 68),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5127,Z7476,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5739 u48 48),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2995,(R Z6304 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z536 u12 12),(R Z4270 u86 86),(R Z7002 u104 104),(R Z536 u12 12)⟩,⟨Z1364,(R Z5235 u84 84),Z7719,Z1364⟩,⟨Z2300,(R Z5856 u126 126),Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z6508 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4552 u126 126),Z7136,(R u15 Z726 15)⟩,⟨Z1538,(R (R Z5363 u36 36) u86 86),Z7847,Z1538⟩,⟨(R u113 Z2538 113),Z6052,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3425,(R Z6643 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R Z6778 u68 68),(R u1 Z89 1)⟩,⟨Z973,(R Z4863 u36 36),Z7282,Z973⟩,⟨(R u102 Z1906 102),Z5626,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),Z6204,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z357,Z3915,Z6890,Z357⟩,⟨Z1280,(R Z5154 u36 36),Z7611,Z1280⟩,⟨Z2151,(R Z5774 u36 36),Z2151,Z2151⟩,⟨(R u127 Z3057 127),(R Z6402 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z4342 u106 106),Z7040,(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1405,(R (R (R Z5270 u36 36) u84 84) u106 106),(R Z7748 u104 104),Z1405⟩,⟨Z2347,(R Z5955 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z6547,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4642,Z7169,(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),(R (R Z5401 u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),Z6080,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z6676,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3737,(R Z6817 u68 68),(R (R Z165 u12 12) u36 36)⟩,⟨Z1049,(R Z4890 u48 48),Z7349,Z1049⟩,⟨Z1978,(R Z5666 u36 36),Z1978,Z1978⟩,⟨(R u88 Z2892 88),Z6231,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z426 1),Z4142,Z6921,(R u1 Z426 1)⟩,⟨Z1298,(R Z5179 u48 48),(R Z7648 u92 92),Z1298⟩,⟨Z2215,(R Z5820 u106 106),Z2215,Z2215⟩,⟨Z3094,Z6445,Z3094,Z3094⟩⟩,⟨⟨Z676,(R Z4420 u126 126),Z7073,Z676⟩,⟨Z1490,(R Z5301 u84 84),(R Z7778 u104 104),Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5992 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),Z6580,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4708 u126 126),Z7201,(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6112,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R Z6718 u68 68),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z6740 u68 68),(R u65 Z25 65)⟩,⟨Z886,(R (R Z4777 u84 84) u106 106),(R Z7237 u92 92),Z886⟩,⟨Z1801,(R Z5546 u36 36),Z1801,Z1801⟩,⟨(R Z2696 u84 84),Z6152,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z269 u38 38),Z3826,(R Z6844 u68 68),(R Z269 u38 38)⟩,⟨(R u88 Z1161 88),(R (R Z5081 u86 86) u106 106),(R Z7433 u92 92),(R u88 Z1161 88)⟩,⟨Z2084,Z5726,Z2084,Z2084⟩,⟨Z2965,Z6272,Z2965,Z2965⟩⟩,⟨⟨(R Z485 u12 12),(R Z4204 u84 84),Z6982,(R Z485 u12 12)⟩,⟨Z1333,(R Z5220 u84 84),(R Z7686 u92 92),Z1333⟩,⟨Z2273,(R (R Z5843 u48 48) u106 106),Z2273,Z2273⟩,⟨(R u127 Z3163 127),(R Z6476 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,(R Z4516 u36 36),Z7119,Z710⟩,⟨Z1512,(R (R Z5336 u48 48) u86 86),(R Z7822 u104 104),Z1512⟩,⟨(R u113 Z2526 113),(R Z6026 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,Z6619,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R Z6759 u68 68),(R u1 Z42 1)⟩,⟨Z940,Z4824,Z7262,Z940⟩,⟨(R (R Z1870 u68 68) u104 104),Z5579,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2745 113),(R Z6186 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R (R Z6866 u68 68) u104 104),(R u15 Z320 15)⟩,⟨Z1235,Z5136,(R Z7567 u92 92),Z1235⟩,⟨Z2139,(R (R Z5761 u36 36) u106 106),Z2139,Z2139⟩,⟨(R (R Z3014 u106 106) u126 126),Z6311,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4276 u36 36) u86 86),(R Z7016 u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1387,(R Z5244 u84 84),Z7727,Z1387⟩,⟨Z2317,(R Z5863 u48 48),Z2317,Z2317⟩,⟨(R u63 Z3239 63),Z6532,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4570 u36 36),Z7144,(R u15 Z732 15)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5372 u86 86) u126 126),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2544 49),Z6059,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R Z6652 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R Z6784 u68 68),(R u1 Z102 1)⟩,⟨Z980,(R (R Z4867 u36 36) u126 126),Z7289,Z980⟩,⟨Z1923,(R Z5636 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6210,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4002,Z6900,(R Z374 u24 24)⟩,⟨Z1286,Z5166,Z7626,Z1286⟩,⟨Z2155,(R (R Z5779 u36 36) u48 48),Z2155,Z2155⟩,⟨Z3068,Z6408,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),(R Z4356 u48 48),(R Z7046 u104 104),(R u15 Z622 15)⟩,⟨(R Z1418 u12 12),(R (R Z5274 u36 36) u84 84),(R Z7753 u104 104),(R Z1418 u12 12)⟩,⟨Z2358,(R Z5960 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3261 127),Z6552,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4656 u106 106),(R Z7176 u92 92),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),(R (R Z5412 u48 48) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z6088,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3521,Z6688,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3743,(R (R Z6821 u68 68) u92 92),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),(R (R Z4900 u48 48) u126 126),Z7358,(R Z1071 u86 86)⟩,⟨Z2002,(R (R Z5671 u36 36) u126 126),Z2002,Z2002⟩,⟨(R u88 Z2903 88),Z6242,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4150 u36 36),Z6933,(R u65 Z440 65)⟩,⟨Z1302,(R (R Z5189 u48 48) u126 126),(R Z7655 u92 92),Z1302⟩,⟨Z2223,(R Z5824 u48 48),Z2223,Z2223⟩,⟨Z3105,(R Z6450 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z689,Z4450,(R Z7095 u92 92),Z689⟩,⟨Z1494,(R (R Z5307 u48 48) u84 84),Z7783,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5998 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u126 126),Z6588,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4718 u48 48) u126 126),Z7218,(R u79 Z792 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5499 u48 48),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2654,Z6127,Z2654,Z2654⟩,⟨Z3572,(R Z6722 u68 68),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35710 ok35710)
