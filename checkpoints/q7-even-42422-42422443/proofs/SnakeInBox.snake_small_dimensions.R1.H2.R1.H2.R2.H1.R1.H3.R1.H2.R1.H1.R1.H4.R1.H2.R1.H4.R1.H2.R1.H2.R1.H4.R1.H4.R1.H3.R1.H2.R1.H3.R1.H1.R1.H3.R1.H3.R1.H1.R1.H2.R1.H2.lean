import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s27175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214463729688) (lf 57349) (lf 57349)) (node (lf 10994736881380318601250) (lf 123153356161048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 50033618231379) (lf 7231952413996934955016) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 8560090982201348735014) (lf 16577880243) (lf 16577880243))) (node (node (lf 109960827576454) (lf 900827139937992756) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325524332597) (lf 963865983540953134) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426865737) (lf 11140382732) (lf 66526426865737) (lf 66526426865737)) (node (lf 115457138689183988937637950) (lf 7453367412465659838520) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771907383428) (lf 1008919579315667022) (lf 85771907383428) (lf 85771907383428)) (node (lf 67624059232299) (lf 963875881427320896) (lf 67624059232299) (lf 67624059232299)) (node (lf 1153045214564942040) (lf 7231871355800711905300) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 8707836088069808390212) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 79172890951696) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 1044943972181205062) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080992019110461640) (lf 1044926379994693668) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490145))) (node (node (node (lf 1335435) (lf 131952334995480) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 7084387479601361141788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 7748515291257270468616) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 7748515307749944885286) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 1008913531129298998) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 864790090139303988) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 115454224334860) (lf 67626072694811) (lf 67626072694811)) (node (lf 8658034753) (lf 127555697705016) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759301653) (lf 1080981569252753494) (lf 31337759301653) (lf 31337759301653)) (node (lf 1423172670715232284) (lf 1080973869785677896) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 1892547) (lf 101165002326036) (lf 1892547) (lf 1892547)) (node (lf 3506487) (lf 134153975529546) (lf 3506487) (lf 3506487))) (node (node (lf 2214797329) (lf 85769960259608) (lf 2214797329) (lf 2214797329)) (node (lf 128106595147973) (lf 909801896485683208) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 972878680487821348) (lf 15772246187) (lf 15772246187)) (lf 3178869))) (node (node (node (lf 10000343173) (lf 107212853379100) (lf 10000343173) (lf 10000343173)) (node (lf 1581201) (lf 8043708243428550230044) (lf 1581201) (lf 1581201)) (node (lf 64327135043605) (lf 134149546344456) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 8707908129171172032550) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224996691971784712) (lf 1080966176089964602) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 8855419039062914973748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 14496235532) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 14496235580) (lf 3383707) (lf 3383707))) (node (node (lf 10537361547) (lf 702640708586242064) (lf 10537361547) (lf 10537361547)) (node (lf 17248559289) (lf 1080981566367072342) (lf 17248559289) (lf 17248559289)) (node (lf 7315693605) (lf 8707745989688981749780) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 134155183489116) (lf 3162439) (lf 3162439))) (node (node (lf 417827) (lf 864791188308672536) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 8559955857719852957704) (lf 6107553867) (lf 6107553867)) (node (lf 16175194347) (lf 1044942872669356068) (lf 16175194347) (lf 16175194347)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 878307492130979886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273753084066) (lf 7084360467899201519662) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061472918) (lf 909808493555515404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846266589) (lf 1062947375842558002) (lf 16846266589) (lf 16846266589))) (node (node (lf 14161436819) (lf 107215269593152) (lf 14161436819) (lf 14161436819)) (node (lf 3825639449) (lf 981886979388637242) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 1099008059235991564) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 8117477227315245695044) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 7084360451406527102992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125357748953282) (lf 127556167467044) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257863) (lf 8117540251321749930004) (lf 15638257863) (lf 15638257863)) (lf 3359063)) (node (node (lf 8486322024707295297670) (lf 1080973869248479256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628101) (lf 6789149491433807593480) (lf 7315628101) (lf 7315628101)) (node (lf 132507192107241) (lf 1098993765584617508) (lf 132507192107241) (lf 132507192107241)) (lf 927848735286345744)))) (node (node (node (node (lf 155659) (lf 105557411520536) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 7600842270470639566876) (lf 11745452171) (lf 11745452171)) (node (lf 102157552558725185994768402) (lf 8117396129536604045320) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 101166210285606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 1008905283517022260) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 8265105211006091182126) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287234073) (lf 11945787404) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105567) (lf 8117450199120411656248) (lf 2105567) (lf 2105567))) (node (node (lf 98966516703364) (lf 117658683621460) (lf 98966516703364) (lf 98966516703364)) (node (lf 138001260109995) (lf 1008911877701107776) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564909216) (lf 8560036929110215540756) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244331) (lf 9003002007648207601732) (lf 3244331) (lf 3244331))) (node (node (lf 1269903) (lf 1080943083460100112) (lf 1269903) (lf 1269903)) (node (lf 1646665) (lf 14496292952) (lf 1646665) (lf 1646665)) (node (lf 131957033582792) (lf 11408850980) (lf 131957033582792) (lf 131957033582792)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 783715955829489692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 7600923335263932383260) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 9002893888271801679880) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 9002893904764476096550) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 107214598504502) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 8855301945472603127860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 972885277557686284) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 9002956965054864048184) (lf 2105585) (lf 2105585))) (node (node (lf 48932092846101) (lf 1008926174237950042) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 963883578008715342) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 9002839851673342902292) (lf 1925283) (lf 1925283)) (node (lf 3277117) (lf 8707908148962381332554) (lf 3277117) (lf 3277117))) (node (node (lf 6509830161) (lf 963865983540641816) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147913) (lf 1044909887320064008) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177963) (lf 1098979471933243428) (lf 16175177963) (lf 16175177963)) (lf 3424633))) (node (node (node (lf 2617319431) (lf 981891931620196380) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 981870486714220572) (lf 131954281660560) (lf 131954281660560)) (node (lf 47834326425623) (lf 8560262102494514708488) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255332411) (lf 107763548586026) (lf 8255332411) (lf 8255332411))) (node (node (lf 87970662170760) (lf 900827140743299136) (lf 87970662170760) (lf 87970662170760)) (node (lf 3825655861) (lf 1080962874669400116) (lf 3825655861) (lf 3825655861)) (node (lf 6241869909) (lf 16375513100) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 16375513148) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 837748699420622864) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 860285394489851912) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 8560199058696801173524) (lf 15906709733) (lf 15906709733)) (node (lf 3424585) (lf 8117540285406610391122) (lf 3424585) (lf 3424585))) (node (node (lf 3557072901) (lf 864793387331960856) (lf 3557072901) (lf 3557072901)) (node (lf 120410416439435) (lf 765686706262540296) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 1044943972181000228) (lf 16040943791) (lf 16040943791)) (lf 734172510832263184))) (node (node (node (lf 1140924421) (lf 963877534318641198) (lf 1140924421) (lf 1140924421)) (node (lf 1482805) (lf 8855247898978539700270) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 93461307228172) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443613405) (lf 127555295051826) (lf 16443613405) (lf 16443613405))) (node (node (lf 29139004497941) (lf 963880284506996808) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120705081) (lf 8265042170506912530496) (lf 8120705081) (lf 8120705081)) (node (lf 1843423) (lf 81367887282196) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 118760409858116) (lf 3490077) (lf 3490077))) (node (node (lf 87971467575444) (lf 8264952072126085890064) (lf 87971467575444) (lf 87971467575444)) (node (lf 125357547602052) (lf 1044940128319766570) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 8560280123490093989908) (lf 16577781959) (lf 16577781959)) (lf 3178841)) (node (node (lf 3825524745) (lf 1008919572671741976) (lf 3825524745) (lf 3825524745)) (node (lf 1695823) (lf 7969741112153366380552) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 1098997064119549988) (lf 17248952557) (lf 17248952557)) (lf 981874338628845584)))) (node (node (node (node (lf 1204357) (lf 109964249595928) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 810733700471226396) (lf 15771984011) (lf 15771984011)) (node (lf 133605361377491) (lf 882780298319200264) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 8707691956389057855526) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624500363) (lf 864791194952532022) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 7084369478396991160372) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 12348489740) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023663) (lf 108863999754296) (lf 2023663) (lf 2023663))) (node (node (lf 3691175955) (lf 123156241842260) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998078634) (lf 1080973869248577608) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106994141370981130044981282) (lf 801722101559345172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457327) (lf 118760544075846) (lf 3457327) (lf 3457327))) (node (node (lf 1564823) (lf 864776894657298456) (lf 1564823) (lf 1564823)) (node (lf 57730333745223) (lf 15838576735) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742763) (lf 11945787428) (lf 7315742763) (lf 7315742763)) (lf 3244397))) (node (node (node (lf 2483101701) (lf 878301993364799516) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 8265006121918684200988) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076869) (lf 111059801817096) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 127554489745446) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 927848738104918074) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 927840487338524724) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1098986069003108364) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 8560280143281303289912) (lf 17248821441) (lf 17248821441))) (node (node (lf 84628054252196339615170568) (lf 119857707155546) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564847) (lf 117655797940308) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 1044916484390223892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 127557442535506) (lf 3440961) (lf 3440961))) (node (node (lf 15100813469) (lf 864790088797028376) (lf 15100813469) (lf 15100813469)) (node (lf 128107668906121) (lf 6567707497755597504520) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974509) (lf 118753161871396) (lf 1974509) (lf 1974509)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 1080971123422527516) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 8043744272225569259548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415315) (lf 8707908112678497615880) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056411) (lf 8117540263416377835562) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 963877535526600768) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 8855337975369133785142) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 990910671452045324) (lf 53332555767837) (lf 53332555767837)) (node (lf 3457297) (lf 1044953867785797692) (lf 3457297) (lf 3457297))) (node (node (lf 8043618171440365453450) (lf 981863889643962384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 1044909887320743944) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 127553281785876) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 9003056058540317540434) (lf 3457359) (lf 3457359))) (node (node (lf 3691372583) (lf 105558753935384) (lf 3691372583) (lf 3691372583)) (node (lf 1053962173196812426) (lf 9127100424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 1062960569982205988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 810737552788455440))) (node (node (node (lf 4899151881) (lf 1008913530592428078) (lf 4899151881) (lf 4899151881)) (node (lf 64325255864371) (lf 864786791604420654) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769431) (lf 107756703219724) (lf 66526963769431) (lf 66526963769431)) (node (lf 137455329968348) (lf 9002983983354093436978) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 83417800140907063963435012) (lf 1080973874818842696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565532897460) (lf 8855365002464456196160) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843297) (lf 945837291111481364) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 134153572876356) (lf 3440927) (lf 3440927))) (node (node (lf 120957017759892) (lf 819734305072136208) (lf 120957017759892) (lf 120957017759892)) (node (lf 98531217785703672605851654) (lf 12819300408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 765703198936973348) (lf 1908841) (lf 1908841)) (lf 3473755)) (node (node (lf 7046897701) (lf 123151745450008) (lf 7046897701) (lf 7046897701)) (node (lf 131405532717199) (lf 9002758780282980319240) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 1099008059235991588) (lf 7852679251) (lf 7852679251)) (lf 1080953530431176720)))) (node (node (node (node (lf 1204359) (lf 117660831105048) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 810733702887145500) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 1044909887320457224) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662517) (lf 972868784883204134) (lf 16443662517) (lf 16443662517))) (node (node (lf 9887580933094851559428) (lf 107214598209590) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101167217918100) (lf 8264979113515059462196) (lf 101167217918100) (lf 101167217918100)) (node (lf 123159866687688) (lf 1062950674377408524) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445859000902036996286) (lf 8707773031077955321912) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642899) (lf 13087211604) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 963880279473832008) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 8707664924895688933396) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 118760812511306) (lf 3326259) (lf 3326259))) (node (node (lf 2214830105) (lf 963856087935844376) (lf 2214830105) (lf 2214830105)) (node (lf 48933166948361) (lf 747672307484426248) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 101159096746020) (lf 16040943819) (lf 16040943819)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 900809546141335580) (lf 4630618117) (lf 4630618117)) (node (lf 1433745) (lf 8265042150715703230492) (lf 1433745) (lf 1433745)) (node (lf 64327403610133) (lf 118756383326216) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305946681) (lf 8117540261217354580006) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 963877535123947578) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 98964100251700) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 990902974870536204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 1098986069003108412) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 123156242038880) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 123153356161108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 7748515297854340235284) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 127557845188696) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 981883680853491736) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8560262138234951729288) (lf 81372987424776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211047) (lf 909834881834975268) (lf 7584211047) (lf 7584211047)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 819750800632234030) (lf 13355835527) (lf 13355835527)) (node (lf 133602945179827) (lf 981870488727535644) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415255) (lf 801722100888010764) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846250171) (lf 9002839868166017318962) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 1008913531800387648) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 8265006138411358617658) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 1044956066809085964) (lf 123709890977949) (lf 123709890977949)) (node (lf 3277077) (lf 108864805060676) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 6641530507245635469328) (lf 51129237020685) (lf 51129237020685)) (node (lf 5704851525) (lf 105015708942372) (lf 5704851525) (lf 5704851525)) (node (lf 7047274567) (lf 8117513229723985657876) (lf 7047274567) (lf 7047274567)) (node (lf 3277139) (lf 8707908158857985982556) (lf 3277139) (lf 3277139))) (node (node (lf 819750800901554310) (lf 105561169854488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5033730061) (lf 1062924286098178056) (lf 5033730061) (lf 5033730061)) (node (lf 1657386792662171752) (lf 15570108452) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 837759150552727568))) (node (node (node (lf 79174032212100) (lf 107214061633582) (lf 79174032212100) (lf 79174032212100)) (node (lf 29140480991253) (lf 8855337970971087274030) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882073) (lf 127550328438796) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056879) (lf 972878680487854136) (lf 1056879) (lf 1056879))) (node (node (lf 83418980840616371656237060) (lf 963883583041880142) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12886417588) (lf 1080969471202066496) (lf 12886417588) (lf 12886417588)) (node (lf 12987084341976450695200) (lf 1062930883167944724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178789) (lf 8707809066472044118084) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 900799095949033488) (lf 221199) (lf 221199)) (node (lf 113812943986823) (lf 13154115652) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584161865) (lf 882796790993436708) (lf 7584161865) (lf 7584161865)) (lf 3375457)) (node (node (lf 1333122668064702472) (lf 1080981565829988376) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1071978770998050958) (lf 7969795155348894924808) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 8560054953404329705510) (lf 16846332147) (lf 16846332147)) (lf 89620666875928))))) (node (node (node (node (node (lf 90117) (lf 100066497314840) (lf 90117) (lf 90117)) (node (lf 10994736874783047434250) (lf 131949449314328) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834460741651) (lf 101164197019656) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315731) (lf 9002812839971183280166) (lf 16846315731) (lf 16846315731))) (node (node (lf 109960827576452) (lf 927848737702264884) (lf 109960827576452) (lf 109960827576452)) (node (lf 31339638464533) (lf 1008901980485746734) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972287513) (lf 972868784883023884) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105595) (lf 107764488110136) (lf 2105595) (lf 2105595))) (node (node (lf 98966516703378) (lf 1080977171206242382) (lf 98966516703378) (lf 98966516703378)) (node (lf 94905178124558541550665754) (lf 8855419045659984740416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714764448) (lf 91269397528596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326245) (lf 9002983993249698086980) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 8265105194513416765456) (lf 1319055) (lf 1319055)) (node (lf 8486430125394151096454) (lf 13556768842) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957033582820) (lf 1062940778772611108) (lf 131957033582820) (lf 131957033582820)) (lf 3514795))) (node (node (node (lf 1597579) (lf 131954482479128) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 8264979100320919928860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 7969876220142187741192) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 7969876236634862157862) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 1080963977066709046) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 7896071253637961613364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104575551798932480008470554) (lf 127550328635404) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8657969249) (lf 129754720993336) (lf 8657969249) (lf 8657969249))) (node (node (lf 48929945346069) (lf 1080981571400237142) (lf 48929945346069) (lf 48929945346069)) (node (lf 532543) (lf 1008919572671791182) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 7748461254658811691028) (lf 1892515) (lf 1892515)) (node (lf 3522871) (lf 8117513259410799607882) (lf 3522871) (lf 3522871))) (node (node (lf 4362346521) (lf 810743593928343576) (lf 4362346521) (lf 4362346521)) (node (lf 110514274869385) (lf 9126903816) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 990893079265738788) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277173))) (node (node (node (lf 13221568645) (lf 963859940924637212) (lf 13221568645) (lf 13221568645)) (node (lf 1974465) (lf 8855364982673246896156) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400632852) (lf 7969939270536971042824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643491687329514818043960) (lf 9003056034351061729318) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1224996691971768328) (lf 1080971125435793466) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 981883682867068980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 14764703756) (lf 53332555817045) (lf 53332555817045)) (node (lf 3211529) (lf 14764703804) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 783705503086870544) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119008) (lf 1080983765390327898) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 9002893894868871446548) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 129757942218856) (lf 3211591) (lf 3211591))) (node (node (lf 1368227) (lf 900819985864507416) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 8707529810309797806088) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 1062957271447273508) (lf 16175194343) (lf 16175194343)) (lf 3539327))) (node (node (node (lf 1122313) (lf 927848737299611694) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 810743596075876398) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 9932275724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985325) (lf 1098976173398392882) (lf 17248985325) (lf 17248985325))) (node (node (lf 7748434236364146507923) (lf 109956800512035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 1008908577555513402) (lf 8120639541) (lf 8120639541)) (node (lf 778331) (lf 747678904554389524) (lf 778331) (lf 778331)) (node (lf 3490073) (lf 8707773037675025088580) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 7379508356586416799760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 109964384813188) (lf 801731999512805414) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638257831) (lf 8560262109091584475156) (lf 15638257831) (lf 15638257831)) (lf 3408215)) (node (node (lf 3825524773) (lf 109959216431128) (lf 3825524773) (lf 3825524773)) (node (lf 6241689613) (lf 747672308961034248) (lf 6241689613) (lf 6241689613)) (node (lf 16175194349) (lf 990910671452045348) (lf 16175194349) (lf 16175194349)) (lf 107212048072720)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564055535640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 783712102706954268) (lf 15772016811) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 8560117987306438590472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 7748461264554416341030) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 1080962877555081268) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299813) (lf 963865985822670894) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769369) (lf 101159096745996) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105535) (lf 8560172056890246201400) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 117660831105108) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 1080969471739166784) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 8707610881700160389140) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 8707908145663846449220) (lf 3309867) (lf 3309867))) (node (node (lf 1564827) (lf 810733698323546136) (lf 1564827) (lf 1564827)) (node (lf 48933166964805) (lf 14967046232) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033566408) (lf 1044928579017981988) (lf 131957033566408) (lf 131957033566408)) (lf 3309923))) (node (node (node (lf 1089541) (lf 878297595318222876) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 864776895999770652) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 108860778528776) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 108862791794726) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 864793393975787578) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 864790092555223092) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 990899676335603724) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105569) (lf 8117540271112959230008) (lf 2105569) (lf 2105569))) (node (node (lf 48932092846089) (lf 1008926176385433690) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581247) (lf 1008919574282502222) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 882786895388966932) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 9003074068540780544074) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 1008901980485435416) (lf 6510092321) (lf 6510092321)) (node (lf 128107668906181) (lf 1062924286097981448) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175177963) (lf 107756703416356) (lf 16175177963) (lf 16175177963)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 1008895937198424092) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1008892084881096732) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 8707836055084459556872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 8560172049193664806954) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 927848738507571264) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 7379562420672666271798) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294557) (lf 972892974139195404) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375377) (lf 1044950569250865212) (lf 3375377) (lf 3375377))) (node (node (lf 12550627467) (lf 864770297587499024) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 860288693024784392) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 8707773011286746021908) (lf 16443580645) (lf 16443580645)) (node (lf 3162443) (lf 8707836095766389784658) (lf 3162443) (lf 3162443))) (node (node (lf 6778429477) (lf 102262634922008) (lf 6778429477) (lf 6778429477)) (node (lf 1053962173398212802) (lf 801715503818375176) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 13556596772) (lf 16040911055) (lf 16040911055)) (lf 878287698908119056))) (node (node (node (lf 1677860873) (lf 981880387217866798) (lf 1677860873) (lf 1677860873)) (node (lf 33538930286643) (lf 810743598491795502) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882133) (lf 97859890610188) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754267570412) (lf 134152364916786) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 46731190542357) (lf 981894683016511560) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023577) (lf 8855337980866691924032) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 882786895388770324) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 120959433146436) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084564) (lf 8855247882485865283600) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 11946156082) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9003001981259928535060) (lf 16577781927) (lf 16577781927)) (lf 3359067)) (node (node (lf 7046897703) (lf 113257751363608) (lf 7046897703) (lf 7046897703)) (node (lf 12322920488879339945998) (lf 8117315064743311228936) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 1044956066809085988) (lf 17248952553) (lf 17248952553)) (lf 981891930814890000)))) (node (node (node (node (lf 1335429) (lf 113262784528408) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 7896017197248293535772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 9127297032) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724918087124272316468) (lf 9002839861568947552294) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 909820593553129611) (lf 878307492667850806) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134702591025331) (lf 8043600170231632674868) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159866687688) (lf 972878680487821324) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023615) (lf 111063023042616) (lf 2023615) (lf 2023615))) (node (node (lf 3691175943) (lf 123158389325908) (lf 3691175943) (lf 3691175943)) (node (lf 1126004372998078618) (lf 109959216529480) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 97866467393556) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 127556637229126) (lf 3506479) (lf 3506479))) (node (node (lf 1564815) (lf 900805692213133336) (lf 1564815) (lf 1564815)) (node (lf 48933166964745) (lf 16375513183) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 972875381952888868) (lf 7181262891) (lf 7181262891)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 837759151358033948) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971431) (lf 8855301932278463594524) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 7969903241739952013320) (lf 64327672078421) (lf 64327672078421)) (node (lf 1112522164304265398) (lf 129753513033766) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892968591) (lf 102265520816186) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 981883680853753908) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 13288128524) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 13153894460) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107210760) (lf 119859854639194) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1581121) (lf 1008926169741606996) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1098959680723976212) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 129756465823826) (lf 3473729) (lf 3473729))) (node (node (lf 12953329809) (lf 900818886352863256) (lf 12953329809) (lf 12953329809)) (node (lf 1044953874296258756) (lf 6789068426640514777096) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941733) (lf 120952453562404) (lf 1941733) (lf 1941733)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 89620667629596) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 8855401011470265925660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748119) (lf 9003056017858387312648) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 9003056036550084984874) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 981890282822516800) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 900819989085880374) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 1044953867785797644) (lf 6510321693) (lf 6510321693)) (node (lf 3490065) (lf 1098997064119550012) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 1008885487810838544) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 778252) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 129752305074196) (lf 16443547845) (lf 16443547845)) (node (lf 3490127) (lf 8560280160873489334360) (lf 3490127) (lf 3490127))) (node (node (lf 3154436103) (lf 963875879145439256) (lf 3154436103) (lf 3154436103)) (node (lf 8634058124478159274122) (lf 972852292208590856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 14093533220) (lf 1974385) (lf 1974385)) (lf 878300893047848976))) (node (node (node (lf 79791760533807327459983364) (lf 1080959579020197934) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538661834789) (lf 8265006131814288850990) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348761) (lf 111055640756236) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753864851676) (lf 9003056040948131495986) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 83418980840616371656237074) (lf 109962102505544) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 105565532897460) (lf 927847084408291392) (lf 105565532897460) (lf 105565532897460)) (node (lf 12987084341976450695256) (lf 972858889278357524) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3473695) (lf 7969939303522319876164) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 8265006115321614434320) (lf 270359) (lf 270359)) (node (lf 98531217821732469624815622) (lf 12348809272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032807) (lf 801731996492808228) (lf 8121032807) (lf 8121032807)) (lf 3490139)) (node (node (lf 7046733833) (lf 131948912214040) (lf 7046733833) (lf 7046733833)) (node (lf 131405532684431) (lf 93467615510536) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 6567806593440074252326) (lf 7852679219) (lf 7852679219)) (lf 1080971122617221136)))) (node (node (node (node (lf 1335431) (lf 119857706909720) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 7084369465202851627036) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 1098953083654209544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443547829) (lf 1044926379994873894) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973579) (lf 981884785264377910) (lf 1140973579) (lf 1140973579)) (node (lf 134152768102578) (lf 837768494790950964) (lf 134152768102578) (lf 134152768102578)) (node (lf 15034163400) (lf 1098979471933243404) (lf 15034163400) (lf 15034163400)) (node (lf 2105473) (lf 115461069619256) (lf 2105473) (lf 2105473))) (node (node (lf 12282159239) (lf 981902377450422358) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 8855419050058031251528) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 9002812830075578630164) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 120959835799626) (lf 3359031) (lf 3359031))) (node (node (lf 2214830097) (lf 981870486713761816) (lf 2214830097) (lf 2214830097)) (node (lf 57729259970569) (lf 74770817318920) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 882806686598234148) (lf 16040943787) (lf 16040943787)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 900827138327379996) (lf 2483200005) (lf 2483200005)) (node (lf 1974447) (lf 8855337961075482624028) (lf 1974447) (lf 1974447)) (node (lf 64327672045637) (lf 120955406614536) (lf 64327672045637) (lf 64327672045637)) (node (lf 66527500640313) (lf 8560262118987189125158) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035172900632860393480) (lf 981891933633462330) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 8265105214304626065460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1062960569982205964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 13556596796) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 123158389522528) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 131949449314388) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 7969876226739257507860) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 129756868477016) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 1008905279020367896) (lf 1335331) (lf 1335331)) (node (lf 1044953874296258696) (lf 7748299118475156291592) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584211023) (lf 13153894436) (lf 7584211023) (lf 7584211023)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 878301994572759086) (lf 11208417415) (lf 11208417415)) (node (lf 133602810945683) (lf 8855446047466539712540) (lf 133602810945683) (lf 133602810945683)) (node (lf 9076798002144061571270) (lf 828743699054886924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 11945869362) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 1080969474624847936) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 864793391090106426) (lf 4362543157) (lf 4362543157)) (node (lf 14832853149) (lf 1062970465587003404) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 111063828348996) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569877) (lf 702640712344371216) (lf 51131384569877) (lf 51131384569877)) (node (lf 6778691653) (lf 12818284580) (lf 6778691653) (lf 6778691653)) (node (lf 6912794663) (lf 8560235087493820203028) (lf 6912794663) (lf 6912794663)) (node (lf 3293523) (lf 9003056064037875679324) (lf 3293523) (lf 3293523))) (node (node (lf 1035927981531652258) (lf 109956800512024) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628107) (lf 1098953083654012936) (lf 7315628107) (lf 7315628107)) (node (lf 1657395039200723052) (lf 15838576676) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 864780748316999696))) (node (node (node (lf 900799099506311300) (lf 878301994975412276) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412517) (lf 900815591039369262) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332425) (lf 129749620129804) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007727) (lf 990893079265771576) (lf 1007727) (lf 1007727))) (node (node (lf 99516339626131) (lf 981897979403911246) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 105561170018368) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 1098959680723779604) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195173) (lf 9002956971651933814852) (lf 3195173) (lf 3195173))) (node (node (lf 188431) (lf 8855337954478412857360) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 1044942878508122180) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032777) (lf 11140382756) (lf 8121032777) (lf 8121032777)) (lf 3408225)) (node (node (lf 1400875) (lf 117655797940248) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 8560090965708674318344) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 801731997163995174) (lf 16443662547) (lf 16443662547)) (lf 107212852920344))))) (node (node (node (node (node (lf 155653) (lf 107214597963800) (lf 155653) (lf 155653)) (node (lf 10994736881380117200906) (lf 6641611578635998052380) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 7748461248061741924360) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 828753594928267302) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 107214463991860) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864357) (lf 1080959575597416494) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426865689) (lf 1044926379994693644) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105591) (lf 7748515317645549535288) (lf 2105591) (lf 2105591))) (node (node (lf 98966046916740) (lf 1080977173353726030) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550600218) (lf 981890279936835648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005191840) (lf 7748380189865518874644) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424553) (lf 8560280149878373056580) (lf 3424553) (lf 3424553))) (node (node (lf 1564833) (lf 963849493148254224) (lf 1564833) (lf 1564833)) (node (lf 8486466154191170060422) (lf 1044946177043005514) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 1098969576328445988) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539297))) (node (node (node (lf 1335443) (lf 10939727896) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 8855274910680699322396) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 8117450172732132589576) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896951) (lf 8560172046994641551398) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956875) (lf 1080971125167358006) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 8043645206227906461748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 909834881834975244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 134152767569976) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 117658683899990) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 1080977167783460942) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 7969822183543728963604) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 8707836091368343273546) (lf 3359035) (lf 3359035))) (node (node (lf 6509830169) (lf 864786790262095896) (lf 6509830169) (lf 6509830169)) (node (lf 128107668906183) (lf 972852292208394248) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 1044936275599491108) (lf 1941613) (lf 1941613)) (lf 3309941))) (node (node (node (lf 13221666949) (lf 963877533110681628) (lf 13221666949) (lf 13221666949)) (node (lf 1974417) (lf 927827293198991388) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 9002956938666584981512) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 101166478721066) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956873) (lf 102265521111098) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 8855446060660679245876) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 15570108428) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 15570108476) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 810727101253746704) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1080987063925211232) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 111060607123476) (lf 7852564517) (lf 7852564517)) (node (lf 3260743) (lf 134155988795496) (lf 3260743) (lf 3260743))) (node (node (lf 1400995) (lf 100061195714584) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 9002677715489687502856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 1098986069003108388) (lf 16175194319) (lf 16175194319)) (lf 109964249595939))) (node (node (node (lf 1140924423) (lf 95668451049518) (lf 1140924423) (lf 1140924423)) (node (lf 8929061900174174208146) (lf 8043591159733843034158) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 1044916484389896204) (lf 1777753) (lf 1777753)) (node (lf 17248985309) (lf 107764085456946) (lf 17248985309) (lf 17248985309))) (node (node (lf 1220629) (lf 109962102210632) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 1080966172667183162) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 801722100888141844) (lf 778327) (lf 778327)) (node (lf 3522841) (lf 9002920942854914785348) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230805) (lf 810727103401459728) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 12819152934) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 8707836061681529323540) (lf 16040911047) (lf 16040911047)) (lf 3424599)) (node (node (lf 2617548809) (lf 113255335444504) (lf 2617548809) (lf 2617548809)) (node (lf 7315431437) (lf 7231871349203642138632) (lf 7315431437) (lf 7315431437)) (node (lf 16175194345) (lf 1044953867785797668) (lf 16175194345) (lf 16175194345)) (lf 963859940119330832)))) (node (node (node (node (lf 1106053) (lf 105557613084696) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 7084360458003596869660) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020455122562727954) (lf 8707691939896383438856) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159701) (lf 7969822193439333613606) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11476885643) (lf 1080971125033140276) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 1008901982096457774) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426767385) (lf 882806686598234124) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056439) (lf 8707746009480191049784) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 119857706909780) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 963880277192114248) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 9002758786880050085908) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 9003056050843736145988) (lf 3359023) (lf 3359023))) (node (node (lf 1826971) (lf 819740897712504856) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 14764728412) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 828760191729549348) (lf 1925227) (lf 1925227)) (lf 3342691))) (node (node (node (lf 872488965) (lf 810737553593761820) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 7896071240443822080028) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 7969885227341442498568) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 111061815083046) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 878307492936286266) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 8265042163909842763828) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 1044942872669356044) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105537) (lf 8560262128882793775160) (lf 2105537) (lf 2105537))) (node (node (lf 84626873552489231146975240) (lf 1080983768276009050) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 1008923970718318676) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 9932603412) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 118761349382226) (lf 3375425) (lf 3375425))) (node (node (lf 10805813393) (lf 95665565057048) (lf 10805813393) (lf 10805813393)) (node (lf 119310502109321) (lf 666607514057605128) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941739) (lf 111055640952868) (lf 1941739) (lf 1941739)) (lf 3506553))) (node (node (node (lf 4765048839) (lf 1008913529384468508) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 1080949679992766492) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 8560280116893024223240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056435) (lf 118758665027626) (lf 2056435) (lf 2056435))) (node (node (lf 5570207763) (lf 107215269298240) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 864791189650931766) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869853) (lf 990907372917112844) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 1098993765584617532) (lf 3408145) (lf 3408145))) (node (node (lf 14698111115) (lf 79170474541072) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 9127583752) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 118757188632596) (lf 15638241477) (lf 15638241477)) (node (lf 3359055) (lf 9002984000946279481426) (lf 3359055) (lf 3359055))) (node (node (lf 10773348927598900822020) (lf 900825483422728216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 981897982089117834) (lf 828737101985251336) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 972888576092618788) (lf 16040911023) (lf 16040911023)) (lf 783715955024183312))) (node (node (node (lf 40133852274697) (lf 981891932828155950) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579237) (lf 819750795330633774) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603545) (lf 101158828146700) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754267570396) (lf 7969939293626715226162) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 46732801155093) (lf 1008916280780783688) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 900825486644019264) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 909808493555646484) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 127556503011396) (lf 3359007) (lf 3359007))) (node (node (lf 120957017759898) (lf 810727105817378832) (lf 120957017759898) (lf 120957017759898)) (node (lf 98531217821735768226848834) (lf 1044940128856637490) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 8707908119275567382548) (lf 15503777959) (lf 15503777959)) (lf 3391835)) (node (node (lf 7046750217) (lf 117653516222488) (lf 7046750217) (lf 7046750217)) (node (lf 131405532717255) (lf 8560036922513145774088) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 1062977062656868388) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1008895936393117712)))) (node (node (node (node (lf 1597573) (lf 13086916632) (lf 1597573) (lf 1597573)) (node (lf 1941675) (lf 8264952078723155656732) (lf 1941675) (lf 1941675)) (node (lf 981902380672499858) (lf 972852292208787464) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434528969722038816768052) (lf 882796790993616934) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1946263563) (lf 900827140072210486) (lf 1946263563) (lf 1946263563)) (node (lf 134702322573461) (lf 8264961099116549947444) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034163414) (lf 990893079265738764) (lf 15034163414) (lf 15034163414)) (node (lf 1958111) (lf 7969903268128231079992) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 131954482479188) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 8265105225299742343240) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925349) (lf 7969795161945964691476) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 9003056051943247773766) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627507527822) (lf 927827290380009496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 666607512983797768) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1044932977064558628) (lf 16040960235) (lf 16040960235)) (lf 3375473))) (node (node (node (lf 1409392645) (lf 864780749122306076) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 864776898415689756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 8560199052099731406856) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077785) (lf 134151559610406) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7600842263877932630150) (lf 107214866645050) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 1008905279020630068) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855771) (lf 13556596748) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 990899676335603772) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252200188107194376) (lf 1080987066810892384) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806208975238779568160) (lf 1080983764853276756) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 7453367392674450538516) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 134154512400466) (lf 3506497) (lf 3506497))) (node (node (lf 15100813457) (lf 98961684070424) (lf 15100813457) (lf 15100813457)) (node (lf 972888033719779464) (lf 666607515668217864) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 127550328635428) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 107212853674012) (lf 13355786375) (lf 13355786375)) (node (lf 102816619602099) (lf 8265123215508996046876) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415303) (lf 81366276538380) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 828760191998033970) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 981891934036115520) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 1080963973643927606) (lf 3825655833) (lf 3825655833)) (node (lf 6241820701) (lf 1062968266563715084) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 1099005860212703292) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025421) (lf 1080943082922508304) (lf 33537051025421) (lf 33537051025421)) (node (lf 1728707) (lf 9932890132) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 134150351650836) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3539279) (lf 9003002018643323879512) (lf 3539279) (lf 3539279))) (node (node (lf 100617059360903) (lf 1008911876090232856) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738821) (lf 990866690986508296) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323242088) (lf 14496235556) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 819744752043212816))) (node (node (node (lf 110510650499207) (lf 1080971124630487086) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538661834773) (lf 864786794020339758) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882121) (lf 294924) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056891) (lf 882806686598266936) (lf 1056891) (lf 1056891))) (node (node (lf 83418980840614172431630340) (lf 109964249989192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416630964) (lf 963875879145603136) (lf 12416630964) (lf 12416630964)) (node (lf 12986944728738600517664) (lf 990873288056274964) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490079) (lf 8117513256112264724548) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 8855301925681393827856) (lf 270351) (lf 270351)) (node (lf 118211393167559) (lf 778300) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 828753594659684388) (lf 66528037642313) (lf 66528037642313)) (lf 3539291)) (node (node (lf 7046897673) (lf 8053751832) (lf 7046897673) (lf 7046897673)) (node (lf 1071978770998051014) (lf 8560054936911655288840) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 765703200144965670) (lf 7718199347) (lf 7718199347)) (lf 89619862323216)))) (node (node (node (node (lf 1597575) (lf 123156241842200) (lf 1597575) (lf 1597575)) (node (lf 11142112669538808283150) (lf 819740899725983772) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133264076883) (lf 7305793433487435923464) (lf 51133264076883) (lf 51133264076883)) (node (lf 134706416615604) (lf 1098969576328626214) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1140973575) (lf 981891933365026870) (lf 1140973575) (lf 1140973575)) (node (lf 134152566751380) (lf 7379562419573154644020) (lf 134152566751380) (lf 134152566751380)) (node (lf 1794139) (lf 107756703416332) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 118759604551736) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642887) (lf 981902379597906006) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 8855446071655795523656) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 828743699323617300) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 127556905664586) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 1008892084880637976) (lf 4362346525) (lf 4362346525)) (node (lf 12101532535098123517960) (lf 882780298318807048) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16846250187) (lf 12348489764) (lf 16846250187) (lf 16846250187)) (lf 3506545))) (node (node (node (lf 4630683653) (lf 927848736091652124) (lf 4630683653) (lf 4630683653)) (node (lf 12953444497) (lf 900805695434719260) (lf 12953444497) (lf 12953444497)) (node (lf 51132995510293) (lf 127552476479496) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943320) (lf 8707836071577133973542) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1224988445433233416) (lf 1008908582051905594) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 8855401024664405458996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1098989367538040844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 990902974870536252) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 131952335061104) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 8855446079352376918102) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 8117450179329202356244) (lf 7852630117) (lf 7852630117)) (node (lf 3293509) (lf 134154915053656) (lf 3293509) (lf 3293509))) (node (node (lf 303139) (lf 1080962874132037656) (lf 303139) (lf 303139)) (node (lf 1044953874296242312) (lf 7969660047360073564168) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584210991) (lf 945863679390810148) (lf 7584210991) (lf 7584210991)) (lf 3441023))) (node (node (node (lf 13355901063) (lf 837765199141748782) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 1008892086491807772) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 81367887151116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846332141) (lf 972875381952970802) (lf 16846332141) (lf 16846332141))) (node (node (lf 12013756563) (lf 1080971125838446656) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 8855337977568157040698) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 1062977062656868364) (lf 15101304989) (lf 15101304989)) (node (lf 3326229) (lf 7748542345840383574084) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569869) (lf 6641611572038928285712) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115941660810297348) (lf 107764957872164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 8707809040083765051412) (lf 16040927463) (lf 16040927463)) (node (lf 3342675) (lf 9003074085033454960744) (lf 3342675) (lf 3342675))) (node (node (lf 1035923583015338118) (lf 963880277192015896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241738765) (lf 6272640657369000624136) (lf 6241738765) (lf 6241738765)) (node (lf 1657395039200723048) (lf 16375513124) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 878307490117713936))) (node (node (node (lf 900799099506311300) (lf 837768497676632116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412501) (lf 927837186387722286) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769429) (lf 91263491948556) (lf 66526963769429) (lf 66526963769429)) (node (lf 974959) (lf 1044936275599523896) (lf 974959) (lf 974959))) (node (node (lf 99516339626117) (lf 981897981551394894) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064487979) (lf 8265105220901695832128) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345474265) (lf 6567788569145960087572) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227941) (lf 8117540277710028996676) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 900799098364952592) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118210990497927) (lf 13288333382) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 972868784883023908) (lf 132506789404873) (lf 132506789404873)) (lf 3440993)) (node (node (lf 32438747488267) (lf 119854821228568) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092016033906830) (lf 9002812823478508863496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 7453286337776762372134) (lf 16443662515) (lf 16443662515)) (lf 95668450738200))))) (node (node (node (node (node (lf 155655) (lf 102265520603160) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 7084333436405832597532) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 7969822176946659196936) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 7231952430489609371686) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 981891933230809140) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 95665565368366) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769417) (lf 11408850956) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105583) (lf 7969876246530466807864) (lf 2105583) (lf 2105583))) (node (node (lf 810733704834072708) (lf 113262784872526) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 8855446067257749012544) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 8117315071340380995604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162411) (lf 8707854102468317904964) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 1008885489422041104) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 14093639762) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542600) (lf 93462515236900) (lf 128108541542600) (lf 128108541542600)) (lf 3195235))) (node (node (node (lf 1597587) (lf 13087211544) (lf 1597587) (lf 1597587)) (node (lf 11745452175) (lf 837755300651417628) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 8707745983091911983112) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986798647) (lf 8707745999584586399782) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956871) (lf 100066497855542) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 13153894412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657838145) (lf 7969939296925250109496) (lf 8657838145) (lf 8657838145))) (node (node (lf 48929945329673) (lf 117660831383638) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 113257751412814) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 8117396136133673811988) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 8707854105766852788298) (lf 3391803) (lf 3391803))) (node (node (lf 4362346513) (lf 95663149137944) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125705) (lf 990866690986311688) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639371844329750628) (lf 1062950674377408548) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3252619))) (node (node (node (lf 107762072748165) (lf 981874339434151964) (lf 107762072748165) (lf 107762072748165)) (node (lf 16174817425) (lf 963856087936303132) (lf 16174817425) (lf 16174817425)) (node (lf 48934106587207) (lf 8117540244724680163336) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955257345633878072) (lf 1044928579018129450) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805715081) (lf 107214866939962) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558581) (lf 1008905280631341108) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 15838576652) (lf 53332555816989) (lf 53332555816989)) (node (lf 3244301) (lf 15838576700) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 819734300642705424) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 747672311309844488) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 7748542319452104507412) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 134156257230956) (lf 3293511) (lf 3293511))) (node (node (lf 1466531) (lf 100063611633688) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 747672307484622856) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 13288128548) (lf 16040943823) (lf 16040943823)) (lf 89619861536784))) (node (node (node (lf 1677795335) (lf 107214061338670) (lf 1677795335) (lf 1677795335)) (node (lf 8929061901273685835922) (lf 8264952088618760306734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348821) (lf 91262015537164) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248919773) (lf 8117477217419641045042) (lf 17248919773) (lf 17248919773))) (node (node (lf 46731190509587) (lf 109964249694280) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543129) (lf 102262635135034) (lf 4362543129) (lf 4362543129)) (node (lf 778319) (lf 828743699055018004) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 115461874925636) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682645) (lf 7896017190651223769104) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026930679425286276) (lf 11409285162) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 9002983966861419020308) (lf 16040911015) (lf 16040911015)) (lf 3539287)) (node (node (lf 7046750245) (lf 963883575726948376) (lf 7046750245) (lf 7046750245)) (node (lf 7315628045) (lf 91268592222216) (lf 7315628045) (lf 7315628045)) (node (lf 16175177961) (lf 1062968266563715108) (lf 16175177961) (lf 16175177961)) (lf 963877532305375248)))) (node (node (node (node (lf 1138821) (lf 107215269134360) (lf 1138821) (lf 1138821)) (node (lf 15772115115) (lf 7600869292068403839004) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222074355730) (lf 9002839845076273135624) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306045013) (lf 8560118003799113007142) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624369291) (lf 837769597188259894) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 1080959576134516782) (lf 64324987297813) (lf 64324987297813)) (node (lf 103971162662587912732344344) (lf 909828284765110284) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056431) (lf 9002893914660080746552) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 119859854393428) (lf 5838675991) (lf 5838675991)) (node (lf 855786745484361882) (lf 1008916274136907848) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942187) (lf 6789203541226405904404) (lf 942187) (lf 942187)) (node (lf 3440943) (lf 9003074065242245660740) (lf 3440943) (lf 3440943))) (node (node (lf 1237135) (lf 837755296490422296) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 15570108511) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 97860561813540) (lf 7315742795) (lf 7315742795)) (lf 3178861))) (node (node (node (lf 1409359877) (lf 819744752848519196) (lf 1409359877) (lf 1409359877)) (node (lf 16040452239) (lf 8043645193033766928412) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 8560181037701221892104) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 118758396592166) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 900827140340645946) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 8855337974269622157364) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1062957271447273484) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248952545) (lf 9002983986652628320312) (lf 17248952545) (lf 17248952545))) (node (node (lf 84628054252200188107210772) (lf 1080983770423492698) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564855) (lf 1080981565829988436) (lf 1564855) (lf 1564855)) (node (lf 1597603) (lf 972858889278554132) (lf 1597603) (lf 1597603)) (node (lf 3408193) (lf 120960372670546) (lf 3408193) (lf 3408193))) (node (node (lf 12953329821) (lf 819754091852234776) (lf 12953329821) (lf 12953329821)) (node (lf 128106595131529) (lf 6124985639985762959368) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177957) (lf 491556) (lf 16175177957) (lf 16175177957)) (lf 3539321))) (node (node (node (lf 9597689991) (lf 1080953531236483100) (lf 9597689991) (lf 9597689991)) (node (lf 92487031319406406334308386) (lf 85769960718364) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 119311441748167) (lf 8707854069482969071624) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 127554758180906) (lf 2056427) (lf 2056427))) (node (node (lf 5570453523) (lf 963875884313002048) (lf 5570453523) (lf 5570453523)) (node (lf 4362543159) (lf 864791192066850870) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 1098993765584617484) (lf 6510321749) (lf 6510321749)) (node (lf 3440913) (lf 990910671452045372) (lf 3440913) (lf 3440913))) (node (node (lf 14698373275) (lf 963849490866044944) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 1044940126038065160) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 120956211920916) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 9003002015344788996178) (lf 3408207) (lf 3408207))) (node (node (lf 1368103) (lf 927847081589604376) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 74770817515528) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 990902974870536228) (lf 16040714415) (lf 16040714415)) (lf 878297594512916496))) (node (node (node (lf 4899086345) (lf 1008901984982138926) (lf 4899086345) (lf 4899086345)) (node (lf 31339638579221) (lf 837765193840148526) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 4026826764) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754267504860) (lf 8117540267814424346674) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 46732801187861) (lf 1080973872671359048) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 8265069192104676802624) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827023) (lf 9932406804) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 129755526299716) (lf 3408159) (lf 3408159))) (node (node (lf 120956816408724) (lf 7084369458605781860368) (lf 120956816408724) (lf 120956816408724)) (node (lf 98530627489893313900199942) (lf 105015708975160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 9003056024455457079316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440987)) (node (node (lf 3825508361) (lf 119852807913496) (lf 3825508361) (lf 3825508361)) (node (lf 113813078204559) (lf 8707610875103090622472) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 1099005860212703268) (lf 1990771) (lf 1990771)) (lf 1008913528579162128)))) (node (node (node (node (lf 1138823) (lf 117658683621400) (lf 1138823) (lf 1138823)) (node (lf 1933482) (lf 8855247889082935050268) (lf 1933482) (lf 1933482)) (node (lf 1089988771729391762) (lf 990866690986704904) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724904574675183108148) (lf 11140562982) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1946296333) (lf 927848737836482614) (lf 1946296333) (lf 1946296333)) (node (lf 134702591025301) (lf 819754096281436212) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376776) (lf 1044936275599491084) (lf 14564376776) (lf 14564376776)) (node (lf 1958079) (lf 8117477220718175928376) (lf 1958079) (lf 1958079))) (node (node (lf 12282159251) (lf 10939727956) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 8855401035659521736776) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990885) (lf 8560090972305744085012) (lf 1990885) (lf 1990885)) (node (lf 3227955) (lf 115462277578826) (lf 3227955) (lf 3227955))) (node (node (lf 1318945) (lf 85767544340504) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 74769206706184) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 1098976173398310948) (lf 15906726091) (lf 15906726091)) (lf 3441009))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 2483134469) (lf 2483134469)) (node (lf 1581231) (lf 900805693018800156) (lf 1581231) (lf 1581231)) (node (lf 48933972254741) (lf 115457848393736) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077753) (lf 9002956955159259398182) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 963872585778118714) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1080962874132299828) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 972888576092618764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 1044942872669356092) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 1080987063388209236) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 107762072190996) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 120960775323736) (lf 3522881) (lf 3522881))) (node (node (lf 15101075617) (lf 963869282075574296) (lf 15101075617) (lf 15101075617)) (node (lf 1044945627757707400) (lf 7231790284410349322248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211051) (lf 134148203708452) (lf 7584211051) (lf 7584211051)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 810743601377476654) (lf 11208351879) (lf 11208351879)) (node (lf 100617462112403) (lf 8855419025868775440412) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441649815) (lf 747678904554258444) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 101167015591986) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 1008911880586788928) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 100063611879478) (lf 8120639543) (lf 8120639543)) (node (lf 15101305051) (lf 1098997064119549964) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 7453376426261984362564) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 79172890460176) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 105015306240036) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7969939277134040809492) (lf 1892455) (lf 1892455)) (node (lf 3162451) (lf 8707908156658962727000) (lf 3162451) (lf 3162451))) (node (node (lf 127005875364007) (lf 1080969471201902616) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315480645) (lf 1044909887320260616) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242088) (lf 14764703780) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 878301992559493136))) (node (node (node (lf 110510650499205) (lf 95668451344430) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325524299827) (lf 900815588623450158) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106505241) (lf 118753161674764) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056887) (lf 12348522552) (lf 1056887) (lf 1056887))) (node (node (lf 83418980840616371454885892) (lf 113262784577614) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12886417590) (lf 1008911876090396736) (lf 12886417590) (lf 12886417590)) (node (lf 106390194929471084095537184) (lf 1044916484390027284) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522847) (lf 8560235113882099269700) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 864770301345923088) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 127556167467068) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121098345) (lf 91263491948580) (lf 8121098345) (lf 8121098345)) (lf 3318163)) (node (node (lf 1333122668064718856) (lf 1008923970718318616) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 999912930287337614) (lf 97865662087176) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 93469628776486) (lf 16577896691) (lf 16577896691)) (lf 107212048367632)))) (node (node (node (node (lf 1204363) (lf 123158389325848) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852390) (lf 819740902141902876) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 107761266884616) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 107763280150566) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 1008906383028650038) (lf 3154255887) (lf 3154255887)) (node (lf 134152768102548) (lf 7600923348458071916596) (lf 134152768102548) (lf 134152768102548)) (node (lf 51133398278219) (lf 491532) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 120958627840056) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429905047) (lf 1008923977362178134) (lf 14429905047) (lf 14429905047)) (node (lf 1423172670715281460) (lf 1008916275747618888) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1990887) (lf 7231952420594004721684) (lf 1990887) (lf 1990887)) (node (lf 3473719) (lf 129755928952906) (lf 3473719) (lf 3473719))) (node (node (lf 6509830173) (lf 1080949679992307736) (lf 6509830173) (lf 6509830173)) (node (lf 119310502125765) (lf 891787497707765768) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250155) (lf 945857082320945188) (lf 16846250155) (lf 16846250155)) (lf 3539313))) (node (node (node (lf 4630814725) (lf 89620667334684) (lf 4630814725) (lf 4630814725)) (node (lf 16174669969) (lf 7896134290838605381660) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045589) (lf 129751499767816) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950943288) (lf 8560280133385698639910) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784716) (lf 1008913531397734458) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 8265123228703135580212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 14093533196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3482023) (lf 14093533244) (lf 3482023) (lf 3482023))) (node (node (lf 10537361555) (lf 131954482544752) (lf 10537361555) (lf 10537361555)) (node (lf 12953526433) (lf 1008923972329013334) (lf 12953526433) (lf 12953526433)) (node (lf 7315693637) (lf 8560172037099036901396) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 129757136912476) (lf 3342661) (lf 3342661))) (node (node (lf 352291) (lf 98964099989528) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 8117233999950018412552) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 972885277557686308) (lf 7449731119) (lf 7449731119)) (lf 3473791))) (node (node (node (lf 13356032135) (lf 864786796906020910) (lf 13356032135) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 1080949680529866780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 882786895388639244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846332125) (lf 1044932977064640562) (lf 16846332125) (lf 16846332125))) (node (node (lf 14161240211) (lf 105564055994432) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 900822188109135930) (lf 66524816023605) (lf 66524816023605)) (node (lf 123160135155868) (lf 1099005860212703244) (lf 123160135155868) (lf 123160135155868)) (node (lf 3375385) (lf 7969903274725300846660) (lf 3375385) (lf 3375385))) (node (node (lf 85837127537679366701088780) (lf 783705505637187600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125907571875973) (lf 778276) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 9002956945263654748180) (lf 16577798375) (lf 16577798375)) (lf 3424597)) (node (node (lf 1035927981061849222) (lf 1008916274136809496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315480589) (lf 6567788562548890320904) (lf 7315480589) (lf 7315480589)) (node (lf 1657395039200706664) (lf 972892974139195428) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 900827137522073616))) (node (node (node (lf 109960357789828) (lf 864790095440904244) (lf 109960357789828) (lf 109960357789828)) (node (lf 33538930286629) (lf 8265069182209072152622) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332377) (lf 882796790993436684) (lf 53332287332377) (lf 53332287332377)) (node (lf 909375) (lf 1098979471933276216) (lf 909375) (lf 909375))) (node (node (lf 810733704834072708) (lf 1008919577168183374) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064422427) (lf 8855401031261475225664) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890961569) (lf 747678906030800916) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260709) (lf 8560262135479863541828) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 1080943082922999824) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 1044943978019749958) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388489) (lf 990883183660941348) (lf 132506789388489) (lf 132506789388489)) (lf 3473761)) (node (node (lf 58827831894059) (lf 1080987063388209176) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 828737102253850632) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 97867675353126) (lf 16577880275) (lf 16577880275)) (lf 98966985670680))))))
set_option maxRecDepth 524288 in
private def p27175 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f0a81ec4e10d4e13da4e1c9c3084210e421a8d389aaf0c6481e49c3938610bc2158d3a9387355c2208ef285ab0b5417389c29597194426d866c85ab273416a8aca882f0d5420b4e21a07e34142208e20a07f10bc2158d00a07b134480f503b833a0c6409c8160a07310bc77a4ef7888210bc77b5037829a02940ca47638d3e139481984010ed61db43dc87b50ef21d8c7f98173089540d62a485868dd71ce4375501f8356407a819c13d0c96100425250318ca60c4227dc4e109f50d9e0218366a05f158c2c34d63890a11f423589f68b873bfc6b1843d1ea517062e185c10a6140b63be87a98f561ea2815c4e1033e134427b49c185da0b5c17489c095ff2be457f840116052e6e5cd902b02b605745ca502b977e055c5d350298ac6160a5cdcbb51736056460b502780a640960208078997b0f5c1f28cbca047350c78184231df540866b58f09085a3d3a80ac347007a03d47fc835c882f181c20b4acf959e4052766c14102d138de35485b10cd538a6276862d06f61182686cd0d1c6e10b47144ca19a663b342168eb8882f038420b4c9d89aa133c52e4c5d994231742168c9ca03f138435384f71f420cea80ec13b0802128a80dc8e10632231a80cc3530b4214c280bc521003a077a189c32d06252b3e17382d5159d40564e382cf13b1404e06b8418a023005400e8078a013401c804500f80820404806c01900f1402e27684e90929402602981dea00f15ac2b3869884a307041284ae7949e2b9c18c8afaa00b0d5406b8416a007194c1894f9b8d523e6a1a1c6ad068540061aa84169387270c16789cc9edf070c2b181da8e1b3dbc3864cdb813e088a18ac32d062932ee1968653062932e60a1816c995f17342e485308a131abc2844b15891a2c5254bc47908e611dc58f4a9195222a5c65583d719b52a5e5488a9707aa32ba54bc3db152332ec65c83e119490b1e163900120062a441758a96a0070b4416c8aaaa0030b1c4df89af05a626c2783c3dd07b23c1a7ffc1bf010e081239ec7770e793ff6066803b051e10bc7c486d98db203d236dc7770db53fee2f585e50d313fe639f86dd8e561b727fbc3e107c62eaa35fc56d0d7d3fd607781609fe711f427b4ff186561ac40db83429fdf1ac42834fed8d5a19ba7f5c4e10d4613e27f4c53d00623e527f3c5410b2206fc04281cd04063f9638386f89fc71c5436b4fdd8d623f727f0c235011602cc1e74fdf810e080a38ac7b10e293f7627481b70a113f6e05480c89fb33f640f781e91af13f6670381e51b353f5e7eb8eef0a863d1a7ebc53d0a7e3bc27eac0e108350a9e19382a69f3f0c8c7cf41dd8386017c11681dc9fa70aac35f4fd19dd20f946604fcf8f721c327e6c185032603227e5c4e109f2057c7e4c77b0dcf1ed43734fc79ede1d327e2c64f0c9a14c27e1c1c303b91afe0e186be9f833c7c7778fb11db53c7e78f83d907ae331a78fcf1f07ca32d27dfc1e51b953ef60f28dda9f77307c61f83d718613ee619583429f6f152c2c14fb58ca2136c3374fb38276129a7d8c3df07ae329a7d7c5bd0bb93eb62de81d104450fe627780b307f13eae26d86709f53307c7d3cc3f07ca2e8a7d2cfa51dde0f8c6634fa587c20f9c6534f3f99863cfc1f28eea9f4713840d58f9f09f23e8639a87818f061e027cfc1ab06793e76325813d06053e6e2e0869886cb01141b24f998c0e038413141718bee18720b7c16f02fe05c23d9c55b009a0dca37dc08d0a46148428e8213028e00a2361c6fb0f661b0a7cbc7610f721b7a0e6c1bd006e07327cac1bd1f270a2c0e647918f4e1e427c8c28b0c2d1ae635c87a30c2d3e3e318811f057d3e360de81cc80fb005c007807c9f1710bc06680f69f13151414781cc9f0f18c408f845e9f0b067c0be84f70dda1ee43bc4f8381ee1b6637f87930db13e060878621026619143d6c6e30f061eb2084c3b10101040e32884ba8107042400881028103020c00680809eff13a42844f7986a63de27bec5630562016c0ef4f7b81a203fa7bcc5a101220f3a7bbc34f07560d9a7bac5310ba217e434c40d181a603440ca43f98b9e0fe2339c4ef0b9e0ff21b1c34f06c519c633886830ce53dce27783f88e8f1ddc3a34f718d0217743db8f6f8f721e523a5c7b10e951d061a783688d6b1ad43a04717869e1c5a383c7b10e0d1d6635c87588e8715641b846b78d6e1d0a7b6c34f06cd1c5e2a983688e131c5c3d387089ed7030c7b4c77f0da31e6c3684f67823204740144e998236045c01446c18ca2051425d46bf80be077a19dc32306750b962de86a309c6027c0d484f90ef21dfc36086bf0ed61b443cc84a7017e0f7c2ed42cd8112089c10942cb8522035413142c7858e0b2c17282cd13810b2e1638acf05962762163c2df058e0b744e34e9788fe11f423389fa9d1306040c3816c9d033a0474483d91d2d3a061ee83e31d013a360a0814507a11a2e3458e9907ca3a02345c3df07b23a32344c68b0d1205940b381949ecb060c0c4816c9b1b36347b38f649ec73d8c7b4826b04fe36427b4ce5b04da36ba7b3cf671b6e09b47314d8d9b1a0a04135827f1b2d3d9e13882851b1d3d967b28d8d9ece09dc1458d8c9ecf36a41398e589ecb366472a827b1cfd3d8e72b8d9d04e639da7b0cf611ec600b40188c549ec73d845d6803717293d86017803500762e5a7afc1ab0671) (q (ReplayFast.packedGroup 6 0x1d3a86bc1431975435627d90d3a09a04d2172c13d0c960b92868c6850d1a19ba867c213042d43363148698a1970f04864c5bf07d5431e3008698a18b16fc11050c38e6a43063c084faa17f015403d50bd8b3e084a811d02302d942ee32884d70cdd42e637c8f8c9fdf027c2de8feea16f134c04b819b0d46405c7b5877f0da202fc0bc8f89216e2aac3e18125137d42de0cd809709a6405c3bf86d1017e027c11b8a6aa16b027c05f50b38d2208d2858c77f0f321b443bc8fcf013e16f47d787b103da0302857c3591db542b603680c0a0ef06ac83b50aba0ca176a854c4fb209a04ca84ec6a52139424e2769092a14f1c0c39f50a58c960f0425350a39d320b027f0cfe1017d428632d84bea13f16bc298509da102426e83585da8ddf1b9c3774305827a192c1825099827a129a84bc563212b014c7e150938c621a62848c5631f85423e2a88360a11b043c099508b828a12f2844c5bb07d5421e2b68384a10b0624064508383e630fa2efc69108c117662ef86790bb142060ce907f8d4a0cea83ec6d30e6941ee2678ab8a0c7137483150798f021c4a83bc6a7067641d67d084f8a0e71b4406050718a96161a837c7990bb93f260b18fc909f141b632884bca0d71cdc3cf5069836a141a833c2e70669419682e84faa0c706c428346e38dc61cd2830c5bb0bb9417e27c905d8f021e7282dc241010141662df8222a0af03047f085dca0ab0f646dd504b8efa1d942255043a02e40de7b480c0a06706c47bf5023828a2b0a80ec6bd0ef14026027805103293ff635d86f49fe715242c14f6b9ed6405a7f7c0bf0bb63f8636a879e9fbf17141fd4fcb8a9240a27d9c5c50bd93e961ba84609f47038430382649f37003400c81069f0b13847c242e5898a0b927cac1c320951d8e31087629f23070c8044f89833e3f2a7c0c3531fc13d7e23c8f809e7f070c8214f079386408a66dc4e320392b3e34f8ff2938315147c847c386463e8a3e0cfa51e7d1efe27590368f7b138c81947b987be3c1a3dac64f1f351ec61948cda8f57270456747a789d23fba3d1c1bd1ff91e6e2c98fde8f07138c7d9474386921d0a3bbc03b1f111dce2a28f94867b0c8c19e422186520882100c1bf040108160df8204840706fc10143c586960f1227cc4e109f10db61a4836c86e70d241b942a9864e0aa2111c32904450876194821c854b0c9c15242a3864e0a8a10fc329043d094e0e08252849f0704127473986463d7a19cc32306710cde1918336866b0c8c19a440b869a102a1b7c34906dd0dc61a48370880f0d34203440f869a103a204c34d0811128e27184a2894f138c25343eb89ce0faa378c7390de11cde39c87368e471ce439146e58e721b9236ac7390da905f63c1817c8dd31e0c37447538f061d4a395c7830ee51b4e3c186d28dc71e0c371400b8e56002a381c72b0e051c6639587188d771ddc35d46c98eee1b223adc7770eb51e663cd87988ea31e6c3a847118f361c423afc7ab0ebd1d963d587648e931eac3a4476d8f6a1db2393c7b50e4d1e263dc87888d7b1ee435e476b8f721daa3b0c7b90ec11d363dc874c8e4b1ee4392471b8f721c6a3c9c7930f451ca63c987288d8f1e9c36346b38f621aca3abc7b10ead1a063df86808f771f0c34047b78f761a023c6c7c10d011e2e3de86808f131edc34045118f1214423c3c7870a211bde3c685108deb1e2c288417d8dea05f2379c6f302f91bc637b817c8ddb1bc40be46bd8dda05f2005c6bd00151aee35d800a8d671acc0054f93837a14f47c95053808a1d02181c32506050c161928304894b138c252444b89ca112a226c4e5089910361a6840c89ef138427b44f389c213ca27ac4e109e90da61a78368a08313ac820503d835640f2818c32d20610d9e1a78366820713ac081450989d214221a1c32b068540660e29018a0070cb4801501386aa404a7e9c56d1fa5405e0d48fea9f3f1a9c7cf4fff8b263ffa7eac6071fa907362a081cc9f3b0c947ce47b386921eca1b2c34f06c93dde2a68f768d83136c3604235866208d21fec4ef07f912de27584b686c30d3c1b043d386a60f4a1e6c35307990f2e1a983ca8597071c16543f789de0fda1fac4ef07e90fee27783fa857b0cbc15e42c1865e0b02161c32f0585104e1aa841286230cb4188430f865a0c3a0efc1c303bd076e0e181da83c3070c0f042cd838a0b3212fc1c704bd098e0e3826288370d5420d441586aa10520ecc1c303b10e161a8838488c713b4231446189da118222fc4ed08bd0aee19782ba857f0cbc15f4267838e099a130c1c704c109960e3826484270714109438786a20e1a1c1c35107050e061a88380879f0d4c1e743d186a60f4220cc3550831116e276845a88bb13b422e450589d2141225fc4eb097d12ee27584ba897313ac25c44bd89d612f2746c3531d19140e27485028a0313a4280450789d2141a297c52f202d3e1e2768f869f33071c7cc4f8f865e3e3a7bec1c31ef941460228716a09f04bc826c77d0dc31eac370504b8d7e077c2b183b883bb15b40ee5049895a0652377c6ef02f93fe607b8ff9068d1c163d587048e3b1eac38e5047828605a2710c3470e7a1e92686ce211a19411636d87a4a087015c0558fc286d315441b45041829a040a1aec05300be0ee2057c1c70ca6193413340ab815e02ac0144347868e0d7281fc521003a) (ReplayFast.packedGroup 6 0x314c5eb85f1037a102c1f4d1690eed0db6223846507fe238c58689db024e31446298bd717520f7c1b687010eed0db6223845b08ba1a440c7836d079e276c6a4812718690db63ad874707d20ff41b7836d07a2001c286849d081d46263468685230f186c335511f8c62447a1c0c381070e01541de5185806e00c45ce5183841a052c1875167819e09cc12991671f19162e14a858aa30312a48094a5d891a29728bdc547007e3e328b3c7150df12ac60ce8ab08013002412951658e6e1eba8a6c6a10c821ebc39b833c970b1a8419e4b7f8a3e145c2c34b7b871202025bbd177229a2dc25b7c5fd052609825b6c42f16d317c430b4b65848a16125b0c33116bb0cac124400385fa000a5a7c33116970cac7e682488e8b17ec800426b96ca458413545578a4a084a178c6b90e8909ae8b3826b05e214ec29c8b5c85e32dec2a38b6084d7459c5b2826b05e22d2c89f85568ddb1c743764557a2ca2dfc5bd8b4f071e012c01f832f066207640ed917d002e14742ab8b6d065a0cc41098b691f1a2ddc37c82fd0e0e1ad47ff8371170a0fa41e74b5b853e2d6c14d4b4b96ca0bc4197832b03e207cc89f82f716952d6e196832f16b303541334b57821e44643d6c7ad025d2d2689d870d0f612b5e1678ad685e30cbc19587ab05ee2d62135cb4904d245ec5ab826b05e22d62362c6b30d8a0262135c26b16b52d261348b4904e609b45b7517f801a00640824b6f85e22dba5a4d17b16da07cc89f8b48a2fb0cb4197833103b20064133851f03b545ee196832f0662098412f851f003207828bcc5a10122084a8b3cb65065e0cc48b3851303b545de197832b0f5545d60088740a2e714741e750c1a1821c828b8c1e122df00343a05167a2ce2d923acc7590e8945b635384c50f85260e23c848b130526164c2895708e6261a8b5c4e7014605f24a3c94705a6252a8b4c75b0e01459e19783310e8200340ec5165865e0cc48b1c56d00be07828b0c32f06623dba8afc54d20a545768538f8ca2b7113c8acc0550709455e1d58588a2ab010c3a051538dfe1e4c30951518756453e2a68360a29b0cbc19582f69eef038430382668f2301147bb47098f22169a001c003000a081438482528f77188c58a869d0f751b1e36386fca29718d410e4373872a15640258372a293154c1b351478bea033c20551458aa60eb41b35143875e15341b351418bf6404a825c43d085a412c81e42f1865e0cac178513f865e0cc489ec05303b144ee2de85daa24f11e4893513988020f042648f22a18f181486351379a423a941478d9ca193028c86450f98352028487c84faa26b02940538028a26741f419e47a7836e1e9a898c62f058544be262912d87823c6a895c1b51efd19e60d48678a25306a427d5127821e188422551258e061bda891c60b0539446e2a38346a22f1df43bf87a90f32191433e85d4a2273a640148257057d2cb616c9116962b0b64086862305512a5e23c8485165927de54b8a0113be11d44fb4a97952e2c5459f447ba22627d423d89e288df11bc88d51218912121c4d050618aee4182237c48908dd447e08f8462a1530694854511d834a04ca88dd11b1632122c4ee511b88e211cc4f1446f890e11bc4fd51198c42190288bc10d22213c9e09f81689e4b2a443dc8ee107ca3c9a06dc0df01b6065266acf2519aa0f647805115891211fc5895113890e11f44ed45c38aee170a888c69f034a122c854510f865a050c0ca50b78162171485b510d82860c52885c5cf01660fea884c6870cd943de13490f71b191cbe02281048e4f1c9c39751078c964262882c1432005162e2fe861c8b131624289858aa2073da405f50e582864392880c2070629048e0d484e101821b2c36886bd0efe048c27d501d89c211cc087901d09f543fe37686e1025943f60368132a1f7010403d50f987d61d443bf50f781aa097a87ac11f08c11eee39187ba89730d541a984b8a1db43b409950f38de21d52878c265057d43be0a48194a1db1b8437649bf80d626fa252c13b094907de0e781f6a1d705bc7b2816d0192010403a90e0a1d3010408250d380824024014502380822b268048078958f010c1b14aab8dc21cc419e49bf833e11fc07590d32055087e7e7821e843b08744df81ad04822aac8318ac720462b2255cc04101a2041250cc14509b205b24dfc21d04822ae45558a19137e0be404182e701d6348286fc5150a4a187285bc37907f542d661e8bd103ce2f9a83dc54b0c3925b6075815e843b08744b68aab20c62b1c35390df20c641ec5634ac98d4e437a535c76d0ef525b611b8a6b04862b2410e81af12da418c56381a90d4642c481190169587068403580c095630cec0b18a9b8dd21cd233cc0a1017d087685b8aab12da28640cd8097193e0c6454d8ab114d643a404f90b515921b2c36885b11f9e1ccc10b81fb0442087463a867903c60cf2558c2071976053c0a58ac3042e16b41e88cb507f20f0455850e9a16e43a286fd0df0f8543a62e98248a16f25b450c819b048608dc5648a6b013e1ab485b8ac7036e141c26084d715722b0c04b813b017e1b34373815f01d626fa85bd0b712d9429e8538346a0c71aac83150e78ec21de427d50e5840e32ea871c5bd1f5a1c342ed50e1827e050401450238982131481150df85ce26fa86ec14502d91bce36886f2a1b73f1c1f550d98eda))) (q (q (ReplayFast.packedGroup 6 0x135c25e50c1962a122c86051eb8c460b6432251e986ea174264cc0dd03291a2e3458c99191a0f5c6474c3598a230d41ef8ba8a3cf053c0a384189ed3047c160407b803201ea384c48922511bf638486fc81773da405d51e5830211828f1c1811efd3ca67948cdd07b23c2a7abcf5719a60f9477f518781b6106209ac68f0d0e461a098c13502e604c28f0c17702c1477e8ea805f0b9e468a5a0cb45140611cc5a051dd85da275a8edc05b03bd11d623a848113d937467d182c298f7370c63d83d91ba147660288462a39f473c5018b3b08fe2d128ebc9d9161211fc57d51d580be3f0a8e9c33922ca19128e8c61101da12146b351cfa39e27fc23e89f2a39f122c2428b36a39b0b0c17a51cb8912122c590447ba22a11ea8e4cd3f183a35ba8e3c00f002e01fa8e2c05300a20b0a8e1c69f034a122c27d51c188f242328ddc69d237546fe81e8fa10e713d767ae84faa37b188c322453387520154299455b8ab619128ddc6230bab175432287a90f2d3cae11985d09e1f3c3c6dc83df18e13c3e1f283d718e533867878f2b07b233828dcc1ad02d146d602a83828e33145c28982ab0e32459e00c826698d710bc63545f58bea459a825c46720952d5e23c8b56a1ab069486a501d834a40721bec62906f92db61468b6c893b00dc24e4c2f8a7a30ba5a4c5bd16911d8e23887629f2344fc7c84f8186623e028d3c435236946862ae91a69ac703748d04b3f9ac62cfa80bc1a9202d40562389014a2d70ca48b5511589164452865c0a32195429609e90a499b7132c66d4acf89c22b3a7d6c3291f59461601f9184943306c450c47398d4e1ce28dbc0a91fbd1b0627586c0a1cf10bc8734203810a164410151b58a860e641a351b389520f421bec52d0a563d9c014837d08c143ae0d690eaa1eb18c487a51b18aba157c34c51af8bfa0a4c30e436d8ac60db28d6c623054d46ae10387a2a35306c428151a78b2a152429851a38aca0e0a6b4c059032930ae6158d1504e633ca615c28904ea364a60ec43b088235a21cacc1d1856468c1ca8eec985730ac60f4c1da34e30ac60e51a7a3463b628d2cbf3174630fc7f38bd08383070413c828f1cd507060e08d54a3470e6c1c78f12985730f41c68c2aa34306340c5919fa18e09928cec4ef015206528cdc1a3025d46660e183510ada3f1240cc817103214c28cbc1a3140146568ca9197154203a44e8519781de03ac4d85195932228340768a2a982b2f4c5fc827318293a5e18b831914292cfe74b8a011d2e11b459f51938b42024426d83d0a323171c2985017813e440c80b47c38d4e1f0a282c1b70d6214128c7c08f09620f42877c4eb21dd46362629016a31706bc7dc4163833e058a873c03b051e31aa80ac69f034a439c8934fe58526098a3cdc0cb04f240523bbc1bd0eee3f943cd4abba2d22aec4dd516988e2122c4db50f3855609827b5c1a91ed5431615581d8a10f01048068104a10b06ac353833d20df3e8481e505da1e60faa822c0411fc7014c03f4fd581aa09927c5d05d0bb51e2e2fe80d5052a09922adc7a90f150dc6026855b06e131ae2f88c6b1f152ca62458b289ebb40b43224a9789162a5a78ac153010539ce1768f5e9ca71a7c7c24dc98aa2414a6cac0910b420f4a6a4c5fd04c9337e07a8c6ba08a185a634c0a321892f0e0cf8bab09f12ed635285bb034e2e7e5cf833c975b1a8c80b8baba0ba17725d0c6a5066d2e7e8378732957711e455d4b9581ae10524c2c3551fa9260e2cb83ca91c71aac81947a38cb6053c18a46dd80be421a36cd02d0c81094e7f182528daf05fc84246b993062612299c5610705103607b840d0eae1b5a288c6910bd9143632884b6893b0a240ab8f831f190fa62cb83ce84a306f43bb40958b420f42015c043008a154c2a8835f0a9a00ac04a842f04a231021b6c2251f85094604a842f1bba025421781f30a263d746f78cdf18a61b6400681e51c863f0c10c82251fce394a04acd5104a22ee2015c36d00560254128c1f319dd070613d8d12812b2f0c5d68bc5172a17c404a81cd0dfe1e4c4e08bb4812b0a2c5da402b8a2a14cc289802b001e003436e809517a217c4066834d037a0a3c0e08bab07d2102c2068445093a0e141e88b9f174215642c786b90a21070661f828f0be214340e640958a66144c12888e303e617c406685330a260d346c881c104fa31a436d875b1f161e8c02580950d7531a63d28b6891c707cc0f681f50a6630bc471851303be35da617c28d16da055c3d286db1f15238e6bb82ab1b311e8e2058445070a371a3a3c1571b5d094612881f303ea07b46368c670e330aac0ef46158ca619aa128c25104fa0a3c63542518be203341a681ed03e6319c6358c7b03be3f0c0e082a1044a094463487150e3216443d086f70ae6185236ecc4103e63772207c2ab04c50db628b85150a2600ac008800f001a35441b6840f1e891b661448ed4881f14cc2f8840f1bca06f414787770a1b1ae437f43e9837a0fa2207cdd90be203340de87770df21d5c2058445092d0db623283ff06da0e142228f870db2103c628850d1eb91b6666f8ba90a1b049c286440f819a1b64093840e8db303342868def0dba1b640e646dd84d209e41318e728a1b03342f8840b0eba1b7407a826904fa0a3c1318d9486db0db46e48f15185e049c3d1436d819a111c1b68393081f) (ReplayFast.packedGroup 6 0x300c1cd8ea091cb383475681ed180d170e47988ef0b8623926b8cd8b03da07cc6b84d8b9b1607946fc5049a09207b40f98d7aa09337640f28e3092132cfc4844917a5622ce2484c917122211c44844e55838e492a58cc5f10c252c3630391e4960700ec5db4049809601247154aff85a61f0a23acb2123fa2782234c46908e9120e94f848295e31a3c343866b026a294a52bc68f0d0e19ba529c619232128be3518baa943f04e4558499b94661a744cd498d931a287a516d1d7248649fa241c48324bd28a634b8695023e412488f4a218d424a7419e4a0795e22c0c57f8e550782351a4cdc5b51452281c5108a2f161a28b24ccc6970d2a036c20a4995932a266c93089989487290c52b926114a52636175898c88ef15d42ee447588ea11dc589846d163148ee0d581a313bd35660d581a3103922a691d88a89a7b35642158d3c9cab275c72a8a3289031a3c348923c88f711ec58789df13e2120450052bb8d4a0cf295ccafd08f22752958ca9713e149fe95889d4a47749fc175923aa427484c24a52b78d4a176a909d21309bd4ad606a8100a567159c29852b188fa2742957cb0f08f62752956c6a321554aae59f8afb24862742514c835232228a2954c19912d94a9e336829702dd4a9635285d696632cc423989f4a51b004c01281c72519493e92789f0a54705440ca4a398302063c06449939472122c4c952a186a20d3c1da529f8906068c0ce899c943f287c16889a094b3068c0ce89a0948b099c14e4a27948a289c8528a58a4f3173493c86192511096e347869100524a2430c825b053a035c30452798d1e1a1c33581350c3232ba454c8a9104d47a61ec8e929f9315948f44ee38d2e1a542cd821324f202240ca4a9183523f223dcca911e4a1ee41f383e31dc53f2604b84d31f914a768b28642a5370f0465a52999f46447a94bc37508c529fe30c829c8e3f028404f8a7e8e231c4438f52958992489a949c2891aa94a4675086351d494a3e74e8f3d0c6e3ce2221c4cf08854a360808298a51706ac27d52898b2a4a1e2d98530a497326401447398d4e1ce205dc0bb09f13d7634f862108e23d7290fc5c706ea487a8f2c0e1083125c612a924b062525be8f28f7e928f25c44a382eb05b225ba4b8c97712ae0b444b8528582fe141a7bac59b1ee9445634786870cd52c3e23d9115091a12145874a8b88e62a2a544c48b08f22a22941c1810581049661c81251d394a0607d8168a4271a3c3489212931b2644169898ca4ff48ec16988049153238416888a8a30709548c1527d8c32096414d4c998d2e1a5406c8c98a4f708340495279811a499a93bc49b1d3934ee01f803b1a7549d629185290ba149ce3508338a4570d4491552719cd609cc6ee4b419b5e396c13d8ec8967b035c08049f996822cf44fc89fe967b122c23c8b3c93f311c44fc526f889e0eda936c565070d35061ec8d40a4d717f4131522b86a648ac934c0a907ed474e34f86a1160d2c36194926093bb1a848e944838356067c0d2899088ef121423c8b0c88eb276c4ee846b13c511a62348477091a120c598446988ea27d423489faa4cf166c1094f1198723ba41c78f10a4cb30e4774839b1e7104960928d4ca4ab43d42374e598a26495272ac0eb15f127de13a8e5884fb39fc68e827d1ca911be23789f6a4c7186471b4677a43a19da930c621244d497e4ea81991461497600b8212a4b71a843528b20a4b33c6477483d51e6d495e2a49222a4ab14542e8522b8a4248aa929c599079d20ee464883b063a2202928c00d001e02d236cc47d0db1493e23889eca49b0954801924b830e0afa88ad1151672120c58f5249823e486c1615247803e0402922d21b0539490e245848515ed4906175848b09a646fa91fc2c505791046208911ea47b1864304523b901e0b6444945c98d22047c2e4911f06a232bc0e181c7058517262e485cd0d220d5490d8caf03860b0a91cc4110c1148de3d184dea46b147c29285d0a44f139c852864b244d04be0cc83390e621cd437086e9025d48ce08686230f5948c609c916aa45f1044360411b857e0af408d8fc2a45b03ac1ac8d36a457149c2e84ff582720c6c7fa504da09a13da914c14304aa0c4a8f0c1c3038e0af2097d1e1025d489e3b687b6a44b15742c152238aba16028c8c5cb232135766ae841f1a81488634b869501a2040290fd21b223d48761aa835108b5486e0e383550c0e14c290cc259057d46f616991bca42f0a346f446779ece1182323c5fb0c39190e32386770c8548560a284188db31a7c30884cf0db11ce60d5831d0e7147de23091f708b5413e0d284cf0882413a1c6cf391dd20e3478850d9a14a43648655213897e061c2315211823e1efa748cea11d220e3474146d98db213ca7afc1991ebd422e26d908a8f5b1eb4320520f8d3e13ea906c01f003202d2827d04f09e9482e12a8f8ea413047c1615207822a112a902d207240a285a903c0e901d62ada902c0ed1499480e0e08ddd19de09f46c851bb8aea46ea900c255053947fe8fe8b2109062cea8fec48d090a2c428e5d1cb163a12345a24f979f2e04ca8fdc3c11e2d47e624890f48bab1a742ea51f7823210628fac35909aa32aa8f9c255200546b612a9003030e0b0a83ac10d23591ce626990750e71430634f90c0889b188422650c1834a43028f8c6a309f547be35184f2a3db)) (q (ReplayFast.packedGroup 6 0x96a720c56520fd17262d981dd00ee0c8c343912b0d1e19b430c874105ee489472083b30b6616541a885650b924a241ba89089c831a3c343866d0b6648940ee82f700ee1d0430c83231c820ecc1f692589c8301dc2d987410b2a0ecc2e4c565070217242e84e199e0e270c21b841f1abd1a5e7688e1903ce36c2191c68706461a5c3348de1a0d2126a34bc2410d2d26560ab89948d2f0c8c6f0868f0d0e19b426b84dd036a08e434b4e3f8b964564934469783ba297c8e386970d2a1a4424b82f7023e46b49258257018a4a8a6f0c3230935361666283d91e39351e70b8b331b5d31fe021836898e301049104b3383ce3b1252fc053185112ee347869108c6061c25d4a1d87aa32d2503c4cd09a62cca191c2410645265650e81d114150f26513815714bd0c8e16281dd07120eb41d88077074e0f240da86870922418c28384d70cd201d4610869105ee46b411c84c104d21a5c19180a907ee48848eb808f053a0ab48ce4323a45616542d280630b6a396491a83cb082603149108a2918e22b9c52c8d750646281c4ca89d115ea1a742bb8f5e86470c8c677815718e929be5378a710632282a638cc71181928a66868de118fe28a40f38d4694533d442168d6e8793077403a869107920bdc94f8a25944a30a21e4c1dd018e03141d3807700ea1a3c34382390cda48ac614916f052239547668a2907ee0f2426f4a298d1e077411c80c700ea0314343866d18520e9c91a8a2898e331c42a18e3f1b0a31ba71fc03f22b90c560a5831498ff10ac2208c7f03ce356a6f0cd0d1b8a297c0f38ef71e19362e63f8d479bc233ea63fc42b088233c2638ced51c3a079c6db4c0d9c2a36ac0f38eb694bf33ac68081e71a7d29666dd8a439c3e079c7764a2798fe31c40f38cac944b186c30c85c90929077612281dc91cb0ba450041dd83ba23940da82391336396491280c9014e30a45e345d58aee17520eec8e5036a08e44cd8e590192029c61481dd244623ca0eec8e5036a08e406480a7185228e4120868f0d0e1a440ee8c0c933706d47ed4995933628d24c7c0eb078210046a343238646263c5128a5f0d42290a4c7c3230d4a289c52c81a3132a263a513d2bb20be1cd42bb872b144d35fe3518f8b23dd2fae5f58d7f03e6079471f48e584821a3c34391e51b1604d433592230c32126c23d8e41147208e49158f750f564a9c4724e418d1e1a1c6c5866b0c3204d41208217038a166c11c8691147248ac8ef4d8ba3ca495c7208691147208e49158bc70386159c95392192511277e4ef8d8b20922ba491d8e0ea09306947954e4184821a448f292570b66165451c823924564124720861923bf4acc7084e41a3ca495c12082f7209208e491585b30b2a1a5c34786950d0e19b472085d1200e23ca720c68f0d22172c8ef8e40a56324d46ac8e0ea3cb077409a868f0d0e19ac91291e504821a4451c8239077615948ea8e11178d47960ee81350d1e1a1c33592250c32090451c8239245647947ba8bc7254f159c0ed4f758d2e1a54343869123c20b048c885671eea085a8f2c68f0d0e19ac30c81350d224a7c10b81c30b3646446c1507f8472174282fd07f25753ef695c8b089e571a8c82f85da94530bdc3488f2b1f7a125451491e4a53f0a4c79541dd8b66489411c81dd11e5383e70792baa48b095481851dfa3be30a4155919124d2005c8d98608a2df1a447954fbd85ee447c24a4f2b85ee482424a4e4194721a442e582f7058609640e385309c230a4c92241dd8b6607748b78c289b07159c7954c0d85ee19ac5f7c293058504be075812e97b32fbc6d38d8317b12fbe6068d8303c62fba606cc0d03ca38426c1c1ef03d2360a6f3cc4917d2079c5e94c519c663ef461f4c4b989638f40f28de69817302c7208ded03ca3142605cc0b17b2079c5f74c0b83e6302a853c68f0d0e4a9a83fd06b25494106707907e9c2715ec2bc8b3a922f28b459f87c3122d383e83592b69b5b004c9214d859b560f646d64c85a0820fa25f5cbeb17aa079c6264c7998f2079464241b383660d0a6c0c1ef03ca384a5d4c1e91b092e665cc81e71751319e63c81ed18cd35fe6f581ed1afd35d68bd8547007e429a361c6c305ed07762b3858303b9302e6c181ed1bd92fb668f8d290856348a5ebc29f256a0a6a5e6c29f0d870aac14e4073806201cc3618f8c978f35d45f08bd7178e07ac5e64be197c207c40f18bec97c32f846054d759aea07d40f481ef1b0107760ee83b69aeb14fc6ba81ed1b4914fe0f981e51c1d14e629f85391bd9311629d85410a8e3c2a614c5671f8530862b3822d1f852f860f38be0978b2f14220842d1d512f16747842f1d092eee6108bb7177610ac5e24c21984211042168c44984330a42178c209bc310b46f0529d88c6125293fd27f18322f3c0f38be2a4ff49fc6da81ed1aed49fe0f281f31c3537166de8ceb085e37124efc9df0f862732930c5771441497e2a48584a4970a6c922c2c305ed490e01281c7247b040414e51fd8cd2137c8fe84bf020249128fec66909be12fc06b80e10539475e34b869524420a7414f8c9905ee095415692a29c1b301c6d081e51c19287e18c8a1ea16b07cc6ea5049838623ca6c5caeb0f862c725f3cc391baa079471748ef97ce362c4778bd09b1707a40f78d7a97cf38246ce81e5180523ce82490b491df078c5f3439b9d06) (ReplayFast.packedGroup 6 0x491a951d22507f54a7e51c8462a5131aa43355287889e12a48d985250825456e1128af08f4b08e4578475b8eb61e922c9c3a722b50f1601b8772810f139c27180870b260f1293ac6ab2255498e00c8100a17f010c1d190bea4af0e8c1b1524f8522020a3b4c00f00f1123e2f9827b049d101e27184e50be2101a204c4e509c2049c211848f08121d5c3b4440989c613940668408a4971abc28045a78a7a169a924c4d70f4d427e2d5909e9ce706840358e72812b024404a5243936601ac4b1523b80e201bc4a2522b8c5a1182911c51d0a2a161a910c6030bfe1a6290cc6290d32180c23145f98ac6077a2fbc5f90bee1a6282cc0a320b1430e35381ab21860cf28fec67d0c8947b619e817b0e621b8487e46e385ce1b8a8f2c5ad250d477e2dd85daa23b069c88e51d99d4e3abc2158e86a3af188423c8644a2670dd47d2818f07f5447689980c08dc701ac88e86e31f3d475608786210d420cf439886e10eca1ea48cd9127085e1902226c10f08f2113287ec1a121f9474e3519128a3730dd4885470d8aee1a7404f8faf0e1a3eb231ec69d22521df43bf87a90f3218f48d3c67d0bb912861758f9e889716fc19484e30e621cd4396876522d61e24250844a804300841e851a38a9a3db28cec5690d314576051915c9ac7358c6c6516f8aa23db2859d0b3058545762de85db0e1a088a23bc69d08ed03ce2dd80f2976b15dc5da50e7830606248dc928101fa44d2871c04506c5429e2ce83caa1371a3c34185eca11715f42bf8fc4866f047c87a8f8715e2374207ccc6921921d4c38940f38d4a426c19b400581f20014079507f8ac20ea42c250758a9214742c14bc38d462f0a72ac3511ca9417e1198a5ea0bb11046ba50499d060e5c7504d838a8a439a5b6c53d16d930be01a8c2e8ec7130c3b14315841a0c522cdc59b1b0514e62a385389f231a748e94f8b8ca247b27bac64d24c53da616c90749ebf00cc8d34f138ca2422a77bc6311ed12bc62b691d484b7139c82e41dd8652438a09ac1dd04b604d47898af10d0e44ac11c8a5f08f63bdc74e4f138d1e1a1c2ae85951ebe19aa578c1dd026a2cc452991c70d1e1a1c3488f130cd619bc30c91450936135c24b84191eea01fc00a8af124a63f027bac05523b13c4e09a825b03ba1a1c789849a9ebf186c2c34a2f945e47c2789d06920c619a41c0829b00824ad22cac5e124ad0e06334829e826b077403b83810b2a04d43a04ef79dee07c40f58d7c9def37940f18e3a9d2b0b9c17489f48b2b1a3c34383810cd6186409a8595048a085c11c9225038a166c91583b31cab159429845958702077412d81b30d220eb472a87ab249a085c2ca8fc09cab07741d6838104b6170e7518c9107ca3a0a2cac23922f10e060ee825b00ee06cc34386910b2a16c42d992251dee18643a085c3225608e41d9922b1f9215941c0928907da478448487ab1d29170e34881dd1dee01d4343866920d2170c12d84951ed20e9c30c85b10b2a01dc06280c7047208549158e5505324884875816d24ea3a349344e558d1e326472a831504cd3bde2d881dd04b616cc912859500ee01d434786870cda03140638239042a0a6c14f922b1caa372477b83b30aca17441f6809302ca31c274ace9519260f647434ef78d1e16c40ee80c7018a01dc03a825b05361a1c336829f193230842d9922503661a4408084dd092a3da43d58e3f9b3a3a840f38e089c2310d46ba4b3f9c62078c6ec4b3987c6324212dc24504b52cc6008801900fd2a5e59f8a2516622ce2512ca97249d096e347868704b619ac1498241144a077434891c705ee471461091ad0472499c10b4a2584b628942e7922b15e2295e0e28216944b077403b807504b61a3c3438691144a090409a8c210cd6384491282f7023e49b43a083b2944b077403a825b14ae1a3c3438691075a09043358c21253e135c34ac6951f81277e491892f0802245234ac5990795170e34786950d0e28947c8448183ce3312191c42d1ae9096e24090a709b60c8c4ef85b304b6077412085950b9e297c2e58691238e0bdc1e88ed91c7d12060ee89df0b9e297c34383232256172c2d9825b04821a442ca848105ee3b6423744818902277c2d982410646096c92b859505ee07742e586910b9e297c76c915906ce0e32240c25b13be173c12081dd14be0c8c2e580a90b660d9c34892570b2a471c17b80c724563b6471f8c710b8619a48d98dad0901170e34786870b853b669248f8693bf0c8c343912b13bd396672c8ed907223bb272cc39707163c4a4efc9df0646096c0ee8e590482495417b49df83ba096c72c85b306ce0c8c92b838d06461a1c89581dd04b60c8c12085b306ce169416285b513be3ade77483e31981294e009801b00fd170e33685c314a5396602a91a29c8315dc82f4e2f9baa38bc0f38f3884b7090412d491799823c641ec8ee88b9315742e8425b8b6648942e48323058a0bdc48b825a93330dd487a491783ba01dc343912b0b2a39044cc84c106ea245a720c4c10d0e44ac72090f5122d096e0ee832305ee172403b82c504b626661b483b284b713042d98687225616542d285b506a23904054837504b606b426d89991cb212068c882590901396672c8d7f2562235a72cc8db210a24d212dc1dd0b2a39041f6856506a201dc03a8687225619a42d985950d1e47f492184df029a)))) (q (q (ReplayFast.packedGroup 6 0x220e34e869f126d21ee0d78342896f08dc25b480190f6220c40080a113e920c6418911f10893c3e34e8e738aee39ca286c35306aa14325cdc06b173512de11d84b691bb117446847558fba0d4c83192c1106e235404b929a896f23743ee875511aa3c3c25b47558fba3c3c46e8f49119602841e090890eaa1b5406081a1101d12de1a983551e26194441b84b70982135c46c8f6b812e3daa7a4c5cf06a20d4c05983fc9e1f1f74035880e9dfb0d441a985c507f9365e7a48efd08563d52168c84105a2418c48942d185a205144878143116a3e843f18f0f119a365c919531186a20d4c2da85bb07fa23da6cbc5b1046e365a787c2d103123e843f19233028a243c0a188b50c9604dc7875233869e0d4c3dc4f0f8b4a1a9c0d4835106a616c448a84c51e1d3e861688145121e050c45a864b031204dc1a7835106a613143dc85a5048223340d586a70b622454787c9e511ee0ff42da8f2a9b2f219c172891496af17141fa4a2586a20d4c04f80a11e1d221624589188ce70d441aa810d021e4c4a25cc0b30ce50b466cb88851d1205bc0b68197035e06b40d888cd0fc612e445a8913102a0d441aa91f32006194c44c829505a219b434286a908c6245448c8a251f4112e60b681b1122606bc46686a7035a1f8c0b78815032e03947b284b9121e0d441aa93110c16246424582eb24662d5c989c899223e242a988c64b027a0d441a986710b6224544f282e51e1f23dc33988669b2f09a46cb4d938516364a6cbc027002a04140b74d1b8c06104a63dcf0f18f533ee7528ddd04fe3b22672cce50516346a672cd9719f609dc6724d9784ea0a346cb527b8cce198434c49b39366123424389ba93672ab424589b29b73095417c414b829649ea652cee91e7a11046a64a49898a134c2678a4898e7329463980391b71329601b803f19494c3e1bd8ed98c623b6294cc28504fe3b4a4cfd205133e03bc4de4e4d852e0be23bbcf3d1a9a3c646ea87771c993a3e4f98479165d370e6df8ddf085a33ca622c5fb083114e662285391b8614d46e04cd78c620bd230ac6ad0c29333e74284211d1d332e6678ccb0856335a907d2f9198938867108616a4130bf470040a5815202941e749d19e320f64660420584462742004c2fd001208127cbc479021e3e5c226402b86c600ac1b051a7833e131c27c47879b5e07bc60946f589a63caa35bc1a9241d15663189208880712a4586437386ea4af2016c04b0ab20d340168535037e02142c887870dea1adc35d840306e512be2ce84af07a1461e1899178a19b488420c507d895e429a039c4b102ca137a002c0730e02025c36d80049feb12a420c4d1b9a3609e41448e629a3734cc1398d1a9fdf41f405e46ed821a1bb47b44fe18336025c7f74fc7863242027d2c2d11c1d1dc694c8f8e8ea30e241b0450b816e0922253c4ed21991276863826687d713547fa41758782192c09e90a5094e1dc40ba875107d510361158fc28187033424e82890a16103205ec0bd02ea030a7aec69d0e621ccc3d4879914d7469c32249f5864e043437849ef830e0c4a4f2c4c50782129a4e2c62b05820b0c12c82f8894f13e453584a68447088c4fa44ef83d207b4322422389de1a742bb8241129a088c4cb819b046e269c04f80971fc23eba277c24313e5088e11182411299088e12181af13e227bc4f98237134e088c2de89c509de27d44f2869d0aee17744f6cfc72195088e0d789f3134e074404f85bd04461c4c3c089ed13de27c60a284db02d927b64f9918d261d13be83189f1035227cc05b81af06860b14356832b13ea15dc7ae89ed0c62047c2778fa508f616244ed808100de3122277c9f513e213bc232849b0c7a2fb41ba860b134e447c56585cf016648848c3530fa0c627c2986c2e91f3d4c2e1778ef6849f17cc17e824e97db16f45d5c6a31756474a5e2cbc517d94c069808cc8a6132c3488f5307875a2b1a982c29105f14c0e0988aab83462aaa82ad0551b954c0677883e51e8d4be697c8eeca5ff1a4452f82c0a5fb165c1e851e9992247a474152fb961a450414d4da787ca369a97cc3e51e854bde56387410746145c8fb52f587ca376a92fc56124bd333e20f8435199d1b1e01b8f8d0d8e0262979ce871d4e10b469251dd85d24772501ca0305ce2c2a978c095042d4bbe79d8f1907be3302976c51d0a2a160a975c5210a32160a974c5230a36160a973c0951f814b2e87a8af11ded3d2e12b82ba9e0315349654ef9a1c205a26b2c32d065e0a4412f4d5d9aba3594780842d1e9535766ae843708463be2972c1a3034e254a971d1e50cd51da600b8768a5c30eac8174fa1a3a63e8495d52df828a06c426c816a894b132c25245cd8662173434c52dd835a05b296dc4d923514b6635584d70a0105367bf86650a0505260a68148a5af06d428152d5873e4b322ebc5770bad4b4e1778ff0829f053c32d831286771cdc19d51658ac245628aac3b322aa0eea31fd1650c7d4b460c08168a59f059408052cd8aa60d82965c3a106c144ce3438685226505260a48028a593117422d818f0d220fea54dca9b0671008601085309563025c55852c787ea0fdc348818f08c54b160c484bea587194425f50a1829e4282960c6ab09ae4a147c546558caa195c29852bf8ca219b295ec0a907f54ae604783d0a5670e2424d52b1802600940805247801e) (q (ReplayFast.packedGroup 6 0x6ac09e89e486b3220c192823f093e23dc480890511fa13843b184c30c96216c27986230f021e342de886315fe12da11fc23f106e231a11fc35506a64284499849f06b224ec11f893f1232133c8f787790e9a20443fb90d70cea241c865820710f119d639d81350ce920de24f8359127608fc49f8919099e47bc3bc876b10221fdc1a98f131266429444a423f90220d5411f86c1126508fe1ac893b06a21fdc8db89071232133c24f824701f240f43bc874d219608fa408c359127621543fb8919093e0d4c1aa824101f2204426f90a11aae231a408c35912762464267849f0fee090407c903d0efe1e64353834f06a63c942d285b1127e20dc2ed47f7902221e43fb88c906b224ec48c84cf093e06a427a877f0f321de43a683531196025c42a8f131266432c48388cd01f21a9c89d8b57127d23363fb88c906b224ec0d48919099e090c49f88371e55232e3fb881110f2027c1ac893b1232133c24f81a9220613d2408c359127612dc3538f49120e1fdc4648919099e127c0d484f50efe1e648ef881091931694844467987be19e2457c1a921612256233890686b324641a7835306aa2254831885506b21fdc456c0971f8232fc6538669112f10ac6644359a06e24cc3558919069e0d441a9835524d244ac48383c11db63c5c1ac840111ea1244493489592321aac81b906320d224cc42a87f70992224e04b8cc2910b0d4c1aa9138847f08fc43c473b86a20d4c39d482b8142027c41e8f4910551d0e25b882a85e314dc1788742900b14ac28c85270a420d441aa86210c46206488f880491030b84176821c90d30d441aa86210c464a6a430c1cf20b1216e1a88355112e447c47c47e786a20d543f3483b86a20d5442d911f10d1209e1a883550c42188c4184811847624fa3efc91d223e22723eecccf086a107c75447c58b6a0fd239dc0a907f91ace2dd85bd12023d2443844bf814206a463c449f893e1f7439d449f8f8a12fc24f86b2897f119425f87c4893f127c40f847d104d1f16485852b0a32149c29087c5124d1f7623c846b10291f1624288188e77246423688268d67244c44288148a5f025c80b44bfa43a1a141a8835523c6117224fc35108ca0d5422e818f06a6487434883fd030e1a3425f8685004e0054242847f1266241c49d88e32256040442a87f701d6025c1e08c60831b063434c440582860c3a0dec1bd0a82163c8928f8c87870a2c1448d6686e3090c07c434599aa0d141b88ede868f0d1c1a989d0868b0f5c1a2437187be32a21a3c34f1dd10d161f28cb6809b0d3c1a88f11009a14bc61c81ed0a324a842908371187107b60f68e3b03ca37920f6c1f303da35f2026c7dd25420d441aa911f11d201341a2834705de03e440888f50346475447343479d3a0d160f78dd4809b4a841a7804d184636fc1a781f307863bfa026d2a1068a0134440834725420b84408434786aa377c1a98dcd110236c42028317068e127c47544058a32148425b903f1afa161c0f68de4868f0ccc842883b11c623b21a2d2a1009a22041a2834704e607cc1e18ed0868b4a84026834503e607bc0f283c31d5a0aac71d43c38a3214841b8cb650fbe01ac4084347868e009c00a8104868b14ac013801504c60d14082834786aa39b468a842d11cd0d16440827304f234bc44a8881049a22bc295802704c6009c00a9105020d013695088810a56009c0268263182901365e98893180e151c43092a111023054950835106aa447c47483531866310c61687c50a56009c1a282ab04ca2fa417d804d11d6101420083470e761ad435983c306e1224e1aa8c4325422204295802706a209b45fc826304ca447c17d88e911d610044734861806600fc5e948378b7a16ec4838f4910f1203e0c493108fbb0d3c1a98c2318660f645d24755869e0d544e18f030e9f359c2168f4c82431a34335410b8a561464293852106a20d54085812108c6206233ac1ad004e0054082904682c7131486c40f982c603e4233c35106a649a207cc75511b2138425b886106520d5446580a301f22354360850d09f220dc2608137033e119c27a87790d7a224c468810f101d119e27c8187119a1d5446c835106aa119423388dc81f31d5446588d9096e218426283c1219643643a7874d115a1db43bc8675106e435c0fd80f88ceb1e0c33a91a68eab058c013801506a20d4c1aa86ab206e23543aa88c922561244466926920c6203c08088d11196263c41b4755a06e23540b1835106a60e2493488cb119a0f0482b4163896e09240b1931689f30d4c1aa92c282c71f743aa88d903524c5426084b710c2058c46a90cb0e9a1de427c869f11c1058e0d484c106a60d5485086c1106e233404b81630cf138662328e1882c722b409c86cd0da21b9c3bf8163159e406a3aacb570eaa232a98ac50d11aa2d5c98a88cb0eaa236298bcb5711954c561a98b57225e232a960c1a9220613e2857c5bd1e55224e1a88355223e224c086880e96af0d441a98b56896f08e425b5057869e0d4c85788c8a06f135c2864c678d3a319a63cd03709f1319e05085bb0aee415a4b6c2b303bd23ae1a98355115e428447548bf98ce07cc63c46ef8336240445f881f1226139c050832502724b04377896ca5830d441aa810d021e4a6e450911f123d42261a783531f811f9e3eb911f0fcd3e860bf8fb89107220c49d86a3127d) (ReplayFast.packedGroup 6 0xd3c1a983551e463bd41ec8ccc82c30134264801d069e0d4c20088b902c2399c7708ebd1b9e31cc1ad85f482c30d441a9835507824b1c458412f910e24ac16f86d882171a34336404d847e05d448a869d003a22d4026810b21ca219a085c15305a21374489849f098213cc3bc874d06aa0d4c850890f219622bc47b86750fc501360ba835506a6007445a90a1121e0d3c42084cd009a244c26f819f0f7224542d282151e56203c65d404d8d56007445a8653009a19bc10a928519750136355884102ea245400e88b50ca60d541a990a1121e009c1a7801506a2013433585a5042a32ec0c4931107ee23dc1e08ebb196a3b6c6e581571a8a041c00e88b5047e127c1349245113235d416b91ba809b0d3c1a986691f8100b66708cbd1dca0f7c658401d847e127c00e90370a1a1304016804d048a090407c819d06320ba480f8869126e15dc4ee404d805a007428684c106aa1b0481b823f109a1a7c24f84f30efa1dfc3d48799009a0914428404d904e127c2bb86451f5e0ba43a1402d803a143426084f9026e0d543609037064a08fc24f802d109a1f2c34f81a909ee1e1441587fb09c20d441aa901d13ea20c2016c01d0a1a130427c8189206e0bec11f802d0d3e220c77e812e805b05840138355003a1b0400a8101005a143426084f9031606240bf8651206e13ac17d823f093e14ac1a88353021603e43568fb9058a0bbc1339011009a484c1fe8699025e187c815877d0f52448c3204161804e0d5400e86c1002a0404016850d098213e40c48137206e0bec11f849f0a5614641a883530c3a1d54909849507fa447c09784e10d3e067c815877b0f0a1b9c1f588010fa504be3f780970ddd042e18c802d003a14342609037047e127c08587ef05d246fa085c34f06aa025c62e402d803a143426084f9031204dc81b8325047e127c48987e3144a1a7c7c286731029008e0d192ba803b0d6401686ab06a20d4c831801d0a0e41a40c183f70046210441e84c92259008e3d384cd0046224c3f1402381f20c64266823f093e14ac28c85270a42091c0118819110a204a011c6a105d604ba00ec2e504421304016906306b20d4c1aa801d1e9212dc199802310a2241412383c113be3c5a011c23b003b08841a78353003a21d42d88fc0803b0884260802d20c60d6400e885116ae436441e401d85ca0884260802305f6009c016906302a20d6409e84e3064a08fc00e80f90d42067418c81b716ae091c19d88f9214a16fc0518775244e1bc437587370c3e0584085927286771a843de833b0ee9091e07c8319033a08fc350813d06a20d5488f88a906721cd4374872b02c242940758812836f03e418c86a1027a0d441a981b724d2436448241b781f22ac43f9401d869e0d4c7ee8fc1003a09043f992eb207e025c45f8c7520222e6200ecff1036e0cac274852b003a008c2908b57048e178c05a927b032a0ad422c863285cb08842608359122a2d5c47b823b21b2219a110c4c106b208fc1a883530d3a088417283710b6a16ec1fa88f685cb08fc1a8835505c90dc632584e3064a0d3c3c68789244e1cac3ca88f721323d244338fb12275088611f869d098200b483183590c96138c192835106a60d54110882706e21e34913872b107a1ef4963884486e30d441a985b50b760fd441e42218ba600b41ac864b09c61aac192823f069e0d4c1aa837101f206dc7e085a50cd209047dc92eb0baa0c6c1108097094b329c44b8cbe84431a7424f8221094a1f4c2bb87970f2a0bbc3d48789100a47ac3eb45d58aee3b12252c69d0442175a1b8c31909820d64325834f06a60d547e0866921021cd4374872b20761294072842f19410d661a783531f8205d4497802d20c61aac11f869d1092243c26a83710baa06d41a783550b4a19a41ac83191d7e3acc2158ec88bab2124487834f06a60d5445687ea86e304e43d3906901f21fac18c8ab086b31cec24f84b701f221b47dc85bd058a17520bac5b1211100b60168175048a24ac11f83710d3e127c3f591290f0a1cdc986417582ea00b41b884c5093e40f43bc876b214a2d5c11f849f11ee1d8c1ac4175805a19e411f86a116ae24040ba85bf047621c233cc913099212dc4388b5721b22402324c401240d0d6642d82d321090b963108623262508862dd85bd0fc23d243e740bf8b7616f442d8f49107500b63ef823f06a20d4c1aa867906b200b448a8937125e1d8c9638922805b19e41ac8f4911060c9411f802d09c6192c1108869122621c435987ef0d021edc264809f0da21e643b685db21320f7c05f81a1103d088632584e31e92220c192823f093e0d441a984c509e61e0411087c50f190886310862310760b943f3402d864a08fc24f834f06a20d4c1aa890f125621b439d87eb099e1384279809f17da16f40d490170ef21dfc7958fcf0f121b441ef83e5044219240608ed7005a3b7233cc883093e0d3c33c84b70fee16ec0ba890f12561fac26781a921f23ec479546799106127c33d8175121e24ac49787eb099e13cc0d590f90efe3cac36886788fef24dc497816310e91f7e233835904721f7c2dd85bf10e91f7e2738883064a08fc24f8175121e24ac497886d099e47bc3bc87811f9e1cec3c6824101f2407c1808c688e770d441aa86210c461f7a0bac73b098a05d239dc325047e21a494a89128cf719ec2dd8937125e))) (q (q (ReplayFast.packedGroup 6 0x8640e286b307d60922261c4c10cde194426146b3883a04b41228a570b4a1acc0d5871b09a6213c2de90408e3717d480f46b3825a20d446d819f0d6510c60e3843105311bc62638782843f087c12086f08deb146c0e18523038a160c6b846f18036070c0e280131b1237dc0f2807917e5087e09681c5043e20d446b819f06e2236c2de84d30ce63caa10fc1c507d6087c3788319038a213c339812d0b7a212c35381ab1c1e42ac16785f5105d1bc60e28d87038637d428d852306e2079c2c18e468d6716f437a421f838e071481888bd038e07148188833043e1aca377d30d1189087e0e381c5206222ac0968245118216f40cf84d31fd62f0c3e1877903d6087a375c1d102591b7e3998799038a19cc95b46dd89ca138c48d46d99ab2235c0d2880a88cf070c70b846718dd1ace0968681843219ee12484b70386071410b85e711e519e612292e88bb704b404f85bd038a085c2d285db0f3a1b4c561881b0ff219d60d790dc8ce7169410b4459838e071422c464983d235f22eec5770bb919060e1927e8c67156424a45f5838e070c2ac8908825b04b411d85f4890332042408c748c230f6c1f38cb48beb04b411c852a8baf175c0e18e3f03862cfa2ebc1c30ae238fc0f581f11af517560e381c31bfe36440f38e688b17028488e452b8036070c009807925d223ca293cd911b3a09bc677452190960c6445e44d1a54a41ac5d044c3898624a4290884a8987134442384c3107d134626384d11219148626589108a33069c95d450d8ab2125a27cc2e910a513de45f8b99172d13ae0c78234896f006c009807888cf079c65143eb8b62085a096c12d06e316c452b412d86e220a4096906310dd04b6096885f08ce0fac25b87c287d7071c1f544b788ce0dc44148865099e1324437886b0d562b2a1b8c35910ba119c096885f10e61a940e3819d06e20c6414e829b01ca0b14275437190ae0dc41ac885d025a217c42b831d033a21cc35284b709d70ce439a86e920761304233812d10be128c266886f10d61aac95f43eb858a0fac25bc12d10be0b743fe44a389a641da233c8730c1621dc43287fd025a217c0d182eb090a4982096c2410f9a1ff4233812d0036070c2918013048601e4035927f1f6e306a24fc1c70a36148c72f8e610bce160a233c7fd10ee0d6442e81c700360714009824104861f3403c887325d201ac2bb845997ea0bf45fd443190f64ac2096c1c70c1604b46c683eb8536215a096c2c5083a182c0e3843110ae0a7417780e510b21ff4086887706b2217400d851b0a46071400982410f9a01e4035812d0dbe1c6c7b48b1505fa2f240f383eb17e904b60d0806b025910c620e828b04ee09043e681c70036004c3fe807900d62f2a20ec2410803006c28d81c30a46004c03c927f07d7090c2c1437181d21ff21adce1d1b6e079460d4359838e07148184355834a11fc27d435380864bda1a8c2ef23150d3e34686851f420c4a1a3c5cf24a50cee22786dc85a716ec0b042a793863c1c70c874e848f179c7e0423f8d4e4472110c43508423bd20dbc4330862107477d4175993e3b0c0ac8d2c8177067c26980970175030e0ab80c282c31a945cf41438dae05a2097c1df11e504560388bc081f3133c3e140bf8b7a27b495b404d83023ee2013c68f0cd900560ba8014803b194c71b4015809a007411f835306aa02fc46190a1125e009c4418937002a277c264849f069e0d441a98355258e24141e08edb09e640b407c4015817e0d541a9801d118642844978351002a248c96391fb120903e61a88355223e2294311849f1046043416c904f0c8100561aa834f1dce08fc02680bf003a230c1aa8353214224bc2648015004e24dc0b08621028614ac28c812f0c3a400c8f991af0b16229443d811501f2412c1698d2282c318841aa8353214224bc24f8611111a194c88292290496229408a86490ece1d843918779054e40f456782c501f2065c1a1412f86aa3cd2013d063002b013405f835506a6007446190a1125e132411f849f10a204ec097893702c224141e08347002a277c49184a30ede1d948938822802b2144013834f002a12440808823245a23c20b0c0bf06aa0d4c00e88c32142119c42883550fe6025c0b089df197d05861a8835306aa4b1a097c0bf06aa0d4c00e88c3214224bc428813b009a132411f849f069e13c434f902b09be1de43a6812f10ea432c48284670fe606dc04b8cab085a3e22097c35506a642844978f49225e241205fc0bf069e0d4c7e082150cd201341a78353025e41540b08f2107b23bc20b0c037009a007411f835306aa18443078f8d0df21c1c0b0842b07b23c5a0b0c34f06a63b6c7ff8e48825f0d3c1aa84a4817f01340b09233042a04bc26480bf036d04be28c8653206232ec0bf824701f2435c286804d047e1cec42484d5067619b434286ab044204ba19dc04d21ae143442484d50a32194c8188cbb02fe091c07c823f0a560d3c1a9861d235e491444e82d305cb3a0464a40bf8a3205843299233042a40c465d817f048e03e486b85a5009a08fc2648401017e0b463558506848f1ab41a191af0cd902fe1a88355017e1acc48f884d223e067445082d31c1d02fe24f90851afe0b4c05f4221893e24ac84282c505a6493444e41618a1a007445d804d09920074295802706a20d540db840102c222e488f8266836f) (ReplayFast.packedGroup 6 0x44c3f487c70fea138c32587ba822704b40e885bd013e1ec438986d302aa2b0c41241118036004c03c812d06521fc44968821114624f404f84e3027a068437682fd0601041e07f82cf10f60b140d789f1025a0ca40e381c3020e04443f8892d013e138c09e811311461564490893d104211e408781a100d643b2089c12d038e006c0e18523002605ca088c2cf01fe06bc4f88107025a071c00d81c30a46004c08887e90c96044c3ea8173849a07446b9828b1c063edc70081f300f22f7a089c0ff035e27c43f484e3025a16f443d82c50652071c0e185590fca1fd43e384790c421a742bb855a822303fc16781af10f627c4083811125d20bd400d801300f2087c0e381c30ab21b7434e812d0b7a0ca440d88170aee192c3108f70822304440d08824822303fc0d789f1022204b404f8329038e070c49888a709c604f42ac8925104a043c3798ac282230054096809f0a5a148c28d8529004203fc43d82c5049a05cc126812d0652071c0dd81c3038a07447d68b631be635cc6fe870f0e2607fc0fe82ff039607241a5871d02fa0a9408981110c4e18947fe4173825a027c07f887b058a05cc0e88fad0e220a8a0aac70d0259041e15487d081ff041c33c837114ae04b407f884f0f92027c08385710b4a17643ce86d315861fe2083c0ff02aa10041208835020e070c233927e820f05540e381c3020e086c6c78dfb03ce397a083c155020e070c67f8ce903ce34c210dc0ff038620b40aa821b0802090441a826f086249fa200c1550386142a0aac1c7038a40c407f883302aa20b418b88350482090c25b87c9109e1fe410f885282ab03fc0aa8401048220d2200c21b02aa071c0e2903101fe20cc35581c3048a213c2338bc7058a1fe40d18459080220e222cc57900e21162233d28d01fe086c16284318d56006c00987f900fe068c200d12b092220fc429846523aa210a0aac12d043219ec07f87c9038e07148188833043604b40e192d3096e20bc21887f881ff086c0e381c5206204b40e180ff02aa1f641b887f125d2100425b864106361f4496987d50fea07442bb92091bf1100609681550d01041e0128013020d055610d82d109ae0552168c1b505a1055600a821b038a19e410b82410d56071c818852d0a3614a429180210802055483486691b5910060e1801308ce385c1b48ec503ce415207fc4f901fe02dc200450b896e49fa27cc3710a15130e35590ba81ff07141f580b701fe0b3e0968219049105560aa88ab063a21f20aac319063621fa07fc155048603fc18d82a9911602dc00d801300f21ffc974821d043f01ac16740ff838e071481881550486086c7f882c5033600940e1801310fa230410f888f0ab222dc07f8807118a11e4310810f19ca03a434e860b0f59087e0e381c5206221f409680250386004c0e888b3020e03bc671827319f9055610d8ff1058a066c096809f016e071c0e290310652006c0e1801325a601e410f888f118a201c31181d100d604341548b470e421b4c0be81550171087e05b801b0026086c03c92d3033604b40e381c30272087c453882508630744035830105fa2f7a10fc0b70036004c10d807925a6087c401824300d6228c97482cf8aee116210fc0b7043e0bf41674301825a070c0e281d100d62f72167c01b002601e409681c3038a090c37a81d117b9087e09681c70386087c12181d125d220842bb8e00843f04b404f8329038e2dac376421b838e0714818812d0652070c10f821b06020b3c1208431117a212c3f682ff05fa066c0e8809f16c624e4376881c886310c436f84e1059e09041b883010436087c0e381c5206204b419488c10fe20bfc17e809f127a1bb4410443194ae1b7c1678241025a16f42d28f2b09821a8c26984c50bb61f22167c2cf11ae0dc446d81c50dbe085c09685bd0b4a1c6c79542cf838e0714818821b0a420c0421884d3059e1f0a218c1c7038a40c410d8301043e20cc17e812d038e070c0e88dfe8603071c0e29031025a0ca40e18301086213e412186a90b62091444888350e461f6c2ac809f119e130c2fa880b11be043c72944318602086c0e381c5206222f4425889f11ae0c6c218888889f30c0410d81c7038a40c427c85d51182228c46d831b111610c617784308bab0c0427c821b043e071c0e29031025a16f435988ab05fa1c6c5e185710ba9142e09682190a151ace120852a89f3071c0e18835105e213c12085590d461fe442987c91ce6210a180c21b043e071c0e29031025a0ca40e1852109c21b7c35384f90d6620cc417884f060216f42fa91f10ef21e143c487370c3e48fc7cf46b3838e0714818821b0a4213e435386df025a0c6444788c10b7a17d452b85a5215513e62d886a90d6620bc26185f509f24212359c1c50b62086c0e390310d520c6444784c30dde17d4837421b84361acc375882f0e76128c448473b838e0714818888f105e04e412082430faa228c3518a908dd7070c3758e168dbf06ac0d4819f106a09043e446b38436227c42586b3025a070c0e88c7c8d6704b40e282170b4a16c449a80970b7a1fb4120909d11ad10763a08e1484370714096841d0d66235c425821b0fda091449a85bd042e169484e421b8d66107446b884b038e071481888bd043e04b40e1809718fa085c10d85b1126a1b7c7e34723915604e441a471b89a620d2359c41d025a)) (q (ReplayFast.packedGroup 6 0x7d45e9480f8bee1bac14e47cb8c0a0a6a3dac7cb0f6a0a146aa480b8d720afa403c48b1569201635c82c28b47168c0e448038dde3eda400c9ab15122a32322c69d0c891ffe4d590c913d11ff62b0922a8ff7036413147f98ade072202ec05d070d1fde902899f13e51f663ec821c8feb1d9c0ec47f38d721a623f8c46524a91fbe35981de800f3e6400347ed887a1d3a3f5c74f08824082253c4a70c5a07223f4c51708251f9e1bd856e8fcb06944a54401880248e23f1c0db20011f866498635192d1f7e6a08d4a8d7318bc31581c88ab71ae42ad459d8b3a1a623edc27b19111f664de8abd202a2b123ebc6eb05951f5604480b48c6f1f5431b8ed50c723b4231bc6370c763b4a3eace7f1cfa18d473c47d38ade07723e8cf791f811f3e2b5896c8f9b114c96184de8f971ed467746c38d860be23e4ce7f051e34723cbc7971d911f1e33185f68f8b0aac8b147bd86a206523ddc7bb0f7a251407789408f7b03ac07689588f7725344b280e912b51ee64d9821c8f6f023c0ca47b585060a1c6ee47b38b0e0be417b855f17dd1eb629e8c6a8f37072c22e4797851e34b23c6c28f1da5098e375826287a716741e944b5896a0632186c30d04251e0e328815084db1e0c141826d1a251e0e69082791cad1dd66eb815918e90e3664081e31921045e72c838c81c7045c071476f849a0322250c4a12385195e3d18b0c878f0f1c32b92c507f9013612a804c86770e7c19d476d815608d23b3c05b00ae06523b1c0e10c0e103a205c5f108151d862a3879a8eb33bdc20b4755803e04123a7c74f0eaa357c21d8d388eab10942138d428e9f34f46b5474d8ca619b23a1c08d03291cee0d790468e470a3c82e42338466499a274c19506a21bca02ec4e900b91c862748ac8886313a4218471d89d2433238dc4e924f51276274849c8b9b13a42e6471189d22ae2387c4e924311c36274919e8deb13a491045f789d217da379c4e91ef51bbe27491b08ddb13a47fd46eb89d2431a36fc4e9221d036e27480da843713a410d46dd89d2408a36cc4e920111b1627487b48d6713a480340d189d2034234cc4e90d31065627481948d07067418c8a9b20751a0628f85ff212a0b0a33dc2eb218519e60ab86c68a4317c429044e9a01613a45c54655876a15842c14641844a085a314c5170b05189e81482c28c4b15942c485f58ac20ed22edc23b2051175e12185888bab147c30e444788460e44223455b92a6253c2388956888f111c2ad8759228d172e2b185848b830aac17a45658bce3fca2adc4470f6514fe24a83b489db0ba456b44e989d213b454b4531883217ec326866c87070d8c1b0800d0a260e0a297c1f103de30d21a7c4d720d10136177834f12e20afc341804c8a5714ac4d3848b150d14ae23e847f135914a657890f488e711cc4f5847113cd11ce2398b2888170334216840a8a43151c01f842b1c4104663d18266800f001c08c845c8a37395c6ce82791a41142e269852e82c316f40b0405d80ba35a2250c7850e6e128227cc0b1005113462699084896f005410791890391127e2fd91e7200503d60d49042800f116c87a862904c50006000800701e9119e11d917888b3148c2b1856100c200a2219c6510cd510c62b2919c802b00548f2441d802a49e220dc01525c5100600a8654829300540a44371802a3be21a8c01521c10c0600a90e685ff005485142cf802a422a154c015213d0a9600a919085470054875424f802a4682126c0152269088600a9112843f0054657421b802a434a0ffc0151e7d07f600a85c083bb00547e241d3802a3a620e5c0151ecd00a600a80288393005429841c7957608720e2c6030956106a0c6c18b031906ee219822082fb09dc1274107820e2f820b9c6a72515058e0d592e4827b045c7a5412d81aa3592055c015043204b4055411386662632088c5cb243d041e0f7853e81ff135450340cf827e4a0205fc6a1237900966fb81e517e500861b880bf0386385c05f8daf025a074c07f852b038a085c2d280211e26044435980b7020e02fc0a9852d038e00940dd81c303c6079c089855908364ba424f8ecb1c8e328c1a680cf03fa00dc3624113825a224445185bd09a10446083812d022207f429580b7017e03fc0a981c70a36070c00981d11bf635dc63e824d0d8e151c20e4111817e04b40e181c503a237d2083c3710222071c0e2903101fe044c09681c7038a40c412288c1048222ac2de80ff035a02fc29481ab20ee410426085a502de05b474687b920a219c205fc0ff20c6041c0108f13027a071410b85a5048a09040d681c72062146c05f81731fb649a4054907f0b6a04d42eb82c502c6230446d83171115058e70788d702c6234a0b9c12d120623fc47d85bd02c7131479540bf838e0714818812d0b7e028c0b1817311ae02fc494417381fe04b40e381c30d463cac0ee84c1098a3a24469889b1c1e0b1415d4163825a230449a8163125902a60548f728043005407f852d0a3614a42918e8d0042055626d92dc827b03fc083824120c61b62083c371020d044e83188bc817301ac05c4107820e044609681c7038a40c43ec809f118204444478fad0e261b4c56188068223071c0e290310386156445b88c51e1e201a083c0ff059e1ab40d789f10036004c083835100f24ba408881130faa200c10f88a6822704b42de832903a2) (ReplayFast.packedGroup 6 0xe9c1248217041624242ac874f0cf505264888077018e031401088b905f20bdc1d3883f00aa16b409a85b30d7219ec42388d5003e21544898101029124566ba8c7507c6375a489c6630cba1fca0a4c021053a2a5c156819502924962488c055038a092410a88b905ee0e9c41f85ad0b6619ec48882350b9e49b2488c249045e3e0448848b985f20bdc02a8af10556456c2b68239204a085c0e18a7f0029205e15680d9102e06520e2c2450ed20be417b83a9074e244c28486af02fe060411d8af1038a22e410b92670bd9244e02a8245204a1da417c82f707520e9c41f823b15e2244c288909b042e245414982c3030e461c7e04915853a0954257491384762bc401085e30bd216ac2d7880f0cf607241bb83e912232a5c48b44afa2f23f021b5c3e3143907161d385090302065c0d886af249601541229025116e1da401082f904d20bdc1d4883f06d60e2416280630bc608ec2d585af15e219ec35c87f3058607142578293054e24444198d7507930f246064911948e293c7cb8996921f061c968490d9fea3f02485c52912132a5c44e4907851245ea16bc2d70439241698484949123099491a870c807b00f47fc41cb8396117c1d3846281b3036444848e59f0e0e9c88f47eb8fce07723a7c2930aa910a63f5874f087e10a21eac3e519050b9674082e511ca0f5464742d785da0b5a481c4851a491f7e3ef83df07ca34d2480c599079523fe8d985251fe912d625a871c905f49ac2fe80dd01b220bc13048fd843a15ec2bb8aae91f716641e842c98592271a47cc6a50b1522ee6dd92f518e910f68e4843d117523de19580530f9e297c435c6ad10d5167691a85f68b3316642ce40e981d204c247ac4a9082923c665383dd1db523b613b828b1b2123ae09881a5209923a66c28eec8e1f0fdc1fa910b0306063c77142d785ae26ba2efc5df0e1d1a2680790330d1246a2461cf2d1e7a375446188e79b063532472ce811919231e01f88c691c715ec2bc8b0a887b472460e843d1eb51fce19787f291c33b0c66181571a9d237e88587d091bb47dc54b48db8b5a1ae446a488f899e223a46ccb3d223d235e70f8c8107b238b246ac1350e35234e57883b291a31a747f048cf895e1a62466c7cf20be1a62465c4db02dd155e183855704cd23268ee8a02918f00dc01d8c5e918323048bc48c5812a053c8bc48c39a9a33040ab8ec09183053c6ca46298a3e18a2212c4251e9922fe0c28168917b0a941fd48bb9e1a10fc78248b984aa0c4c346882c85ff1ae417f48b78022403245ac67b152d22ce8b4821c914f229c14482731a2d229e72f82791a61229681388a483fb0aac37581fc914b1da4020807905fe4c148e24679851219e2442c1a3114d0dc601083708ff7068c4524681875222120c8c1910ff5171e3038680883b008420e43c78b8e0f1a458c5fd1fc91d36356874c869f1aac1a74605807e446a185c605061522b61d49164915712a428a83d1003e145c20c46b3839e1aca454c69d222d229e2de8fa4914b11ac8ea48a38d3a418233dd30f21e9030e01d80c286a74c1c1a9433788f219ea154c631066d0a8e01082a28443478411041fd8b5e008415481fd0add228654b9258913f0bb44bb489d9fa23cea44cc8991a3e108c742489b8f4626122d1c0210b4513b62768acd05ae2bea44cc41f086e348a3dac7b5226d225e7418d2108823a92405d1c5108d0aee40581c305751fb678d8cc307b23baa214c4290fda3bea44ac2e905ce27aa40dc81b05ce0bb458442ffa3c20bfa449cea31d060f8474f489181ba0652447ceeb1a9e11047a0424d80420932446c88d111e2a9c18d8ad8911f3a5c18e8a98911b28c474b8a2291173adc79b4889902619c22d1c1fd0b45074653d81d115a51fae81087eb20721d3a38ec0db0e39221e0fe8698910b425c77b9164894f129c34c48839932097a43fce171b5e0794609487d811e0f3243cc7671f8521de2fd829c90eb15fc0e448738bee41ea438caf1076d21be5788bc690db194c944486b8ca21a62434cb0d0d0210623dec1ad018a01d403b87bc83db07b46f341e990d207bc0f48d7690d32f3c0f18be290cf3b1c64f83e51d65212642488671b6a07bc60c486783e207d45e7485790ae36646bb81eb1b69215e42b81f103c6386a432cfd91801218e6d08ead03e6301a42fc5130e811bf637e8f8c90bb07bc0f18be88d6709ac359485b9e763cdc1ed8f18837b0d2c0de45298a521562412c825139a0ba44f14859836a032242bce0503ce39f242ac02102da05bc020835090a71ae44164851830e024c0e9484f81fa03ec3b7484d853a212e20b82a686170c2c06e826690932ffc6cc81f31cf9211e19781d30052065406e82c28293052495c484584ce0a62421c29d208e099a420cc091d6207cc6d1405d8dae3f347ed805c906b0344080470f8e1e48ac0e442db910220d416d82e313b120d641a821c907f010c92b483d8c5a15ba3f3c62d0fcd20ee7038d9b1073079c745483783d607c46bc483585da0ba44d84833a0aa31d2418cb391d3d20be19681948a231a14288482d858236e4161482b85620bda414c1d305ed209e70f83d71c59209617682e715d9208e1e78fc090434b2c54b481f8be6377240ecddb18ea0f7c6e5481b91ca275240ccc3f03de376a40bc08d0051205600b81d8902710cc26f48119bca))))) (q (q (q (ReplayFast.packedGroup 6 0x1622418c0d904cd20b657883b4905701ac0d08c6690470ef423d481d83ca38123f0c7e11935202e7508c0303e636723fcc28b1ced1fb60f78c488c93217432447c99b0236a23dec76721211afe7c386bf08b611742b591da8f2f2dfc83d411da596076457881db023a48aa38fc5bd255919263248bd28d374a646d882811bd11a263e48d988c23368473c828b1d5d166606c82648593220417182c8897f20c474144b38b320f3c25983f1032912be15283f488cf292c57b831915c50fae95d833d1f222d121b3c11f10d22392055c0ab065e0bda0e2caed0aee2baa055c1c50156452417c81c505260bdc05580810472471c1f58367042e119c28e862f0426471435591ad0ca62332233c081212a156424b915922561a1c7e092bd1ef10fae055849b08f622740e282f905ee02ac1b3ca5308ce02020e2c2f905ee02ac04080c7018a471c52981c500820a4482288291016271489886850d1a106a0e2c2f9053a0be417b80ab055e48040408239238e0714021836722de145486741c58102480411c81c5095e085a0e2c081038a49d4040847b11aa222a0e2c08109361aac46a90688293203c421411982322c32080d2fd06d502ae05582450202052417b82f90526071410a83eb097e450c0218511238a01e225fc215076615f42bf85eb0bca17dc80c8fc087d7085417c829305ee08ec12287690212144484d91c507d6125435785ed119a499c4f782c287d7156484a86a90d6507161f580ab820202ac17b82f9097e01d41498077029207143089275029202ac06280c700ee0bdc08082f9052612fc11c8075038a1a2410a87bc8d1300844608091257a1a444054611842a01dc06286330e2e00841d986290a9622f43e841c5818e0314159882b038a065225fc21701560bdc17c81010042119e2a7813508cd09e672d82791a5902ae080814900421da4124910b05ee12fc0558215044e08943e891430086154c3fc8829138902ae0108769116e092417c829305ee085c2a786110766010c03c88290156014c85946118aca40a491284eb226112fe1d681010292092417c82f7221612fc2adc2150fa112fe1248021042e11ce30c854f043e119e2d689128203040417c42b585164a4a127c7971b5d04060808149049e0bdc87a811f11ca0eb415a8467116e08ec2e384191f8212a43e0446785ee43d408483ad0aaa18c4452802104921d3c10b8bcd044e1fe215ac2f70202093c0a490f502121a2417b8101049e18c4452814921ea0eb408487690492442c1f48bcd106623a40f388d6849f093c15a85eb0bce0ec41d7814908ce3dfc0c18fdf1221119e12782b50bce0ec41d78908856b093c08081490fda207417b8511114a1da401082c500c6208c02183ad00f2074c02990b7105a085c23392670bda1a6c35792ef0ab611cc30882b488e71c7c7de84bf08e51c7e3e1871f2239208e3b483b31f82208c3578494904717b47d9925288cf085c14e825508cd207611d824e8fdb093c08081490d1317a42f182f7004216ac2d786b9114a07f60fe829c8a07362c6e2436b8fda0dac478424f8202052434483af25da093c124910b0ed2208a127c6890c520ec41d781490202092488587690042159410a824f0abe158c11a818307d21c6c28188a08d130524080824922160bdc45b87690042248c48f8043075a01e40e980ab00a6271449287f90a2a0f3c17b89c5116e400434482c500c64bbc236881d11f2249e6628f1d07be3d0a47cc8f90aee3a3a47ccb3b164e23e44c0481d924e24ac0f3881c925724ac7a884231add24ae21084391ab5249e71a842108723412492c2150aa2249248fc14902020924885891f124e24a67bc8216924f247c7e04925843e08d248fc1490202092488582f704d21da41c48215123e2f3414e83e9082e22e641988b9106634340f388e8924704040a48923124a0eb4124910b0ed22a5c8aa8515079e4bba3fcc21f046a082c35c87f8924b052449249238292040412482f70042085448f829d179a0abc12c8922924b12541d949238b66248600a821f0add247e45b876900420104813829103a602ac859491da01e2366020816702ca1c8207fc0ff1495052e0a580288f7b0eb47e0446d8f7a11b42358479040911b64ec846d15f51ef658089d3090a2bd215ace331e86079c6ed410182020be20e2c1870586089437d909482030ad4010810100ee01d406380c5038a00a404681950f7a0bdc08f809120c6125440fca9725dd205e40f8d908f7b031c06282b500ee01d440b42b5842e040603b80750042031c062810106e2034415187bd21d20bdc15a88d482fb1be438a817c902f008417b82f9102e071491e4101804201dc03a80c7018a052417b82f9038a00a4080811f11ca23643df8b0d0539040603b80750042031406382f9038a00a417b814902020a745e682ad055e09640ca808f026a23542d980150e8215bc1d892d71141246e6818d5103ce33ba48cc5bd0b762822488c7d1042d242e0f38e26838b034406c829c829307140a483a7107e085c96c92e6838b05241d392750389231e41988b99aea29620e2c0210292071417c82f7074e015412490250b5a1aac2d9874f0d72140410f871a908f231c7c6474f84b229fa0a4c149074e20fc02a874f018a031c03b823905ee008410b881712151d3e0e2883f0752052445c82f905ee) (q (ReplayFast.packedGroup 6 0x120c1f49029244a0b0c1488257008e1db4124837301e6105438f8a87134e29c45058a6f248110568618af887d3022c111821505ee491424d849502920fa414892470ab210540a8422b8aee22a2079caf708ce2cdc0798b2282a3156408f80210b6616b435c832f049206e40eb822b002a03440ca840102a10fa6010874f179a00541f487e70ca24422185d17d0615105611c887087d349fc5f58a4908cd088e04582f882db0aac7e1917f2405022e0a48021042a0cac19f8341082a0bbc045822306d60a742d9866d0d1a19340ee865102da11ec54b837b11b905b6336868d24b214c4047816d248d088e13482370656008411185b30cda1a3432681dd0ca218942c48f6f0ac20e2446e83e9102b308c71181e51b7d1896336868d077a2c3c0f688150a610dae14883230851022e1a08495093600842d9866d0d1e0774328837b06d64bf404590a6896b2bc40ed87f5254e15ac0c38189096a118a21ec4cf09922afa20ac241046e189410e8341067e0cac01082f5082a10f42d985ad0cda1d3435c865105522a5c68d82a7010605b40a08530887b2ad455b86a3115d105617a8241046e189410e8341067e0cac01082c5092a126c08f86310b6619b434781dd0ca20dec4828463124a156420a8f651f960a3421e8577137a2b144b58a170d3e26fa469c8ed16191b760b78cb91fa9189617a82370292234c31286dd104607b2469c23705ea0d0419f832b0042125424d811f0c62234c16185b30cda0774328837b120922be1118ab514c62adc45789648dbb2bc415583b90fe21b7245ac1ed116a11ea47bcaf11f960eda476c7a31f4522be45791c291a72bc4155911f2406105606b8083020a05b40a28f65001a30a438e430b83b61fd418586b284ef2f6c13b8bca829310540a480ab067e0d043348506918f025c05e45d9a0d6176245ccb0d23563e8a43bcaa112ca2adc5088519012e3fba20ac0ab029210547ee46579262293a20ac0ab046e0cac0a487a7082a297c02987cf0e3510560a4845b09220ec4055824110ee4b4c8438769116e0e2432b88b9118e28a492484149173492497e4657829202ac120887725a6195a43bc0ab02923f7405582410656116c0a483b10f4e0bd448e8269046e44f412087690712085414e832324924bf445c480fa46a203a01cc03918e920f647692708dbb1b7441e82771b2520f673882731bd11b767698e5d04f636c20a4c14901551a4e34686910d26129a1b3c597257105260a4838920b5052622d814909660d9a298d2590cda194447d44b385de02aa1b3c0ab029208541208237116e0d9c2988215029208dc12088b706ce0d0419784b30cd2153c30e86290bee16741d983ed06d512ce10a8149046e090445b8367210e1b742d985ad0cf62a5c25946dd8482195e843824e86cf12541b388e5023e18c447b87a31ba114c684b88d288b7416c05541498156052482d4427884e3bca1f4cd7518ee0f8c6f143238cae3dda146ca6314222adc55a850b12c9072e4259202829302ac010832b067e09040a481cb0dba40943b4900f031201540a283b30a921594314855f117a23741f489168397052412081cb075215242b292250abe0bd413488b7051a116c54b8dd51dd235341918f2c896737547748ca51ae9072e0a48237227a0d04120833f06560ecc17a8269116e1da40e584b3107a05a40a292fd118d12ce01082a70a9e16b432e861908620722146c32b10d612ea0e5c021042a12ec3d18f77053a17ec3a2837b002905261a08241067e0cac01083a70762125445b87690292086c020900f031205940a285310042072c34883fb07d20daa0a4c241116e0bd424a8341067e0cac146816f02d205140c384bb08c61a443348148851b0bd41208769116e12541a0833f06560854146845108a612ec3d18f77053a19a443584b306d512ee586887708310a3611b913d05ea09043b48021132a0a7414684ba932b0bd41348237227a0a4c514883d94b2246c6a38d751af6265463a44bba5fa137c1b5428d8c3219a400a84bb1079093e12782b51bba0a34677495b85d22682492c11f0c62249488f4895912a2bcc176895a8f07076c3598653039e09ac0ed81d90fea1acc00b80190f05271e7fb8c2707ce2e72143c1ef03ea37aa138c02f18d509be137828704e23442137cd3304de398a4e1c1dd0cd51d0e04487429143035438645f184b22282045c08b07f50bc62f882f08f971f2c49f42d987ca3092089c1131436264416c8a349367022c1e849af8d724a0a428c18f10a1263e0458194931b3bdc24a498584ee0a3468749818336254a16bc1a9033e2502164c2c905ad25c626987c28fbb1f748ec442f981e2ecc2178c0492db3a5410282ed15f5227e4b682e7113d25b64a582e912ad256e44a89ce929f083c0e4493f85362d6414f493d801a0e121edce931d460f6c74f493b843a11f424289ba92730064466493787be3a4a49acc03024e3482499c6b310f124c623c8a46925f0a7c16d469b8d361842496c1e317c924ae3e484211c1607946cf4925896a0652491c3fb0162424248fc6ef039124263248e0c91f3153481448638d720b02408c5cf01651fb6431881103e21fb2059c0b3046923c622f8a9691af0d0c0bf8cba919b005c0a88766914b003493148a18d720af2434c11b1edd17d62fa8ff28eb31d647bb485d8caa) (ReplayFast.packedGroup 6 0x8430c80150d66126c28387a7030244c417b459d8116198c32e8669029200841db8569002a186417c859d06ea1e9c24a45698ad210c42e68b4a8b3b0cac11b859c8c4f32144c145678d660052235c473049111a62a78559223e17ec00a85ad0ace244a0ffc83d1681022e04581ff05e9022e3aa876f08d607fc0a482150c4e162423492650ede1d4c7ee876f0ea611ac2c48341067e0cbc04581490fce16cc2d686610fa6059449988b48fcf07fc04187d3811611ac3a9824103fe0d0426080210b6616b433087f30b6a093c55788fd12c62eb4556476f83fe1dbc3d8c23705f11e8e0b3816503291dbe23584970c620cbc045876f09fa13fc08f846b0b1207fc0a482150cc2137426b871b0f46135423147a3865e0c3c4698559126630a406f88cc8edf126c235c46b0eab08dc3a9c1ff05f11a3e4698f868c4f0aa41878f868c130a241458d428beb25144b087fb12cd1746007875488d70cbc045802108d6152483a92250d721c6a25ec6b30ba105b615981cf08ca0cbc26085a505f209041a086610d321acc2da816d043a12f44de8ac514d225ac0d284f520f21ec225ecd7f0d3a299c5a4896883ff022c0a481ff06560cfc1a0823705de12f42c485f50c1207b47bf847a8c13076c953856b0e3517d625e81ff029208dc19f82ef06820cac24b84b50b1223ca2ecca9703d912f60ff832b011612f42a48ff3244a14c62af871a8a1b36ec70f81e5183d135657888f2897b07fc11b846b82920edc578814911e5119e19785b311b50c0618080c8885315148a98f8c83ff10a423381ff0116052417b832f0b1200842d985ad0cc2199c35c88d50492173476c846903d9119e04582f70566073c13588d50e3608b4124443f8a1a0bda214c1ff029210062fa83bc83ff100404584db0cce198426e85ad0b6612540ff829d05ee00843f989050e9e39520ffc0210b6616b433386610522059c0b280fb01fa0bdc19787f3023e15640ca856703fd10960f28d0c8803022c2d985ad0cc2199c20084250491109e3778ff2884b008417b87f30d7208b410f82590e9e27143048559248e061c24a8b9523663e2a200c021026a1fcc17b4395936a2a842508ab486d711ac24289b683bb00842d981dd0cd90c8e5538a9514ce26ec4428ac4854f00842d9866d0d1e1f4a0dbcf5d0045040634787ea81170404831808a8203022c0a48021042a04040db8549205248943d382f905ee0a4412b80470eda09240da876e836f022c3d382f902020a440db808b02920854355866d0d1e141c8348183049208d47e983b7072a276c51b8b9b12f1040604587a7020106ee37a9004836f022c3d381b681e703cc0dd42238d72189a0dbc08b0d5619b43288101161a493c214410185f2022c355866d0ca20a74923810082fb13145594151956a134c50840f3836e03cc21d842681e706dc2128f028117022c11140938bb24aea045c17d01e6022c0a48151012503fe52480fe82a316b42d9802105ee096415682ab002a13541534093853a024c14e817d01e6022c92382f702a20a9a049c0fb01fa05f4079808b05ee00842d985ad0d723a241618f65042a024c153ca971d6d024e2d985ad0d7243d402f856d00520d4400a809308020f2c4cc847b1d6d05f604582f902fa05bc1488e8901e6022c25e417d829203cc153826906d6022c10a817d05220b142d985ad087e119c19185310c9b0bdc312cf87152d14c666890851ac2055c51543238522486c20b8323023e2f343fe8bea887f095417b436b9d9e305c6d98eb5073235d2153c2a701e63a240a4836b08f62a5c7148ff307790dae6238de306d607942a4843e897b16b42d9814900420bdc35c82c31f96208c1b5cc471bc607cc7a9417d853a491c10a82f70542054454b8cd11ca2378c7aa8e6f02fa0f12187c7a3161a0c3a0ddcd9703763c2420f8f4e854f022c17c85ad0b6603cc0a48215097a2134153829d06d60ab490d8bcd09ab1ff445a44bd81e6022c0a48291248e16cc17b8151152e311c6f181e503e63d4c21fd0291c71054610a90310a5208e40a843e9899e135450a430f86220c3c30191e681e703cc0458f651d1205bc2d685b30042085417c82f7092a126c07d80fd05221ae416182a3049207540eb802906a20054049840107d10fae2de8e0e81e7022c17b83eb01e6223c24a821501160be4922849b029219321f5c08b090616cc0798149042a16941628531087e189417c849509360fac92287350e661d4c3cc864d093612540238429053a2f342278257120a2fac3288571244a1db412483730dae12f41df8d4f0fce03ac3ff47e794b624649524625887e14c4079808b029208542d289d514622c1c07582f9092a126c58492451f221894923829102a2156411c813506e6073c539915d15dd18965e68cf51a0e07945df443f8a62022c24180f308ca052410a82c509921e8c328866d05f2125424d8c9d0d0e189421f864da48e0a440a88559047223da319c5771f5d10fe010874f179a00543f38571144210fc21d8bb71a020794675462589aa28c2264c4c909aa2952298c08b05ed105631982f681e7126c24a808b05ee088c079816f01f603f4148855905463d942d68021042a09240ea81d706a200a400a8093245e0fa68dc83ca81e7022c17b8495023e00842d985ad0d72088c10a9245093611940a485a5058a))) (q (q (ReplayFast.packedGroup 6 0x11941c4888f082e22041154417937a1c7c4d142bb804210bc08083b9116e105c15d92ff0e19105e164825f082d040608e8100885f160c81486290abe1ff416082c904c2105e90184488823020c146c11302a20a321f4c871178d0f0e6e4836a877321bc1dc436b87660ef402a9024851b16cc14f905300e60d0c0c0821511ae16cc14f829b046e044c146868d0ca21f2c1609029204e2bc448283b886bb0d74176895286bb0bb444d428d80e60d0c0c0821511ae1ab41958021051a005449f862f0d660b02146c42705360a7c28f825917ae0034020812e83af095c12c81d6839732ec13340afa51e0a34948407382261d3c039829f0b4a02bc24182db0f6a119410e8f9107d2072c04b8c90839708747c881ca815f0924089874f00e60a7c05787b505b60e2474e821d05b623341159143217e1f848858416815f16cc089874f00e60a7c16d80af10150d1e19886670cc2109c253822d178d07762698f6a80e701cc04141cb907a2852057d02911dd01ce12481dd0226072c3a7829b0f56372410a84bf01aa02bc0dc83311b92199c4738495248e1274039822f068e1f340ca407380e647a2153ccfb0ff23672146c6390c763d120e5c1cb010509f61038fd484df19541de41e19b3235d473a41cb83ba072a0ebc5b3002a087c0eb82150ed9072e6e481130e9e403c4528f9511dd06461ae81e082db09bc13e411382263f740b681130d560924198818505360a7c06a81dd1b92229480780af1f2a109c5e3416d830a044c355802105b609240b68d8d042a16cc2d688b903961a4c146845f030e06040c781911976220a0e5c0830d12363445c8611066216cc1e181cb0e820044021842f125608b4375826303ae00520b6c21d02da46e415389b508222592153c083054e0dac20bc097141a285c5da8a0e82db020c2fa816d136a10460358876878711b418e865686d71eec4818944854f326c62d843919250a363478f8e82db0dac4928c931cf2055c69241138b6616b401081131fe2022c11b83ad07561e9c25e88f28227044c0b681dd830a16cc2d680210d72085493e80150492087c0eb84eb058105b616d828d075a0eac16d81851015044e0ee826902da061424886ab07120a7c14d80d51b92491c20b80af0cda135c97e82a7128e044c4198097197e33242908ca6854f135c97e91e883bb07740b682c7051b020c0c28389045734847528d9d0e463a0a0eec16d030a0eb41d582c7101505b63f78ff08203177c0808fc9094d05463a681850d5a24c419580210116169416287ef078611941d6839f0756093c10e81dd111e23cc34f83e90d6e0544146822b02da267c6a741dd8aa216b435c81dd0e36087c24a841109bd07760ee81d7054d0f0e3f7874d0b5a24c404585510b4a0b14490852908922a5c1e14449843a071c447869f07d21adc3be822b0eca1f6455e89bd089a112403590a88a5319ec87a87c50a510f0e3bb83c3242e33ca490c23703091fbe17a874d92621fbc0c286ad03ba147c3a682ef01161544490829c8fdf061419586ad0cc2109c177808b0aa231fc3a0800d0fde23ca45ac4dd02dd06160c28801a11e022a0c2c2f90e9e1aac10a808b0aa2414c3a0829d00220614013866d015e2f341248569900208d20c2c08b0aa2414c0c29151073e22d20c2c74f0d563dfc0c28661011615448298021084e15a245ac0210116154445a82488e9f022c3a7908e924345d4133474f8e9e0922473d10d246d1e366ea8f3d11ce3cb23bbcd2f0f1a36c23a7c2f90e9e008410a89310b5a022c2a8877722ae24823bbc02704320bdc5e68f810cf62a5c3bb49319b92022a3a7c2f90cce0cc433084270116372401085510e9e24861cf88b5916a0bda3a7c08b0b5a0084490456981560bdc1dd874f0ad20052490c667066219842138dc90aa231fc8aa856903921d3c17b488595822a9454989b9110a2992058c3f915e202c245ac5ad0d722f343a7892082eb22d40ba49259426262c3fd8a0c923b08c40ec491983e63d1248bcc371ba607cc798407b802201ea056c0ad07f523de695828f1d710cb6196825e91db2c442bb8b128e231c440b448db83063dfa468c9391f85233e18488a08beb17d44b248018306141a32bc657132d11c640088cf08e226b2467c80115122a2a466c21d12d2122c4a2470fa2f21c3a02cc059016922d60ad815d18c522a632e880284f309e414482731a250fa64b5822b12b222a44b4415187d20542457c1af06e122a60cf84fa900f201c10e447188e2122c4d4489b9356267446889fe911f08745338a15158a23444b447838522053a27ec4fd119d12f657881cf04d6418c35584ff0cc21e0c49986b90312463c1fb84bc909b2354333869290871c7c55445678f462292264c65d0cc618642b340ff9492132407f40b187ee0fd40588c28907b430c27d8a33045628d2411c189030605a23ffc7ff0516314c0f28e428fff0a2c0f981e717e11fae0f38bae84eb09d467747e79d8a304c0f98dae8fa715242e544f9851635d2067c0cf108512f625e8698815b02b427c47539c2a079460840278d0e009a2cec89b1f450fae06c849c8293430c56283eb14cd042e342810a811705242ce8401011619a4331850108f6222a2cec08b0cc619743348149169e200c2ce875305f21dbe3d3849a8eab090417c47538cc61974334854f235e) (ReplayFast.packedGroup 6 0x8e48a185d5113a0b142f482bd104209043d542bda12e0b148a18fdd22561eac34292cb057a212c4b645e9a2ee450c3e08fc1048a4bb48c792e9018e0314068821b0122085a2f1d2c9152d177e16281e3071a0f9470f45d5848a0ec42c445cd858e170a2d5c24101550cbe334871b065e2d6c16343d587aa38f22b4c71b05a1155e2d8808a8aa3015487d4537815a200229ac2b303b514a62f984288a4f264c51e450789363122191cfbb03e631ea13ac24504ea0c8c2628884829309140a485071376068c553452191ee36aa0a1c1ad028514162a8808a84eb091428282748a0f06940d589b08a0b091419187c3136229840d290ae89d71254937849a89bb114c3f144d58c5241ea126c24d0f45132644c92f2861b194c355866a831b40b4322408d811a06342cf830c897b0f7c78e44b58aea190a258ce1311d912be9848f8e80bf070c02f802886cb154c1b24473848a1622088c111108111ae28985d488d3154c8d7441f851a118a1fbc2891ae90fa65b68c3684ef09dc139828b17f909b6136852687c3078c71243c3896221f21bdc37b195a33741f08cd886f70dec78583e31eb10dee1f383e51e090d761988ded0a7a37ba198c53b0a6e14d46f8427595521f0c56241c591c6071210fc2791b2209d46d7416382c6087a16bc16305ae06844b9432d83322602172d09710590b5e0b1821f13a90a1e6b683e518c9098e68583e518ad001e87a8006846b2a843e18ab484630dd4257422b98ea33241478c62843f06a43f241fd865a098a0c8d1710321077e1cf83f6830b107c678410384621f52056c0ad03be06141218341011607f48288551046e0cac0108741001a010c334865d115205bc28281030c3208ac00a41038cd246bc30e81710a3e17ec7e18beb01fe040c0c391cc83fb07f40c2c0ad030a16c4010824905f211cc17b4185815a16c40c241df815a077c121808b073e0eb41d5821f067e0d0412186690a0e022c2a891af00421254234835d11e5087e0ef81fd848601ca0efc0ad0042077c17c82f70b6211aa0efc0ad004206142f485af0b56178c2f381df05ee0cbc35c821f1b920e7c0fe421f815a061411d80ab0bce13541db41df85f202b2080c1eb1bb102b605685e700e6159432e86630abe17345ae8426815b02b42a78101042a00840ef8dc90e820a6400885fd0b6216b432e84b5050e0924239821f046a099c0c49100850f235c1a189af04cd077e2d881de850b1eac5b841df815a153c0808215004219a42d68663096a18640ef8ff10492087c2b441df8a9e186401081c90cc619740ef849516ee08ae218915483bf00840e4828d06f63bdc2e68249076e235c43d88b7201e211208dc80b023630f40f88bd0823707d40f78dd8822747a441981f111d104461438c4d03e22f52056c101053e0a6c06a80211b9201cc2d7823b0b56090c2f183e906d60e9c8138769008202b417f83cf03bd040608981110a9e00842d88669045616b432e8663068621ec19582371fe2109c0bf8181020218740b88a970a3e17ec2fe811b02060b2407f8eaa82270444089854f0c3a17f47b1411388ca04442d281130b6219a40b782d7046e3fc414242d78b6208ae16d81110a9e19a430e82490662198c2fd85f70b9e189c16b41138a9e191c82880830ba219a4360887b25fa0b6c17241118222179c11583c302250dde1bb88bc845704442f3823b04860b6c1158dc9210e0fa2142c175050908ae1c4822b075a0eac40544b7a1ee1ed225ac1c30991034e06992ce893b02342ab4155828a0552224c2eb0ff510f602b891c885f0cac435441b8a961eca1acc359096d105e010841a88232144431437986f202b21eec69f11d5056e1a3815d02b6316a1b3cba303e633121aec32b068208dc25a4353865e424a0bac17511c10a1650a8a17050a28121a3cd1d1cf6056464542d799223a4c1ee8e9e8577214415f42a7825204ac5dc42858b7a4ab40d282d683af1aac26b92be82fb0d9c4c792fc819f10f40be8ab4816724ec40389b480e702cc4988073121e04440b781850e7606bc19582ef00420a740678f770c0213743568237101e0a1494b8a971185054628f862b023502ce039887b054e04446e480fd0042085486b829b02a2075c3d5893f1eee147c36091e913064bf42e780b283bf1eac8f440b383be02ca153c29f0221077e00b81de829305245308843154d044603985b3054e022c4988741001a0614356832b02de1984213808b18fe13740d78f27121e085486b82370b6616b401082f50d721fcc61482c311220a1408885d8854f01cc83182a700e621ec0a882db0b6616b41c482810576372474e8d9d1d0624ec6ba42bb866200846e484bf11b20d1c24a42a780e622d4010807302a21ed410e833110f616cc2d6816f11960b6c3338661084e02bc3338389092a0d1c349835304550a363428692850b16cc2d6816f1196243c3338495161a1a4c94b4281854e33ec14082851b5d0546039887b0491044e3da80af043901ce15d8551051a085403982370656044c2d286ad0b5a05441a1819702fe060465d905300420d7421781010822087444781c708920bb420b4411952e1a6a1aec46507560eb440587b51102105c1ae42bb81160a3410a8073046e0cac08985a50d5a16b42d98343032e05fc0c08cbb08220aec127849c86bb22041ae8a00893b)) (q (ReplayFast.packedGroup 6 0x418c08280411fc601fc208805100aa050c97d841f0926045c16a8e3e82870b1c12f8f6304e904be2d880c9008e022c08d4105819e16c4064808b10f61694831816f0cd20e0424d847b05b604ba067c0ad019e050c0d6807700ea0dc2067c0ad035a16c4064808b10f60084067804100ea0854062885506a2435c3348667020a04d414d8467050a0faa082c71105b62dc2067c0ad019e19a415140cf815a033c33382a2819f008405681ad109e02b40d68fdb0b6616b42d880c9011608e443d85a520c6085486b80cf0cc2041405980fa820b00846c684b71faa48d43f940cf842a435c0aa85b10192011c0459063004e4b746b180ce819303246e48104825f1a6c0a441058192423c0568c7f028503ee16d8148819303ec06485530e8200340088043020a4b5448788cb008e418c24a8c4508c6447c316812e820b032407d818b02de199410b85530e82003c0b4802110464b348c98105119600446228043001a197c023819308620e1c0e48f87041606444794193808e0eea0b4c5fd0bee44141149266820b154c7b983f9054a499c2fe910481f74144064c67102d2414c28a8045042e445402385e10192063c0c982cd220a035412680fa819319c4023816920a6144c022816502ce03241958241046e21e439088f28193445433882172326011c2f08fab02d2414c28b804502ca059c090906304e204140649307107e2374977410580422d8412480d1032a4394104810503a624fa138c16502ce008405580c9169e09240ca8209105105a612791150242085c13886ad035e08dc046816884e33eac0908271042e243c88a88230ce2464c7b982cf008e17841ae9307008e118422c824886bb243c023906302a60ff41ae446182864c1c05580ae88b3089447943fd8b7a11843f442cf808e418c0a98383073e02bc8ad835d161a0a748e64271a22a208c338821723263dcc48781211f56418c0a982cf04e20e0c1cf835d91e21e32167cb0d053a0872138c04706ba04847d58153059e4c1c138435d86ba0cc42a08f42859f011c83181530f1a237428b85bc84e31f9c48b8271059e0f365dc8ba3188230bc61f42cf80623e3437f879316322462138cddd17a209c4677426f987242d479c41218d0a048207dc2270a7d011e02385490a963eac2bf854900c34b9c10b4047859e011c030826f16c203ec1fe83cd11b219c21fec2cf04de018410b85830ac215fc43d88df049103ee167806104de2d8410b85830ac24894023857f07fa21ec1248227041203ec7d58217012a12e207dd2250b064bb401084d50bea03f407d8e8908b112e643d8249097224421fec2cf16c2085c976857f079a3eac04a87d107fa12e429fc2cd0c2a0922137c2cf0b0615842af85890c52011c2bf906302aa0af4809826f057a4a7c24a4061859e160c2af8589244a02b4030823596ee1c6a030c2a30b11011e29f816f0982062c4878823119615fc167802120c6160c814922509aa157c2b0871b0c02011c03088af05f20b6c1408897046914fe0b7818b121e208c465857f059e008483185a3053e0a742ab8b0d0b12160c300855f0ac2118c29f4601a0fe4bb431488bd07963f020c5c18b117d17a605685888b47199432f86ef0b0515fe8a791430afe21ec16785a3042e17a4124822511dd17d6332865f0bee247a2f4d15f028515fe1678589228615fc2d1c0ad1b92050a2bfc2170a9a0b3c2c1855f22ae3c048a1862920c6054c10a8b4f079a3eac8af91f71ec2104c12788dd1e7a3cb46a687ad1e750f3626a829702de199432f8802859f008483186a90b623ed41e682cf1c6e168c2bf871722a23c04487821700220254622845d103d15fe35485b11f6a15fa281ca9717cd0f368a785f50a0617a41e6850c8bd317d412280810bd117d611d85b10ac6424400b907110da4a2432790ce8bd3140c2d886a91f6a488c1e58fbb18a2209c1eb8fbe8a0717142d185b10d523ed44118217012a3dca212cbbb084a140a290c6090a41168e2d886a91f6a457c2bfc217012a091a1e6c2450d5216c47da85e900423dd48a180810ed20b3c2be857f079a1f442d145e9a286090c2d882f90d523ed42f485c50d2917a612190630bc217d4300857d0bd11806122902f010223ba2fac57f05b617b623d92768bd31aa401089c316ee21ca2f0c6a90bd9033e06781108bab0d841b185131279137626e819484f738746bb827b1bf503ce80080f2830b175421b81848bab36f42118cea8b531aa42a5865d0b5217843e3891e8b7b45541b0432f865e16f20b9c48902e517363bf817b20e50bae0d184790c420bac8a645bd89220dd489988db07f515966208441177106de17581b68a670684036848d0d420bac8f6911c86ff1a8c83288a2865f0dd43438691092225ba15ec2bd0752116c19782bd075214cc456837f00fe0104122907f0a96497c8a18241053e1732197c2bd04721a0215ec32f057a450c2d585c2865f0af48a182450a921594912808b0abe0b0625f8b710e350af68a185d5057a0b042a482c5048a18a42b292250482157c197888a85830af42a48245042a0b142ea80c50ae2090411c909700421624314856511921eac03b88bd24ea157c96582c110a2206c2388895077e1a8c2de8faf0146436a15ed143018a1f047e082bd0a96091431492e922ee160c91288bd0abe41f43328698857b) (ReplayFast.packedGroup 6 0x1f02196cb7709b90cae5bb92350de90bfe5bb874304250bce0d090ac85972bc461492bc854f0a9c092427d85fe1eaa0c9c245032504b65bb829101aa070c192812d055a085413e82cb05e618a49768fd506120c1c34c8195244a17242a683f11f810bce5bb85e5119e1bb213ec2910eaa17ac1a0862904fa0922096c291025a0d041794325867e0be2165cb77040e08a4450412d859604b42f28628860b186430d81c8860710d421b8d5485af1714885892285ab15342b083a10b090b3e2a68740858f08b4848425f84be02b215fc24314e10aee2e7824885632aac8cd42a98a4e448452e899c854b032c07842a3a2c21ef2142c56310d109d60299045007a4092138c0070b39094e055833f0e410676227819c83a712a404a419d91ea007c943402f8872049c01781d281ef06745c2403582ae00d406585f305fa094c07b426b807a01e212fc2450115002638387150be6002212cc2b10fe909565789091076d09468e1877d0f52122c34f90c10c4613bc596424b8d3a1772110c793138100161c9800484230aac45841fd91561d04007801111fd074e06585f319bd073e2108b68800b049c21c8251051e001208cc0e10556181c08c4143897a3312096c12d0fad006e00d814283871a440fe405780ae1032082c2c50209067e16b816389e2058a0c5c19f0659040e02b810281bb037424e415b857a02020a8c5af0a09052e01081cf04d61aa4443414788ca23720a1c00d06f104f62e6911081f7056c1a38c9502ae349a079c3e11b81038e12180aa81b315242ca85310b01034608b900e818f02b410b40c5807a02b2058c3f30765024641b883a80ef0aa417a40758a86185a01ec5ab00ea00f415e8e3e80eb024403a80c71842031411c8af1212a15ac28f851d0a2644f4120913f038600f403b82bd01a2085c05880d9076611940c580f30ad2038a079c9130285038e2d280fa81b301dc11c885f212902c60e180d90162052c2cc40d180ee08e484a885f018e08e489e807700ea031489f803d01a202c48f440d1857a031c11c8af1076644f403b90950ad601d4110913f01a2024461080c507f6070c15d84950d560d3c4804091818e08e484a913d227e031403a80770df6065415b80910532045c41a40918472031403a821518422bc41fd87d101e6031c11c913d038601dc062913f00ea425437d819503a60244106811f056e0854120803d075a3dfc08b86f301c503ce35580c7047244f40e18077018a44fc03a90950df606540e98091041a047c15b821518422bc41fd8241007a045c37987d101c70eb473b92ef111a146c45940b18386036415b87b7005102a675189371921023e45d81f1241d00f612082c5018e031403a807722ee1eac16d803d039e02a404780e305da02c444a823914ea425457890590ad61c4c11080d11602043c0798117146903ce0cc923081c70914464808f13b2031401e81cf00420b6c3d582c5047205444d290950a260ddc44a90591f9e1e54451408f858a0ba4173808f022e2682058c0c500ea00f461087a507f5023e17482e700ee01d406280c7058a45dc3d5824511920b6c010803d0152038c4fd84e50d4a0c947e387350e5a1cac047802903a60884877861f0d0a18bc4fe90950c961e242dd89eb22160fe41d383bf1efe1bc440d408f848a232403b8075018a031c01e80a91f8e1cd4395872d06320ba417382c522ee1eac16d802101c627ec352808f13fa128c1a7881a811f1c9427283250f56192c7ce8305049607ec0478851077e336c4b6408f8f5645dc1628195057e023c30f80b10f1216ec44a40e38c623e3c08f8221049606543df813706a227f44d0864b06323f1c393830281a3484425740a980420b6c3d5917701520954079802901a2036c0a380e281e70b6c8c187aa815302a417382ed15b502a64e582e9139100f601082db0f560b1401e85250a2e17c201ec2db026a0b143d58ef7027a09a415e8389007a00542d685b308ce18bc2b78913074e20fc079891514b100f610b8077058a1eac16d813d00ea00a409a82bd012202a401e821504221f4441f82590ade072430d8bd684b3462435c415184b20542126c68d0d0a1acc29a41fd8d0a0abc0fe420b847202b2104c2bd075202020c9c0ad0101064611b80aa831713a437981870e21042615e8108830b1d9c2fc416d8a9617d20a4cfef0a31045e0828116828705b44c289f71a5104be2e88ecc820b00f443d82da807b041401e8298822f032406785c2807b041414f81170cca197c83180cf09b600f443d812f0192085c8c9868a825f12543d59177028500f608b8105007a033c064804709b62c34134887b20c6054c09787ab12da3e1c6ae8a9702920f940f88cd28293032402381f11dfd04be264812f08f62a5c1c486bf1aea20e4703412f8992349473c8e871d4e34ec48380cd1f0500f608b84db161a041402380cf04d203248318153029214e46738d9b1b3e369409780cd007a0e241cb849b1b4105a6487845e8293045c26d810510f6032483187ab22ee25b4586829f030a199432f8dc3092a050e4828ef70c622bc420e8698825f339c6cd842d1b3d045e0b78105819e0414338829521a23a2415f887b01921eac44941058192033c7e09193042d033e09780cf238e02040aa92fd042a435c11c8b310b620324023808b10f616b42d985a50042)))) (q (q (ReplayFast.packedGroup 6 0x423c8248e9c870b15349704383a40a0d8e0418d2c86c30354148872e822b15ec08a40df81be4852015c39f211e0d8c1b08f33073e00aa1b1c39f089e17521b0c39f00560d842898363001a0e142278455001e0e0c65f83df1e2e0fb41f38f2f08c2126a1c7c56f00290dfe355912b01590dbe885870e865b318c69b83e51aa50c96331834685d3042447742e1809e014424e422f871211ea0f6cc5519f20f7c676403180622c0a0bbcb0d093d048e0d4869f00d6122c1768a2f2222435433f817b02ee048a0b5c24105260be209fc6b31f8500460088116816b1194312401185c2152c30d82e905f217f41308265027e006400f80111f461b043c59063035e1ab47dc816b086243cc15782530cbe0d1c11780b507e6051c48281ec85d70f441a242e9822e435c17085530c3617f419286dd23263f02170c5fd0c3a0a4c08b42bf8cba198c25e8426806b00d487f4231806a1af20ddc48921850566831849a8187152c1c981c8806b2d4c061803507ca2e4433480c306ae0b82061c03516f2154c3a880c281b30e042c340c383762d4c01a8b7916aa08c406192cd16a62e340ac84e709c6139406c82bf148228fc24892d8857f2d4c5c68159006a138c272832f14a20f9c96c8b91228a266c05640d982b200d42a984e1133a1d040218b4d16be049c5c483ab01b1030e01a8b550e2e030c0218b89169a10245c381fd170600d433482be846300d42a98b5509ce13840b7871701864b34008801300862e245a6812708122e1c2fd81fd188a1d1496d823113d10afe1ef8b90837700d48288b78806b00d45a940d983e62e3a01ac035172203641f38b8c81b32e4c01a8b9101b20f945bc40d981b22e1c0fe83df170503661f28b7901862e2421084070eba1c0c5af83c516e9030e8a89307171e2d340f98b5e814b10b48074087895a0cb203ec3e10376404c22884ab068d00d65a98b751726029417480ad211e2d7c10a80d9006a0f14380873d0df21d2c2718b6716f22d5404384351ebe030c5c18b4d170e165c03e91b2806b2e4c17480ad211e2d7c1e286f90eae0a2c10a8b79057e101c1ec8b6716aa2e1c5c1803508062daa06cc3c50df21d5c10a80ad01b22de415f83d9080e138c5b38b8717060c3c254840315c20bf45b542bf8e961ad42158b6717122e1c0438b830b2e46cc0ce807d16fa0afc5a640d981b210d45bc40d9878a1c0439e828b015a2de46ba8f5f072e0e2c06c8b510aa22e02174c0ad211e0b865a98b8d07c62de2052cb93014a2d4c1708b8307b22de2052cb93014a0b8610a80b716a62d9c5af8b75010a151433c8dc916a902962cb80a50482091404582e108e62d7c5b981f1171d0b86270803d16e6216440d42bf89ce1394025838f06dd092e056820f042d06de2978fbb03ea37620d3cda71b3503662f380d882e710bc257406d80da06843be877f0dc21b44099817b05e502fe0b982bf0046257c0d38a870d4206dc19e87310dc202fc1258a83134e01ac2c5911d14fa05ec197813308f22a02125c9a709422a1a0dbc173036e0afa0fcc60b05d506de1748a8682e72a1454389a705da269c0b98a830046257c29591d30efe1e643be87a9150e15dc125867d0c8905ce54380bf0046257c0b98a7d065e3c3c54041738046257c4158a86817f2a1c53b80bf150a090c538802312be14cc4d340bf94ee174c2c48a870aea29dc011895f00de020461e4023848a141411c89a7150a0b9c01186a50e621cd438287a90f0206dc53180bf14ee15e4038817303f22a0c19b9303150e0a3c25a40bf84720b845368505048a08e44d382e7150a008c39887a9150e15dc05f852b066e2a0a170c239150e08e41708af10a0a09144d382e7150a008c39887a90d4a15dc8eb8a8123f2128454142e1836e141419982450472269c1738a8500461cc43d486a5150e0be42bb91d71dee2a020dbc2390a0a09144d38a85150e15dc1708a83036e0cde232927485c308e42828245134e0b9c54280230e6a1e040b98a77034604d4543852b06fe0cdc53e8373150103a603882e101d11416120823914e113f6248912a89e31a8431f80f68123024441d43c399020f9471940f383120f0c8c785251179024604880f289df034c116ce3f020304040f181f11c6104060808d7a81a716ac04083ad015a08b410b80ab05de08dc89e81090712034c13487c1241e3f0445d81d3118a079c1498e1f145235d2116c0ab048202041d680ad0f8202041d383ad015a08b417a910b042e22dc27788e5023e171c48644ef892a135c97344e9a38a0bd212ccb7704b1094e5bb825289bb2ddc41840d996ee0362264cb770e8505b65bb816c897b2ddc2d444b996ee168a0c2cb770309129e5bb887882fb2ddc0be442796ee109a251cb7711a106ee5bb81ba893b2ddc2b3449396ee2132230cb7709f9117e5bb87a288b32ddc499443196ee1662216cb7711b1107e5bb88fa883b2ddc46a441196ee1c72206cb77094d0ff65bb87f487f72ddc3e343f196ee1d9a1f5cb7708610f865bb86f487272ddc2fb438796ee1bca1c0cb770ddd0de65bb86ec86e32ddc37540db96ee036a1aecb770db10d465bb86c4868f2ddc34c419596ee0652116c081015a085c04083ad015a1f4210dc22d14bd034e5bb804101560cfc01083471662471c10d80d30edd0d1e5bb8041075a00f412980ad01a6) (q (ReplayFast.packedGroup 6 0x1c1c481e0860727cc0d19066826f04dc09c91f315c90b5e17389f2858309248488c290bc10aa6104805d004d09865998e1684bf33243ed8c7484bb0c0c652423590a60bda0aecba302ba30ea104c5b10411082e6e581f31e3906e619f81b8841314dc00a82451001072e2f582a88297152c0a59028836f06dc345417d8a9646bc477415192b6264209fc2bd0ed205448a18fc102b60ea41d8813f1fba0af4124910b25da0f3a09fc151041204fa0a8c2bd0bd104fe15e808122860ec444e87c11f820af497687692366178c1e7411188ca40ca085c275045903ee2a584b881ab2bc416b408b8a4a0974109405d802a02b2013c11b0b9623ba00dc93f04c10056013801b011600f412283b7077a19a401086630cba16b416883eb002a0fec24a820b1f91009e06a803d0036022c11c8717001a198c32e813e803703ec01e80d500ba009c00d823901160b2c5e340fb8b5a09042d980d500ba022c01e802101f60f3c0078369076e12fc1af87aa81f7035402e803d0dae41b404582d1019e03fc08840d5807a097c0a8808b048216b406a839f0f4a49d417b867b0bb1035601e825f01aa28e40458dc90b5a090401081510d861d5417b8805138a04d4157838e81ab16b412080210cd20b4432e86630a9e022c01e80fb0776035417c40fb8b5a008432e866307d60c143aa40d5826a103424a408b81aa091404580fb01aa091401e8ff30ac2090417b855f083a0b447e583ab21ea140a07dc75501ab16b402e8549048a4894085805d05a2011c12080d502fa072c3da82db043a0b0407d823507563a720e5c047010603562a4803d042a091402e81350b5a0084085817d053e0a6c06a86291f9628e436b88630395042e01086850abe030c08542359316122c50a41e98bd61ab447c8685046a07a417c82db0b8507a62f5858907621ab42008a39074a1aac34281e9253910062b18249044a0b820f4c5eb11f218a43328685046a10040f48bcc88031ab434282350bd64bb4974862902da455c17b829f03d346047e040db81b607a21f9c7371f8d00a645b87690086014c01443ed868202aa1f3c7ab05ee3a721afc7a507cd004e01e801306be0f9e51c886284474bb411142d9938e0b621f1c2f5043a43d455d8be687c31e9c21f42d9974e0b6462741ab835606a44bb41238aee048a12cc69d0c65061e0c3825886ef144c1bb420f8cb2083a01fc0cf002100c601f803087b3154c323401b8032006a161c2970106033c831849519ae0be4120801105ea047c16186ad1f6a450488f83d1846e2bc203ec121222a19c403e849508c60e94335855523310b0616085c28747119432643778a3e0dda062c0c501020904122845b02120e8c1e8827509dd0f463da829f11fa0b6c75043a38cd2198c0628de101010e6e7f88494870b137414e437fa49a0d66922862f0c560d621bed23b24850d761ae81b28657414414c432582360e1447743118a8a15047a3430f9d3a10dc6904283850609fc69641fb83f619ca170c217018e40d215dc57d10e9083e1078310855317940614039807200fc01b8ca6807300e46dd42a78c3e14442b884f084d711bc24c8e9c83d30cac20c40dba41a036a0ebc48900da1c220b8c717076d037e14e82f8800f001c0eb40798ed219dc54b4007958e0eb40f4817100f2001c56383a3075a00f4021826b002e00640288253152e11741be80df114a1c5c14e426b808606ca133c053036505c656383ad1d8101e600384b3158e0e8c1d6804300423b0454b803d116e1da4129837d0f36479c1334007958e0e8c1d681e900f2001c54b8ec080f32b1c01e908700862b1c01e826b0aa605c4274807884d7010c8a18ac7075a07a401e9203016601e4029869683d33f7405541d7958e00f48a1804300f2014c42b41b585c206ce135807e824b0494153893482fb197419240d983d220745ff40af846e084c0634075836601d401082db08ce01d40d987aa80bb091402e803d036601d433480af0801017602e81b300ea00842d685b3092a124c16d405d8cce01d40d986610cd200f4122805d015e109c1db40af9b9224ba03ac6670cc203640578075007a05f402e83b706d208e4006813f827e2f1a02ec1b509fa00f41f5805c82fb198433380d907b216b42d98021015e01d40be811703660854334848311ce1254249840d01060f4469087f70b6a12542d281d70ee212dc720821c83af125401e839f07c23f220bec0211d3a0dfc8aa8a9704723f242064075815e05f493a817d1d3a02bc08b81b300ea036401085b30b5a19a4957846f0552124c3dc831d0c6e1ce458f417da11e02bc08b80d9004216cc2d683d90cd2126c0eb81b5092e3a848f4817d092612c4229839a815f02b4057849b015a02bc84791e9004216cc2d683d90cce198433481d71fe2125c4c182bb081902be08b80ad00ea03641ec8669042a02bc7f8830e815f3a7415480af1922025c4be430f9d3a1304847929112fa2c845768a3d16261a9404b8a1f0fba0c3c56f43e18432008c2758bc487b319843348e3681b3179c06c43d181064654690439b81062f1206cc6670cc2109a03ac6670cc20e2403a854901b101d61c483d10b6616b41c480210cce1984334908f1d220e6c1f5859322b246d420b8445081a17bc1f992b320c613fc6388bc51a423a947418e9b226e01d43ad840a87a3) (ReplayFast.packedGroup 6 0x2d42f585e507260cac83d40bb801a1c5a054c0b9047600842f585e507260aec0548f6f05720d42054c0b9016a091401085eb0bca0e4c15d85e720f6414413480c7049616843ac80a9017202d412180210bd617941c982bb075e3d842c680ad0bce174c4b692ef022a2f6205cc0210bd602d4056854b02b6161c81785610186090c28080b91dee1fc4324826a817311ec1f340b581ee02b405c80bb0a12060c05a820901f60e847ef892925dd03ee05680b50412227207bc0ad01723f74010854b05f20bdc14982230302053205cc0ad041202d405c829301ee02ec2be80210396083c11d821722f24bba07bc0b5015a152c81480f701562f9a07bc54b0b06157c9129029008e02d405684b9085e04fc07f8c471bc6079471c40b581f602b47ee80fb0a9602d430e80f701e502d607d85fb0c3202d40568fdc81f7152c8d78209015a0be417b861901f6043c87a85590c6246640a5410f952e130c20940fb85f2186413482f71c9a152c8d780ab017600840238209058a02b430583a31f0e1aac2808f7f01f6197c0bf82bb06f2400c2c682b310fe043c7b085d30476085c4628c51022b04440f684231ba504462a086fc821f11b457382a70cad03ce010854b152e0a34182861901e503de12192ec81e715842ae842f028d02d605a82f48187152c2c3855d244605b205dc54b205e02b42eb80bb0b121abc8f1841a817716242eb80bb0f2e0a4c2a585870ac2082405682f70fe208ec10b88c125dd02ee2c4854b0b0e158428f902f0042090c45e818f083502e62a584d508d6187486f852d039502b6056907108d61574291922302da158c05c829307c202b424d40b9815a41c42b182e8815b0e9401080bb01e602e4056804709be197c33284a9078e0e0406183050b8a135205cc0ad1ef202e406340f380420eac15f87c0817702ec056c0b9075602b47e040bb80420ec41d2854b00ba02ec27f80fb01e615f411d84a702fa231410b40bb87561f0205cc015048a0eac07d87c080b7068405c401d81ee016c28b801d021e02ec132410f8a920484320828480b7152428b801d222a048417c8563008e08dc21790911ede128c00c805b067e43c207bc0f70536043c11b82ef1edd043e07b829b053a1524338801d0a2a043c32082c1002e433a087cf7d021d03de28b801d0e32006c05d8265179a0adc2a6854901ee090c11b86ad1fe2162403e82e481ef007438c85170176006c1328bcd056e152433880f7021f158c02b8239093a424207bc01d0a9214542008217047649741b640bb8a9200641b68216803b152428b8563003a185405d91150ce216242a6840103d208e417240db93f211c40b092aa8177194c20b40a385de0e1201ac4ff0371008e01a80a301762adc06d802312fe2cec17189f30fee0784035865104123fb426184c1166e473c1ee403581762adc59d82e301461ab406d8a4d166a04ec011897f033627cc3fb808303c201ac10482f507060c6c57286530c2a08dc86f84d502ee02fc194809f006a043c5978cd7223e3e1c1a380d31f92045458840bb804627cc07b8af901762b540868327004603dc57c8b3b05da25fc03580db149a066c1288b371fe2082446384c30d9e1b2c59a86e1027604cc8e0823123fe2cbc050832f164902ee17780ba81d3134c96040db81b62c44011897f20c62cdc59d869f090e03a457c887b058a075c4f940e996760ccc86182c509da0b7c05d8ab681b727cc011813501d22cdc011897f03423fc411b806b058a02fc04f80c10d9e1b84088813301b604349698ad4822303a459b86b10221036e011897f034203a459b86b100d608dc05f809f01821b3c3708ff1058a06c4098908d01ca2cbc96f8491065e335c06d8168826b03dc57c40e981d2028e0518af881d3008c4bf81a1046e02fc04f806b01821b443bf91c31675028e09b80238482008c831802315f227cc0518ab705ba2cdc0aa916d1669028e01181ad014600f40108300804704d40748a4d0376008c93a8b3713f21342011c9f303762cbc52681990146005411f8b3b069e2cd4011831915ca07e4186402381462cec31086a108ca27cc087803d00460ce4225899b164908fe24a81bb949a06ec4b88b368377028c2489274826b0b5c074c24115f1028e4f9824115f20b9c4f991ff04822be405190c3166d028e35580e9026a2c441208af9037629344f981a300460ca4168834f09822cd409d823f164a16fc05183c121b2096c572810d021e194c56a8353165d08fe93a8135257a00ac4cd80ab018a170a074cb1104822be40dd8a4d156e1ce459b8337063a27cc0d183350e621b8407441bb93e6418c0dd8b3683c3020c3fb8d20826f27cc07bc97f026e03dc59b91cf0dc503de07b9063149904de07b8a4d12fe01ac173817b047e418c59b40f792fe025c17381370da21ccc07b8b3a826f25fc03580bc8173027c05c40bb83c204dc05d8af8826f0ccc4f9811706fe2934572831906061cc439a872d0eca1ea47e78af9063202fc0cc813704d2092409a8b3b05ce1a841788589096239f2178c389007a2ffc033835f165e043c23c91d7089a449c88c916b05e10d7e1b98ef710c22c9205dc1e1017e27cc08b8a4d04823fc44bf8b37013e01ac59d869f017507860f0823715f107861bf8ae513e60b9c10c802312fe045c52689f304d20c640358bff0102))) (q (q (ReplayFast.packedGroup 6 0xf7c63a40059bba3d140f98c408007457c085811a800303cc000804304ce03cc0018001228606441164001800603cc000823b023623e44774001800603cc002800f1ba6000400982091bb631d41ef8dcb03fa19c2007c001002608246ed83ff1bba043c6d7400197a23d8410c88f3044a00046c481bf0412376c6778c750406021438586c9001e374c1a680cd0d7601943a38098801f09a43b1821e800323cc1128d89037e2f441048ddb19de3d8410c8c750406021438586db0002374c012800f019604646c8400f8db6003c35d402591e62f441a4834b1b8e372c19d8fd303fa09bc6c88775024e0a92007cc7500ce03c41ef877503fa372a000c6db17a20d3406686bb00ce012c0008dc7084600ac13740059ec2000c002802511e6089410c800e804b2ee40f98d50801f0064104802f0b2215044798025001e31040248f8d0df21c1c3f3820105fa0bec5fb82ab16dd01261448c12801f082401781f3001e0a24762402fa1063d0a012c28f001f3f9c1b340058412000c10c80f300260c44017800f18a208ec8ab82d517ce442c002802500920794620828f2349012671a828f1fce3202002c00f00ee07940248e351c560014640407797460f7c7bc8c30805f15342ed40298236004c07d40199c9e07cc5f9400f977233bc0f28d0280070084079802900060064017800f11e6004c2a683ab07422f9c045833f0682090c2c1862907023f741278077217a0c2414e83e280ef022410680a300ee071a045c3ab0a9a004c04585e50bd615f404a859f06f2037c15782f6812b07241b880de811715c416292ed0b06092451c82350ffa0b3417f8859032e036a007c019011611a404a8717001a003c7e1851d2006084a04ac019005e022c04a86d7041202ec16040a9987a30fc5e88c310ae606f204ad15b0026093419f8341012a0234614800d02e102561fe84a705de11aa045c019049a456c017808b067e0d0401d8187099202a41dd824301ba0fc4253819508b20904614851d02060b3432d809507e903760c4808d0466166c0a7809503bd02a61a0833f049a153415190290bca0232045c6c3003100be00c8209005e23cc3f380dd0a26145428b85531f86076c1278bcd002e0aac0458213022a092484d831304120df48f380a8822b1b5c80140dd803200bc4798f6d001a431410f92cd053a022c86280de8117090412188fd06fa30f2017c02f001e468a017c0190a9a004c2c392230b12084c12180df0abe0c241bc4019804223bc08d836d002600bc00b8019053e3dbc2a6856301160484142408b8116253c1324003805203cc06e80030026046a001c8ef02362bc401780ff00061e1c73b40ff90323a8a017c54d0bce0aa2001c0fb053e093c7b0853d005e2ee45f98bd10b221dcc00186ff17ee1e4c46983e8805f03ec29e829f049e046c7b080ff021e234c01783251ba9043e6778dd3185e31d207fc53d1f1a07bc37f8d211c8a1e4c2c8800316da395c74d915104e103ee6ee8c4103de3a9207bc591000500be677802f1b2100ee155833f06820c2a014c0f32286010c014803b01bb082410b403b84ce08b2014c0f3228600a407b8100805303cc0219143107e00a46ce8dc71bb2034c6ea80f71af600ec06e91431bb211a46ee824f229503760698dd507220a4c2598ddd01ba18d40e8803d04a500ee0148d9d01ee35ec0699143107e33bc10f803b053a154c2de403ba286376441f8dc701a637546c884471ba608741ec86351bb900a6003914300520a2410f8d2112360aac89e4029a286008401d82450052038c116403b800e450c07b891b007603fc11682091e8615047c686ff0e52116c01e8249066603ec66240ff807614ec0f38e091f1a1bfc394845b000e00f41248333190203ee0ab832081ef010c13340f39b7603cc72480f71dda03ec0f981f114b2307c7418225227a456c13a80d309660aac1d9827911f903ee6dd80f71dda03ec0f98c1e81f703dc7768dbb048607c40558e8281ef03ec07b8eef1b76004c778854501e639247598ca705160f1437f879301fe08ec84b82470f82177c0e98e831dce034c0e78ee881ff04fc07dcc1f01ee3bbc0098ef101e639246dd8eb31fd21be438a81ef0a1a3a0c112836d1ede093400b82a10556399424782fb042642f41bc92ec81ef03cc10a8e4881e703cc0fd8eef00ba08247418dbb03c607c470f87d31dd903ce6dd81fb1dde082474185e701e5000e2f98003001242e2079c1f11dd9030e652825d1de210e469b403180623e3205ccba90f9102a61e68c36808f069c6364013815a02d400980471d3a3f74054854b0686160c0c087fd152d011e07b805d00261ab40568fdd0172152c0549029016a00841a192250b064bb40c0818302da157c1c0886306ee10bc16483d301e6216a009c0a90b12030c3d580c3008e0af405c854b015240a405a92e925da03ec00980fe818702b40239275057a02d474e80c3152d011e010810f017202a405a80ad0a960afc912858325da03ec124816d0ac2011c8859051079e04941ed817502a1043e054813e81ff02a405a854b25da40a413e40fb815202b42a5885c818702a4056854b14721ff42c140b9801e02e406180ad01ee0b3c1da40f781521622061c017001e06ca05cc0a90ac23eda054c0a9048e091401085eb0bca0e4c05c82bb0b4215f417040a98152) (ReplayFast.packedGroup 6 0x418c87191cb113900e601191d1164100464f0801115d60904040897b00462abc076803d005e28ec4f0801115d606bc097820906ca437c83189f123960baa008caaf005e28ec01c8209062e2b74882816b002100e60d18023005e28ec16283350e6a1e048318b1d0d4e0d52017caaf005e0c745758039009e126a01ccaaf005e0c74575824112f6008c07781530072493c4f0905b007b01ac8ff8bbc80732abc0178f1508ea30aa017c023155e03bc0a98362803f084c00f9247148900660008357008603cc45d80390032002402183e5005d00e601c83570032010c00483e51e3e314402187c104760354126907d06f100e600c804300120f9407f4019848a2dec00c91430026010c01c803d26020a2c433403d8032042401c914301e6004c021889d1aea10d498040398032450c02188ba8033038c021800900020d5c97a92f903e2170a004cc9f0012332463a800100a2021400c8cc117463314240839704ea021a00cc019001331d4033860b0012010c66385d300020d5c01c8c75193e044401e858f0b2210ec2528cb5190e074c661403d9f26044437f850f0441002663a803d174607bc0298041199200240008c7506ae00e46488209198e327c7c986ff0e520f5c65a801504120924199831f05f645e410b405398ea01040338cc8807b01046648c7500ce00f40298081007b01540208cc918ea00041c4803d1aea10ec0528cc280ab01046648c750002318c115844100aa0e246ba40558102014e15e845b011101060298041027e31d40288015008200041ab8cc10766015404a40538082014c22d8c9080a70264020400980a60024020c08517450026000800918ea0104631808b19820234659838b086e1d8464480530bfa0d5c02d8c91016a0a4c1d98481081e16ac03d405b80a631d40f8805a80a7000463a808b19820234659838b0082318c3918cc88083022c046807500020d5c03b808517460104029807f00260eca042cc7500c607bc1b380b5192101de0458cc100020234659838b18ea332421a86050e7e1c0c0518ba300ee0212051c08b04ea01d663a8c8103ca0e342408ba3016a01d4664408d98ea023464880a303de2e8a051c08d1922026663a813f03e23312046c08d0156023402a808b198208f404acc750002409464f8c63051210dc6ba8389072e1624662408d811633040008ba3073231d40f28c810ada3f4c1b38fb71992097c70840759982000421a80748117023463a80950b123314045845b0145022e04680950b12022a04acc75074a0e9c1b3408d98ea02641c480a7015a0ec45d181ef192208240468094814f00041ab83b703220222051c1f11921026663a8589198a00cc0f98ba2806700540404009806600241768c9080f301040da400998ea01e400480b506cd002603c8ba300e2332403c8ba30412331c63a800106ae327c7f4828b0df235d43e08fc1094a100c0e98c890012321a04accc918ea00043918c62811b332463a800106ae327c1458d750f823f0421a84a5230212a4660819d0a4a145c2ff8603079626cc1db8379254501e61048c7500020d5c22d8389007a01e466487230f820294631407988b600f41c48c9f006600041ab80b501a633041b5848507ee318a019c03300f23304084803300f233040698089998a32440f88c74806700cc042cba3192207bc63a403398ea00045d1803300f2330404580ad19920214044826904be07942e08c80811331d410e82910a523222042c0791982022c0568cc918ea2e8c0008c6300e21c8a03cc0791992021464880b50112022e1b38c748113000405a8cc5072e11941ab8c7508b6327c01e836b010f318c21b83f6810b04ac5d1812918c601e4664801304ea33140f58c8080f301e464881290256318c5d18c7504ea0e3203cc001086a01d45d18f5f0e7e1c0c63a8077800200cc1048cc71f26327a03ac00108b6327c1c484f918e9019e1458c9e80b7004c6624051815a33141b381f101a63242027d249009309044bd8b1b20c628ec11b8049099a025c53c89e120c628ec02d86cd0dce4aa4011404b830e02340ca40498276492458d40438412064c2f3811a806f03cc01b81e5112e030c0698564806f03cc6ee844119dd00a60f18bf0802b091400a8589004a00a4021803703e622ea021c037004a483a01bc02900c6082408d4029800200a41ab8015238e116c11c82bd022608b40298fc3059645ca014c0370c163e9c1048028806f0d5c7d48ba317a2151c05b8209042a0a045f98c13010a1b1c03a815c802b0094021823901e600f400a8389117600dc1968af10e460edc0099300808700f411c8a39002a00943e0803704aa029c24e4037802a00f407988bb1f5207941e1402586ae000200cc0131991003e156882e800b021c20c40038646050c7944001800203cc8af8003008a00840028275107e034c0558e2f067e0d047ee81b300a2013c00b845b007a403c24e8079152e19d434884110f3500163f3800306c2000c828800503fe08240078bd1187a30fc5fb853b003203dc5f94019800a2fdc2f9820917a207fc4798225174600dc21488c50151003e00281ff11e608240078dd91e8639a47f486f90012006411288c5124d00262c88008801f00140ff88f3041207cc1988ddb1b22205c0078d890b2200243c787a10b4e15dc309400f8412376c11288c50416)) (q (ReplayFast.packedGroup 6 0x18f436885b70b72183430780650dee133c082899101a6077404b809b00d20344073800a80e7012c4ea882b15dd01b60478b0516121a8c024918d098a07743bc90b101ea28d43b58a7501422bcc1fc83bf220e439456d401d803a0462011c0c50222043403b81a9024a008c07f4011818a4abc0398077021a0044088812500da03fa039c0c500664abc094811500e60124576806f0a0d01ce06280850096206c574807313a90216062811d017200cc9578129022a13ec517877d0cfa1ea432288250a0e01bc0784081812a089410c8fe71c9501fe1ba80a880cf02dc033407584122a5c02d855880cf038c4ec405b8c82025202ac29b1b1a011a029c29904da011a027c7b5053e011a022c07f00a6031405680450116016c7f5877f0f32019c027805504b201d2033c0c500b60ccc0278045014e1f0a022c067008a01fc02984c7018a016a033c08100ce01fc029808b018a016c05684d31fd61dfc3cc825900a902068d58081010a01fc02980c5015a016c269808b1fd60fcc3c24085846e013a03fc08b018a016c351810500aa023426780f908fa013c27982370efe02140334075846e019a023c0c500fe0224043807f017e011c0d480750d4642c405991d2810f08dc10e839500ff011c03f808701ca0b6c3e1407f846e027403f89a3008e01d4091821c81cb133c023409d808e133c03a821d008e11f48f7877f010b1e6412c406580ca027203ac047043a01d4042811281a7025c0744085835222040114009801200ca023c9bb1102043c042800101ca021c0768085008e009c0698c3e81db26ec03583e5029103960878085137608dc0724047821e02144dd804701cb299c04f8ac30da61e7412c821c808f08dc055804718060214069c06b1375011e02385ec8197300c0238032801f063c00740c5804e0314065401f803e033e11b82f6818b031497840cb804a3f02062c0270985023e04781111612031c57d84cf1fd61df43af80c5146a1b0426d83ff145a033c305844301ca05ba062c111011e2c2457d80490a1629d48d58adb011e2c242678049012e04440638feb0ef61b9c09c92a913b1023e0248a19146a135c04b8afb0986017484791f515d9011e00080c50712023c302873f0e06011c69089071ced03166368001004e369a023c027008e03141c4808f1aea0002062c2690131011e0008357008d023e00480cb01d9002606980c500120eb4079808f07ca3a8a047c0c5075a0ec404740db8d5a21ec7f880da8153442c04a4019808202a200ac019002900f600c803c80230064008412980320712093c0190c51049600c91dc82430064976411d80323e4208cc0192051045600c8588811700640454077803201da03ac01900e9044e00c89bc82230064585410f80322b12086c019160d042e00c8a8e80a30064028410980322d0a081c019168903fe00c89d681fb006446440fb84e639aa00bc01703aa084a07bc11d08dd03c6038804e80db01b435b40ef84ee304a06fc0df06f503b61878000813b027406040eb80e201bc02a405f982607cc76240218486009407580212616017c1e883b680bf0bbc7c7930b0c62239410d842f1619008698585631f6e2f3401080ed0d5a0352010c2ef1f1e095c985811f0c6206bc07e8057032a05040a2805f120a0082076d30b11f2009c3e040eb8032162401982ef0235037e16c81f5097d021e4d880df00322aa4043882b0439037e16d80de81c715dc07140df843a037c4d88aa7010e00640918aa881bf2a7c10e80df136200645548087065e3c3c55140e3975647c433e818c81bf087400c8aa9010e2a744d880738aea1a7424680730f3e1ebc8fe847680e71b5437282f302f643f2021c04300e5025600c8094819f033c33840dd819e3eaa03ec02700f9036e013888881ab204c013c05d0b66010c1048033004d03467c481792581033671a84411a05010600c813e802b0054020403d802a00f2065c01501a1016600a8058806b005401a40c7802a06aa057c015015d00fe00a803e8177005406340b9802a067a05bc01502c502b600a818a80e7005403940a9802a0daa053c015113d029600a88b6814700549284021804219da04cc015210d025600a8248811b00544a6408b802a2552044c01512c9021e00a8960810b00544b44081802a252203fc01512b901ee00a898680ef00544ba4075802a25aa033c0151285016e00a895280ab00544ab4053802a2502028c0151311013e00a894a809700544b94049802a25da022c01512a10076009801c80532f1c0098045181e00a45ed40459b0202e2020c209042e00f6112824d04920bbc19f8341087a4a9c0254039a2ce0762017c63102e5008e035813d23850046590803915d61a840178a3b0022008c4f0882523fe03ac22481e10562348458b810d15a2482c7c78add256a1e2c18c8683008a39d421d8e7e807300e459082ed13c100e60278b210046004458e847d24ed00be00889e123fe041483192768023082401784c300220124575401193c247fc590802f20c628ec10484c3163604ec01184cb01d606643558011058a496c5c2868305621cd456e810d0dd20c343298ad102be0a5c966831506b2107c3ef402f93c22c74011847f058a00bc8618aea805f2c844f08b1d00220bbc1288ad0802300440178159147500460088aaf13c200bc51d82090072) (ReplayFast.packedGroup 6 0x2009402e80028003031424d847b00023752001c8bb000300041048007000a00041048010800300040018007000b004c02a4001800a0024001905100022f1c320800b002a0004001800520a2037a005c0010fda2f1c04a8ff1077203da004c003000e014a002c003000e0152001c0090006002c0238007001a009405a829d000a1f02006c00111e5002e0018047007a085a004c0250006011c10b803d003602d400091851fae3e34380873d0dfe1ca40038009046e2314007802d068a3d7c7dd4009808e085c01e800b0036049c05a8001000e0a7417b8559018a401403a8815189635d41f28cca8007001c00082690032085c00180b50242002407781e504f608941b685631efa016c02b8f6f001a005c19f86df070d000e00c8217000e0004010800920a2007411b88c50005007600c80210012414404a86410037290c0008c0b07ca13da00cc0070382006c05a81f3114d003e01e800f148602d4093812104d20ccc1778019063e054c17d801e8037001c0008c13051209cc5d84009800e0a2c07d4007804a006c00481150056001c00480470f62000406c828b0051001e00d8013000e09a414880090016007411b86c2803b0b140798d75006e0332003c001004e006c13480230712007400380291c222422013c01b00260a7c0028023008619c2011c11500350086000805e8037004400d80cf0011006e0008011055623ca008c00102350026004820900360044096821680230044004801b012a00ec0238261004200fc927402180021ffa00dc009012a00ec00880470002006c00982b50a42002c696872306b5006e004809500760044023800104c20a2401181f30fd50066190800e8023002410482930522025401d83410002004421280e1086612ea008c269001635d4079400f80021d4a004c1170002002404a8ff1001e004400d801300321fb200dc009001e0254013801b024e18547ea401b805e3fc400cc01100023e6c08383b915e21fc40ec400f801e02540138009052a3f5c1348333000246147c686ff0e5200647b78127127e0bec000831f01b1006600780090002041c0ec800d2569003e04a8009009a0254013821722f2003c08a8121248e02ba007c027000206da004c04f0bfa004c00780090002013c009800f04d2009c29c80310dfe1ca404a833304d2004c0008107109200d417d831e801f000402382831a420a244244009809e004c00080951fe2002496587ed077211ba004c0210735001e00088651fb224b2000c025000200cc004801880030004019801b053e012400780390082001a01cc027000209a4007801b053e02ac19980411fae211c37f872907920c8200dc00f000209a401380130036303404883c9144e00e405581cd06661bfc39483208037009c0098539001e000413488470dfe1ca400d8ec51a7e3c2c656808102ae0ccc190401b800200cc031804a801f000413480330012009c1c480630036004c022800f009707c40658049807a02ea022cd75001e079c131843707a9006e0008269006600241c480c31ae9003e6ba8287086e3d5a000c001008e00cc052806306ae011413f828904e6032c05583ed067e026415a80130092006c0e1800f1a9202ec004803306120c1c1a38195016208a4051835c8037006c4534049804e02941088c5907ca3462022c357004e219a003c007181900e64858f0a806b076401c88a500a500be023869b0022013a011ccf71a1207945e0401b83ce33f200ac00500f2004400d801511e5006e011805d000a01e4008801b052a2f1c32080db0129006e011800500f2006c5e3805522b641441db401b8176008a002c023074a01743c88005042e0dbc2ad4005800a006c0088291004601743c8878325ce1012002c0c5003600441488023074a004c24a8005082a0d0406a4005914a00d40938f7d0f9e158c231805701ae001200dc023018a006c0228049074a125445285f9058e00ba024c56300ae059c0b2845f092a047c0c240458046031400d809500570174320401b8056004c02a8127131a006a015c0130046017410b82070c2a0252011c0c509350046008802b01061364011802700c1004601580110106011422f8457092901162e88027004600440228059044e085a022c02707de3f02015c0270f82008e01580118022045c0414011818a004416180830192037417c82f5092a0d04482811f00fa1562008c1590105002e062800b0af60e24008806f00e20112008c115006611ec283400b845e002c04a80110af20e2408a803301d6141a008c0270206042c028809f00de06a406086d10efe13d435684c10cde19442628108801700440818237001603f486140118712012408a801100460b1411b822d004e016a008c3890092045411281010021012611b800b018e465a008c2370af2002c352833d2186024c398873500f61d24369806f073a0f9400840238af2008c11b800a80471a9419e90c305a61cc403d8b2b0e0a01bc0fb8810802301bc05e400b818a002c4ea80c500162c24025802300223c3c039807f15f9002e01180c50d46002c0d28a2d23e21df43bf87a90f3201242bb82ed14d50126011800b034a0314024806b00d9002e01186a3018a02e451689d9008a2024406820523a6019c2bb877f1756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27175 : (runProg 6 (evenMask 217) (s27175,get4 s27175 0) p27175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h70 h76 h82 h84 h86 h88 h94 h104 h106 h124 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4068 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1045 u22 22),(R (R Z5052 u76 76) u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2084,Z6819,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z7329,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4384,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1301,(R Z5488 u106 106),Z1301,Z1301⟩,⟨Z2256,(R (R (R Z6925 u40 40) u70 70) u104 104),Z2256,Z2256⟩,⟨(R u63 Z3247 63),Z7644,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4636,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1456,(R Z5741 u124 124),Z1456,Z1456⟩,⟨(R Z2501 u104 104),Z7058,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3495,Z7761,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4887 u106 106) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,Z6591,Z1812,Z1812⟩,⟨(R Z2694 u124 124),(R Z7185 u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4110 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),Z5127,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,Z6842,Z2139,Z2139⟩,⟨(R u63 Z3024 63),Z7356,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4456,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R Z5535 u106 106),Z1341,Z1341⟩,⟨Z2314,(R (R Z6986 u70 70) u94 94),Z2314,Z2314⟩,⟨(R u63 Z3271 63),(R (R Z7670 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z568,Z4682,Z568,Z568⟩,⟨(R (R Z1526 u22 22) u62 62),(R Z5786 u124 124),(R (R Z1526 u22 22) u62 62),(R (R Z1526 u22 22) u62 62)⟩,⟨(R u113 Z2532 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3578,(R (R Z7802 u40 40) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4919 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1847,(R Z6723 u70 70),Z1847,Z1847⟩,⟨(R u113 Z2745 113),(R Z7233 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5167,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2156,(R (R Z6868 u40 40) u104 104),Z2156,Z2156⟩,⟨Z3094,Z7395,Z3094,Z3094⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4502,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,Z5578,Z1392,Z1392⟩,⟨Z2348,(R (R (R Z7017 u40 40) u70 70) u104 104),Z2348,Z2348⟩,⟨Z3341,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1650 88),(R Z5860 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2548 49),Z7135,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3642,(R (R Z7829 u40 40) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4980 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),Z6745,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2834 127),(R Z7254 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3885⟩⟩,⟨⟨⟨Z139,Z4328,Z139,Z139⟩,⟨Z1283,Z5420,Z1283,Z1283⟩,⟨Z2240,(R Z6893 u70 70),Z2240,Z2240⟩,⟨(R u126 Z3211 126),(R Z7586 u94 94),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4548 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1408 20),(R Z5688 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7036 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3434,Z7744,Z3434,Z3434⟩⟩,⟨⟨Z694,Z4815,Z694,Z694⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6222 u82 82),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2623 113),Z7163,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3716⟩,⟨⟨Z969,(R Z5018 u76 76),Z969,Z969⟩,⟨(R u38 Z1941 38),Z6767,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2886,(R Z7282 u82 82),Z2886,Z2886⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4077 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1052 86),Z5094,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2105,Z6825,Z2105,Z2105⟩,⟨Z2961,(R (R Z7336 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),Z4406,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1305,Z5495,Z1305,Z1305⟩,⟨Z2260,(R (R (R Z6964 u40 40) u70 70) u104 104),Z2260,Z2260⟩,⟨(R u127 Z3251 127),Z7648,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4650 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1491,(R Z5748 u124 124),Z1491,Z1491⟩,⟨(R Z2505 u104 104),Z7065,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3521,Z7765,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z748 79),(R Z4901 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,(R (R Z6635 u40 40) u104 104),Z1818,Z1818⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R (R Z7195 u40 40) u82 82) u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4130,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),Z5140,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,Z6847,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7361,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4464 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z5539,Z1366,Z1366⟩,⟨Z2326,(R Z6996 u70 70),Z2326,Z2326⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7677,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z581,Z4694,Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5826 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z7117,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3602,Z7815,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z767 15),(R Z4960 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1854,(R Z6728 u70 70),Z1854,Z1854⟩,⟨(R u126 Z2781 126),(R Z7237 u82 82),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4172,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5173 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2204,Z6875,Z2204,Z2204⟩,⟨(R u63 Z3137 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4516,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u20 Z1396 20),(R Z5584 u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u38 Z2353 38),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3378,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z657 79),(R Z4739 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5978,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),Z7149,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3654,Z7833,Z3654,Z3654⟩⟩,⟨⟨(R u20 Z878 20),(R Z4991 u76 76),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1912,(R Z6749 u82 82),Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z7262 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3978⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4348,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1288,Z5428,Z1288,Z1288⟩,⟨Z2244,(R (R Z6902 u70 70) u82 82),Z2244,Z2244⟩,⟨(R u126 Z3220 126),(R (R Z7615 u40 40) u104 104),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z471,Z4568,Z471,Z471⟩,⟨(R u20 Z1412 20),Z5713,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7042 u82 82) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,(R (R Z7749 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4822,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6338,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z7167,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3725⟩,⟨⟨(R u20 Z978 20),(R Z5032 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1977,Z6774,Z1977,Z1977⟩,⟨(R u88 Z2900 88),(R Z7286 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4084 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1059 86),(R Z5108 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2121,(R Z6829 u94 94),Z2121,Z2121⟩,⟨Z2981,Z7341,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z239 65),Z4426,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,Z5510,Z1317,Z1317⟩,⟨Z2273,(R (R (R Z6975 u40 40) u70 70) u104 104),Z2273,Z2273⟩,⟨(R u127 Z3257 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4658 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1495 u94 94),(R Z5771 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2524 49),(R Z7096 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,(R (R Z7777 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z752 79),(R Z4910 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1826,(R (R Z6647 u40 40) u104 104),Z1826,Z1826⟩,⟨(R u49 Z2707 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5144,Z1167,Z1167⟩,⟨Z2147,(R (R Z6856 u40 40) u104 104),Z2147,Z2147⟩,⟨(R u127 Z3063 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4484,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R Z5564 u124 124),Z1375,Z1375⟩,⟨Z2330,(R Z7000 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3300 127),Z7682,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z589,(R Z4702 u124 124),Z589,Z589⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5841 u106 106) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),(R Z7125 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3616,(R (R Z7820 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z788 79),(R Z4968 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1864,Z6735,Z1864,Z1864⟩,⟨(R u126 (R u86 Z2794 86) 126),(R (R Z7243 u82 82) u94 94),(R u126 (R u86 Z2794 86) 126),(R u126 (R u86 Z2794 86) 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4180,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1259,Z5178,Z1259,Z1259⟩,⟨Z2218,Z6881,Z2218,Z2218⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7479,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4532,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5614,Z1400,Z1400⟩,⟨Z2361,(R Z7027 u70 70),Z2361,Z2361⟩,⟨Z3395,(R Z7724 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z669,(R Z4746 u76 76),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6019,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z7155 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3684,Z7841,Z3684,Z3684⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5005 u76 76) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1922 u102 102),(R (R (R Z6757 u40 40) u82 82) u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,(R Z7270 u82 82),Z2855,Z2855⟩,Z3994⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4356,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1292,(R Z5457 u106 106),Z1292,Z1292⟩,⟨Z2248,(R (R Z6907 u70 70) u82 82),Z2248,Z2248⟩,⟨(R u126 (R Z3228 u94 94) 126),Z7626,(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨Z480,Z4580,Z480,Z480⟩,⟨(R (R Z1441 u76 76) u84 84),Z5729,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2454,(R Z7047 u82 82),Z2454,Z2454⟩,⟨Z3463,(R (R Z7753 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4836 u124 124),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1788,(R (R Z6466 u40 40) u104 104),Z1788,Z1788⟩,⟨Z2647,(R Z7173 u82 82),Z2647,Z2647⟩,Z3738⟩,⟨⟨(R u20 Z985 20),(R (R Z5038 u76 76) u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2019,Z6778,Z2019,Z2019⟩,⟨(R u49 Z2920 49),(R Z7292 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4100 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z5113 u124 124),Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R Z6836 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u126 Z2998 126),(R Z7348 u94 94),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4444 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5528,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6980 u70 70),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3263 127),Z7665,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4668 u106 106) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R Z5777 u124 124),Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z7105,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3561,(R (R Z7798 u40 40) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z759 15),(R Z4915 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1833,(R Z6715 u70 70),Z1833,Z1833⟩,⟨(R u113 Z2738 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4150,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5153,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2152,(R (R Z6864 u40 40) u104 104),Z2152,Z2152⟩,⟨Z3087,Z7388,Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),Z4492,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1382,(R (R Z5570 u106 106) u124 124),Z1382,Z1382⟩,⟨Z2343,(R Z7012 u70 70),Z2343,Z2343⟩,⟨Z3324,(R Z7696 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),(R Z4714 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R (R Z5848 u106 106) u124 124),Z1629,Z1629⟩,⟨(R u49 Z2544 49),Z7131,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3620,(R (R Z7824 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z810 u76 76),(R Z4974 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1868,(R (R Z6741 u40 40) u104 104),Z1868,Z1868⟩,⟨(R u63 Z2811 63),(R Z7249 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4318,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1265,(R Z5185 u124 124),Z1265,Z1265⟩,⟨Z2225,(R Z6888 u70 70),Z2225,Z2225⟩,⟨(R u127 Z3165 127),Z7577,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4540,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z5659,Z1404,Z1404⟩,⟨Z2378,(R Z7031 u70 70),Z2378,Z2378⟩,⟨Z3417,(R (R Z7734 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z689,Z4754,Z689,Z689⟩,⟨(R u38 Z1723 38),(R Z6186 u82 82),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2597 49),Z7159,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3703,Z7849,Z3703,Z3703⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5010 u76 76) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1931 38),(R Z6762 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7275 u40 40) u82 82) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z4002⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4364 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1296,Z5470,Z1296,Z1296⟩,⟨Z2252,(R (R Z6914 u70 70) u82 82),Z2252,Z2252⟩,⟨(R u63 Z3234 63),(R Z7638 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z485,Z4628,Z485,Z485⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5735 u106 106),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R Z2478 u40 40),(R Z7051 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3488,Z7757,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),(R Z4861 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1798,(R (R Z6543 u40 40) u104 104),Z1798,Z1798⟩,⟨(R u20 Z2666 20),(R Z7178 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3758⟩,⟨⟨(R (R u20 Z996 20) u24 24),(R Z5044 u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2027 u104 104),Z6813,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),Z7304,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4070 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1046 u22 22),(R (R Z5054 u76 76) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2087,(R (R Z6822 u40 40) u104 104),Z2087,Z2087⟩,⟨(R u113 Z2955 113),Z7331,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4392,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1302,(R Z5490 u106 106),Z1302,Z1302⟩,⟨Z2257,(R Z6927 u70 70),Z2257,Z2257⟩,⟨(R u127 Z3248 127),(R (R Z7645 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4638,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1470,Z5744,Z1470,Z1470⟩,⟨(R Z2502 u104 104),(R (R Z7061 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3496,Z7762,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),Z4890,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1814,(R (R Z6603 u40 40) u104 104),Z1814,Z1814⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7186 u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4112 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),Z5134,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,Z6843,Z2140,Z2140⟩,⟨(R u63 Z3025 63),Z7357,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4458,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1362,Z5536,Z1362,Z1362⟩,⟨Z2317,(R (R Z6989 u70 70) u94 94),Z2317,Z2317⟩,⟨(R u63 Z3272 63),(R (R Z7671 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z569,Z4684,Z569,Z569⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5819 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z7112,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3579,Z7804,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z764 15),(R Z4952 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1848,(R (R (R Z6724 u40 40) u70 70) u104 104),Z1848,Z1848⟩,⟨Z2750,(R Z7234 u82 82),Z2750,Z2750⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4166,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5169,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2159,Z6869,Z2159,Z2159⟩,⟨Z3095,Z7396,Z3095,Z3095⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4504,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,(R Z5579 u124 124),Z1393,Z1393⟩,⟨Z2349,(R (R (R Z7018 u40 40) u70 70) u104 104),Z2349,Z2349⟩,⟨Z3352,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z647 79),(R Z4736 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1655 u94 94),(R Z5866 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2549 49),Z7136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3644,(R (R Z7830 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4981 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z6746,Z1886,Z1886⟩,⟨(R u127 Z2837 127),(R Z7255 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3886⟩⟩,⟨⟨⟨Z141,Z4340,Z141,Z141⟩,⟨Z1285,(R Z5424 u106 106),Z1285,Z1285⟩,⟨Z2241,(R (R (R Z6894 u40 40) u70 70) u104 104),Z2241,Z2241⟩,⟨(R u126 Z3214 126),(R Z7587 u94 94),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z455,(R Z4561 u106 106),Z455,Z455⟩,⟨(R u20 Z1409 20),(R Z5689 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7037 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3437,Z7746,Z3437,Z3437⟩⟩,⟨⟨Z695,Z4816,Z695,Z695⟩,⟨(R (R Z1760 u102 102) u106 106),Z6243,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2624 113),Z7164,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3718⟩,⟨⟨(R u20 Z972 20),(R (R Z5019 u76 76) u124 124),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z1942 38),(R Z6768 u94 94),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u88 Z2889 88),(R Z7283 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4078 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1053 86),(R Z5095 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2107,Z6826,Z2107,Z2107⟩,⟨Z2965,Z7337,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),Z4410,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1306,(R Z5497 u124 124),Z1306,Z1306⟩,⟨Z2261,(R (R Z6971 u70 70) u94 94),Z2261,Z2261⟩,⟨(R u127 Z3252 127),Z7649,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,(R Z4652 u106 106),Z512,Z512⟩,⟨Z1492,(R Z5750 u124 124),Z1492,Z1492⟩,⟨(R u49 Z2511 49),Z7066,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3524,Z7766,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z749 79),(R Z4907 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1820,(R (R Z6636 u40 40) u104 104),Z1820,Z1820⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z7199 u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3773⟩⟩,⟨⟨⟨Z35,Z4132,Z35,Z35⟩,⟨(R u88 Z1161 88),(R Z5141 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,(R (R Z6849 u40 40) u104 104),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4470,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R Z5540 u124 124),Z1369,Z1369⟩,⟨Z2327,(R Z6997 u70 70),Z2327,Z2327⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7678,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z585,Z4696,Z585,Z585⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5833 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R Z7118 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,Z7817,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z768 15),(R Z4962 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1858,(R Z6729 u70 70),Z1858,Z1858⟩,⟨(R u86 Z2783 86),(R (R Z7238 u82 82) u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4174,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z5174 u106 106),Z1235,Z1235⟩,⟨Z2212,Z6876,Z2212,Z2212⟩,⟨(R u63 Z3140 63),Z7450,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4524,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,Z5598,Z1397,Z1397⟩,⟨Z2355,(R Z7022 u70 70),Z2355,Z2355⟩,⟨Z3392,(R Z7720 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z658 79),(R Z4740 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5982,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),Z7150,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3661,Z7835,Z3661,Z3661⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5000 u76 76) u124 124),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1918 u102 102),(R Z6751 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3980⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4350,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1289,(R Z5429 u124 124),Z1289,Z1289⟩,⟨Z2245,(R (R Z6904 u70 70) u82 82),Z2245,Z2245⟩,⟨(R u126 (R Z3225 u94 94) 126),(R (R Z7617 u40 40) u104 104),(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨Z472,Z4572,Z472,Z472⟩,⟨Z1413,Z5714,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7043 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,(R (R Z7750 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u94 94),Z4823,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1765,(R (R Z6423 u40 40) u104 104),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z7169,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3733⟩,⟨⟨(R u20 Z979 20),(R (R Z5034 u76 76) u124 124),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2001 u40 40),Z6775,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2903 88),(R Z7287 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,Z5109,Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R (R (R Z6832 u40 40) u94 94) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2987 u62 62),Z7342,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R Z244 u70 70),Z4428,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1318,Z5516,Z1318,Z1318⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6977 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3259 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4660 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1496 u94 94),(R (R Z5772 u106 106) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2525 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3542,(R (R Z7779 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z754 79),(R Z4911 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1827,(R (R Z6651 u40 40) u104 104),Z1827,Z1827⟩,⟨(R u49 Z2719 49),(R Z7222 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4142,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1168,Z5145,Z1168,Z1168⟩,⟨Z2148,Z6858,Z2148,Z2148⟩,⟨(R Z3068 u124 124),(R (R Z7381 u40 40) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4486 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R Z5567 u106 106),Z1376,Z1376⟩,⟨Z2339,(R (R (R Z7002 u40 40) u70 70) u104 104),Z2339,Z2339⟩,⟨Z3317,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z590,(R Z4704 u124 124),Z590,Z590⟩,⟨Z1606,(R Z5843 u106 106),Z1606,Z1606⟩,⟨Z2541,(R Z7127 u94 94),Z2541,Z2541⟩,⟨Z3617,(R (R Z7821 u40 40) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z792 79),(R Z4969 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1865 u104 104),Z6736,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 (R u86 Z2797 86) 126),(R (R Z7244 u82 82) u94 94),(R u126 (R u86 Z2797 86) 126),(R u126 (R u86 Z2797 86) 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4182 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1260,Z5180,Z1260,Z1260⟩,⟨Z2219,Z6882,Z2219,Z2219⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7487,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4534,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,(R Z5615 u124 124),Z1401,Z1401⟩,⟨(R u38 Z2363 38),(R Z7028 u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3397,(R Z7726 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z671,(R Z4747 u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6075 u40 40) u70 70) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3686,Z7843,Z3686,Z3686⟩⟩,⟨⟨(R u20 Z923 20),(R Z5006 u76 76),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1923,(R Z6759 u82 82),Z1923,Z1923⟩,⟨Z2859,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2859,Z2859⟩,Z3996⟩⟩,⟨⟨⟨Z163,Z4358,Z163,Z163⟩,⟨Z1293,Z5460,Z1293,Z1293⟩,⟨Z2249,(R (R Z6909 u70 70) u82 82),Z2249,Z2249⟩,⟨(R u126 (R Z3229 u94 94) 126),Z7631,(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨Z482,(R Z4582 u124 124),Z482,Z482⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5730 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R Z2475 u40 40),(R Z7048 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3464,Z7754,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),Z4855,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1789,(R (R Z6467 u40 40) u104 104),Z1789,Z1789⟩,⟨(R u20 Z2656 20),(R Z7175 u82 82),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3739⟩,⟨⟨(R u20 Z986 20),(R (R Z5039 u76 76) u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2022,(R (R Z6786 u40 40) u104 104),Z2022,Z2022⟩,⟨(R u49 Z2921 49),Z7294,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4102 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨Z2135,(R Z6838 u94 94),Z2135,Z2135⟩,⟨(R u126 Z3009 126),(R Z7350 u94 94),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u15 Z302 15),Z4450,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5530 u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6981 u70 70),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3264,(R (R Z7667 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z555 79),Z4674,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,Z5780,Z1506,Z1506⟩,⟨(R u113 Z2529 113),Z7106,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3572,(R (R Z7799 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z760 15),(R Z4916 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1834,(R (R Z6720 u70 70) u94 94),Z1834,Z1834⟩,⟨(R u113 Z2739 113),(R Z7228 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4152,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5154,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2153,(R (R Z6865 u40 40) u104 104),Z2153,Z2153⟩,⟨Z3091,Z7389,Z3091,Z3091⟩⟩,⟨⟨(R Z375 u40 40),Z4496,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1388,Z5573,Z1388,Z1388⟩,⟨Z2344,(R Z7014 u70 70),Z2344,Z2344⟩,⟨Z3325,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R Z4716 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R (R Z5850 u106 106) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),Z7132,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3632,(R (R Z7825 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z811,(R Z4975 u76 76),Z811,Z811⟩,⟨(R Z1869 u104 104),Z6742,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4320,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1271,Z5187,Z1271,Z1271⟩,⟨Z2236,(R Z6889 u70 70),Z2236,Z2236⟩,⟨(R u127 Z3166 127),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4542,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1405 20),(R Z5661 u124 124),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u126 Z2384 126),(R Z7032 u70 70),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3418,(R (R Z7741 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z690,(R Z4761 u106 106),Z690,Z690⟩,⟨(R u38 Z1729 38),(R (R Z6190 u82 82) u94 94),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2610 49),Z7160,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3704,Z7850,Z3704,Z3704⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5014 u76 76) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1932 38),(R Z6763 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7276 u40 40) u82 82) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z4006⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4372,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1297,(R Z5471 u124 124),Z1297,Z1297⟩,⟨Z2253,(R (R Z6915 u70 70) u82 82),Z2253,Z2253⟩,⟨(R u63 Z3238 63),(R Z7639 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z491,Z4630,Z491,Z491⟩,⟨Z1447,(R (R Z5736 u106 106) u124 124),Z1447,Z1447⟩,⟨(R Z2479 u40 40),(R Z7052 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3489,Z7758,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z735 15),Z4865,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,Z6558,Z1799,Z1799⟩,⟨(R u20 Z2667 20),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3759⟩,⟨⟨Z1023,(R (R Z5045 u76 76) u124 124),Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z6815,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7321 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4072 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1048 u22 22),Z5088,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,Z6823,Z2096,Z2096⟩,⟨(R u113 Z2956 113),(R Z7332 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4396 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1303,(R Z5491 u106 106),Z1303,Z1303⟩,⟨Z2258,(R Z6929 u70 70),Z2258,Z2258⟩,⟨(R u127 Z3249 127),Z7646,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4640,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1471,(R Z5745 u124 124),Z1471,Z1471⟩,⟨Z2503,Z7062,Z2503,Z2503⟩,⟨Z3510,Z7763,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z745 79),(R Z4892 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1815,Z6618,Z1815,Z1815⟩,⟨(R Z2696 u84 84),(R Z7187 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4114 u76 76) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),Z5135,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,Z6844,Z2141,Z2141⟩,⟨(R u63 Z3031 63),Z7359,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4460,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1363,Z5537,Z1363,Z1363⟩,⟨Z2318,(R Z6993 u70 70),Z2318,Z2318⟩,⟨(R u63 Z3273 63),(R (R Z7672 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,(R Z4686 u124 124),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z7113,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3589,Z7810,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z765 15),(R Z4955 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1852,(R Z6726 u70 70),Z1852,Z1852⟩,⟨Z2753,(R Z7235 u82 82),Z2753,Z2753⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4168,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5170 u124 124),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2189,Z6873,Z2189,Z2189⟩,⟨Z3096,(R (R Z7427 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u88 Z385 88),(R Z4506 u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,Z5581,Z1394,Z1394⟩,⟨(R u38 Z2350 38),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3372,(R (R (R Z7715 u40 40) u94 94) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),(R Z4737 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,(R Z5869 u124 124),Z1659,Z1659⟩,⟨(R u49 Z2550 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3647,(R (R Z7831 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4984 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z6747,Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R Z7256 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3934⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4342 u106 106),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1286,Z5426,Z1286,Z1286⟩,⟨Z2242,(R Z6898 u70 70),Z2242,Z2242⟩,⟨(R u126 Z3215 126),(R (R Z7590 u40 40) u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z459,(R Z4562 u106 106),Z459,Z459⟩,⟨Z1410,(R Z5690 u106 106),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7040 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3439,Z7747,Z3439,Z3439⟩⟩,⟨⟨Z704,(R Z4819 u106 106),Z704,Z704⟩,⟨(R Z1761 u102 102),(R (R Z6266 u40 40) u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2632 113),Z7165,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3719⟩,⟨⟨(R u20 Z973 20),(R (R Z5029 u76 76) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1943 38),Z6769,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u88 Z2892 88),(R Z7284 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4079 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1057 86),Z5104,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2108,Z6827,Z2108,Z2108⟩,⟨Z2968,Z7338,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z237 65),Z4412,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,(R Z5504 u124 124),Z1307,Z1307⟩,⟨Z2262,(R Z6972 u70 70),Z2262,Z2262⟩,⟨(R u127 Z3253 127),Z7650,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4654 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,(R Z5768 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z7067,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3536,Z7767,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z750 79),(R Z4908 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,(R (R Z6639 u40 40) u104 104),Z1821,Z1821⟩,⟨Z2700,(R Z7215 u82 82),Z2700,Z2700⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4134,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),Z5142,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,Z6851,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4472,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z5547,Z1370,Z1370⟩,⟨Z2328,(R Z6998 u70 70),Z2328,Z2328⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7679,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z586,Z4698,Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3614,(R (R Z7818 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4964 u76 76) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1859,(R Z6731 u82 82),Z1859,Z1859⟩,⟨(R u126 (R u86 Z2788 86) 126),(R (R Z7240 u82 82) u94 94),(R u126 (R u86 Z2788 86) 126),(R u126 (R u86 Z2788 86) 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4176,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R Z5175 u106 106),Z1236,Z1236⟩,⟨Z2214,Z6878,Z2214,Z2214⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7469 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4528 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,(R Z5601 u106 106),Z1398,Z1398⟩,⟨(R u38 Z2357 38),(R Z7023 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3393,(R Z7722 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4744 u76 76) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6003 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3680,Z7836,Z3680,Z3680⟩⟩,⟨⟨(R Z889 u22 22),(R Z5002 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1919 u102 102),(R Z6752 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),(R Z7267 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3990⟩⟩,⟨⟨⟨Z159,Z4352,Z159,Z159⟩,⟨Z1290,(R Z5436 u106 106),Z1290,Z1290⟩,⟨Z2246,(R (R Z6905 u70 70) u82 82),Z2246,Z2246⟩,⟨(R u126 (R Z3226 u94 94) 126),Z7618,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨Z475,Z4576,Z475,Z475⟩,⟨(R u20 Z1414 20),(R Z5715 u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7045 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,(R (R Z7751 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4824 u124 124),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1786,Z6438,Z1786,Z1786⟩,⟨(R u113 Z2636 113),Z7170,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3735⟩,⟨⟨(R u20 Z980 20),(R (R Z5036 u76 76) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2015,Z6776,Z2015,Z2015⟩,⟨(R Z2906 u104 104),(R Z7290 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4096 u76 76) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5111,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2131 u106 106),(R Z6834 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2989,(R Z7343 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u38 Z256 38),Z4432,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1324,Z5517,Z1324,Z1324⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6978 u70 70),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3260 127),Z7662,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4664 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),Z5775,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2526 113),Z7102,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3553,Z7795,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z757 79),(R Z4913 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,(R Z6713 u70 70),Z1828,Z1828⟩,⟨(R u113 Z2727 113),(R Z7224 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4146,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,(R Z5146 u124 124),Z1181,Z1181⟩,⟨Z2150,Z6860,Z2150,Z2150⟩,⟨Z3085,(R (R Z7382 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z349,(R Z4488 u106 106),Z349,Z349⟩,⟨Z1377,(R Z5568 u106 106),Z1377,Z1377⟩,⟨Z2340,(R (R (R Z7009 u40 40) u70 70) u104 104),Z2340,Z2340⟩,⟨Z3318,(R Z7693 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z591,Z4710,Z591,Z591⟩,⟨(R Z1627 u24 24),(R Z5844 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2542 49),Z7129,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3618,(R (R Z7822 u40 40) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4972 u76 76) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1866 u104 104),(R Z6737 u94 94),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2806,(R (R Z7245 u82 82) u94 94),Z2806,Z2806⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4184 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1262,Z5183,Z1262,Z1262⟩,⟨Z2223,(R (R Z6884 u70 70) u82 82),Z2223,Z2223⟩,⟨(R u127 Z3162 127),(R Z7567 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1402 20),(R Z5635 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u38 Z2366 38),(R Z7029 u70 70),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3399,(R Z7731 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z679,(R Z4748 u76 76),Z679,Z679⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6143 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u82 82),(R (R Z7157 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3688,Z7845,Z3688,Z3688⟩⟩,⟨⟨Z960,(R Z5008 u76 76),Z960,Z960⟩,⟨(R u38 Z1929 38),(R Z6760 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2880 u40 40),(R (R (R Z7273 u40 40) u82 82) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3998⟩⟩,⟨⟨⟨Z174,Z4360,Z174,Z174⟩,⟨Z1294,(R Z5462 u124 124),Z1294,Z1294⟩,⟨Z2250,(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),Z2250,Z2250⟩,⟨(R u63 Z3232 63),(R Z7633 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z483,(R Z4584 u124 124),Z483,Z483⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5732 u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R Z2476 u40 40),(R Z7049 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3465,Z7755,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),Z4856,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1796,(R (R (R Z6507 u40 40) u94 94) u104 104),Z1796,Z1796⟩,⟨Z2664,(R Z7176 u82 82),Z2664,Z2664⟩,Z3741⟩,⟨⟨(R u20 Z990 20),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2024 u104 104),Z6790,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7296 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4106 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1150 u24 24),(R Z5120 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2137,Z6839,Z2137,Z2137⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7352 u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z305 15),Z4452,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5532,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2295,(R (R Z6982 u70 70) u94 94),Z2295,Z2295⟩,⟨(R u63 Z3269 63),(R (R Z7668 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4676,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1512,Z5783,Z1512,Z1512⟩,⟨(R u113 Z2530 113),(R Z7107 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3575,(R (R Z7800 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z761 15),(R Z4917 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1844 u40 40),(R Z6721 u70 70),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2743 113),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1216 88),(R Z5155 u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2154,(R (R Z6866 u40 40) u104 104),Z2154,Z2154⟩,⟨Z3092,Z7390,Z3092,Z3092⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4498,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,Z5574,Z1389,Z1389⟩,⟨Z2345,(R Z7015 u70 70),Z2345,Z2345⟩,⟨Z3327,(R Z7708 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z634 15),(R Z4722 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),Z5857,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),Z7133,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3639,(R (R Z7826 u40 40) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4976 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1870 u104 104),Z6743,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2815 63),(R Z7251 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4322,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,(R Z5188 u124 124),Z1274,Z1274⟩,⟨Z2237,(R (R Z6890 u70 70) u94 94),Z2237,Z2237⟩,⟨(R u126 Z3208 126),(R Z7583 u94 94),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4544,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1406,Z5669,Z1406,Z1406⟩,⟨(R u126 Z2390 126),(R Z7034 u70 70),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3420,Z7742,Z3420,Z3420⟩⟩,⟨⟨Z691,Z4799,Z691,Z691⟩,⟨Z1736,(R Z6194 u82 82),Z1736,Z1736⟩,⟨(R u113 Z2621 113),Z7161,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3706,Z7852,Z3706,Z3706⟩⟩,⟨⟨(R Z966 u84 84),(R Z5015 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1933 38),Z6764,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7277 u40 40) u82 82) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z4008⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4374,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1298,(R Z5481 u106 106),Z1298,Z1298⟩,⟨Z2254,(R (R Z6921 u70 70) u94 94),Z2254,Z2254⟩,⟨(R u63 Z3241 63),(R Z7640 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z502,Z4632,Z502,Z502⟩,⟨Z1452,Z5739,Z1452,Z1452⟩,⟨Z2492,Z7055,Z2492,Z2492⟩,⟨Z3491,Z7759,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),(R Z4866 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1800,(R (R Z6575 u40 40) u104 104),Z1800,Z1800⟩,⟨Z2679,(R Z7183 u82 82),Z2679,Z2679⟩,Z3760⟩,⟨⟨Z1037,(R (R Z5049 u76 76) u124 124),Z1037,Z1037⟩,⟨Z2029,Z6817,Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z7324,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4062 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4074 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1051 86),Z5091,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2104,Z6824,Z2104,Z2104⟩,⟨(R u113 Z2958 113),Z7333,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4404,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,(R (R Z5492 u106 106) u124 124),Z1304,Z1304⟩,⟨Z2259,(R (R (R Z6939 u40 40) u70 70) u104 104),Z2259,Z2259⟩,⟨(R u127 Z3250 127),Z7647,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4644 u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1490,Z5747,Z1490,Z1490⟩,⟨(R Z2504 u104 104),Z7064,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3517,Z7764,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R Z4899 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R (R Z6631 u40 40) u104 104),Z1817,Z1817⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z7191 u82 82) u94 94),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4116 u76 76) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),(R Z5136 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,Z6846,Z2142,Z2142⟩,⟨(R u63 Z3036 63),Z7360,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4462 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,Z5538,Z1364,Z1364⟩,⟨Z2319,(R (R (R Z6994 u40 40) u70 70) u104 104),Z2319,Z2319⟩,⟨(R u63 Z3274 63),Z7673,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z580,(R Z4688 u124 124),Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5821 u106 106) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z7114,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3591,Z7813,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4959 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1853,(R Z6727 u70 70),Z1853,Z1853⟩,⟨(R (R Z2775 u22 22) u62 62),(R Z7236 u82 82),(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4170,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1228 88),(R Z5172 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2191,Z6874,Z2191,Z2191⟩,⟨Z3097,(R Z7441 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z396 88),(R Z4508 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1395,(R Z5582 u124 124),Z1395,Z1395⟩,⟨Z2352,(R (R (R Z7020 u40 40) u70 70) u104 104),Z2352,Z2352⟩,⟨Z3375,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R Z4738 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5967,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z7146,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3649,(R (R Z7832 u40 40) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4989 u76 76) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z6748 u82 82),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4344 u106 106),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1287,Z5427,Z1287,Z1287⟩,⟨Z2243,(R (R Z6901 u70 70) u82 82),Z2243,Z2243⟩,⟨(R u126 Z3217 126),Z7608,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z466,(R Z4564 u106 106),Z466,Z466⟩,⟨(R u20 Z1411 20),(R (R Z5691 u106 106) u124 124),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7041 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,(R (R Z7748 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z710,Z4820,Z710,Z710⟩,⟨(R Z1762 u106 106),(R (R Z6323 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),Z7166,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3724⟩,⟨⟨(R u20 Z974 20),(R Z5030 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1944 38),(R (R Z6772 u40 40) u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u88 Z2898 88),(R Z7285 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1058 86),Z5107,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2109,Z6828,Z2109,Z2109⟩,⟨Z2979,Z7340,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z238 65),Z4422,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1308,(R Z5506 u124 124),Z1308,Z1308⟩,⟨Z2264,(R Z6974 u70 70),Z2264,Z2264⟩,⟨(R u127 Z3254 127),Z7651,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4656 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u94 94),(R Z5770 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2518 49),Z7095,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3539,Z7768,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z751 79),(R Z4909 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,(R (R Z6643 u40 40) u104 104),Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),Z5143,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,Z6853,Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4476,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z5548,Z1371,Z1371⟩,⟨Z2329,(R Z6999 u70 70),Z2329,Z2329⟩,⟨(R u127 Z3298 127),Z7681,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z588,Z4700,Z588,Z588⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2539 113),(R Z7123 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3615,(R (R Z7819 u40 40) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z787 79),(R Z4966 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1860,Z6732,Z1860,Z1860⟩,⟨(R u86 Z2792 86),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4178,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1257,(R (R Z5176 u106 106) u124 124),Z1257,Z1257⟩,⟨Z2217,Z6879,Z2217,Z2217⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7471 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4530,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1399 20),(R Z5606 u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u38 Z2359 38),(R Z7026 u70 70),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3394,(R Z7723 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z660 79),(R Z4745 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6018,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3682,Z7839,Z3682,Z3682⟩⟩,⟨⟨Z917,(R Z5004 u76 76),Z917,Z917⟩,⟨(R Z1920 u102 102),(R (R Z6753 u82 82) u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),(R Z7268 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3992⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4354,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1291,(R Z5447 u106 106),Z1291,Z1291⟩,⟨Z2247,(R (R (R Z6906 u70 70) u82 82) u94 94),Z2247,Z2247⟩,⟨(R u126 (R Z3227 u94 94) 126),Z7623,(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨Z478,Z4578,Z478,Z478⟩,⟨Z1421,Z5728,Z1421,Z1421⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3462,(R (R Z7752 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4827,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1787,(R Z6450 u94 94),Z1787,Z1787⟩,⟨Z2645,Z7171,Z2645,Z2645⟩,Z3737⟩,⟨⟨(R u20 Z984 20),(R (R Z5037 u76 76) u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2016,Z6777,Z2016,Z2016⟩,⟨Z2912,(R Z7291 u82 82),Z2912,Z2912⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4098 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),Z5112,(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨(R Z2133 u106 106),(R Z6835 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2990 u62 62),(R (R (R Z7346 u40 40) u94 94) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u38 Z262 38),Z4440,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1330,(R Z5519 u124 124),Z1330,Z1330⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6979 u70 70),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3261 127),Z7663,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4666 u106 106) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,Z5776,Z1501,Z1501⟩,⟨(R u113 Z2527 113),Z7104,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3557,(R (R Z7797 u40 40) u104 104),Z3557,Z3557⟩⟩,⟨⟨Z758,(R (R Z4914 u76 76) u106 106),Z758,Z758⟩,⟨Z1832,(R (R Z6714 u70 70) u82 82),Z1832,Z1832⟩,⟨(R u113 Z2732 113),(R Z7226 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5150 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2151,(R (R Z6863 u40 40) u104 104),Z2151,Z2151⟩,⟨Z3086,Z7387,Z3086,Z3086⟩⟩,⟨⟨Z353,Z4490,Z353,Z353⟩,⟨Z1381,(R Z5569 u106 106),Z1381,Z1381⟩,⟨Z2342,(R Z7011 u70 70),Z2342,Z2342⟩,⟨Z3320,(R Z7694 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z618,Z4712,Z618,Z618⟩,⟨(R Z1628 u24 24),(R Z5847 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2543 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3619,(R (R Z7823 u40 40) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z794 79),(R Z4973 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1867 u104 104),Z6738,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z7247 u82 82) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4314,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1264,Z5184,Z1264,Z1264⟩,⟨Z2224,(R Z6885 u70 70),Z2224,Z2224⟩,⟨(R u127 Z3164 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4538,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1403 20),(R (R Z5636 u106 106) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 Z2377 126),(R Z7030 u70 70),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,Z7733,Z3412,Z3412⟩⟩,⟨⟨Z688,(R (R Z4749 u76 76) u124 124),Z688,Z688⟩,⟨Z1712,(R Z6182 u82 82),Z1712,Z1712⟩,⟨Z2594,Z7158,Z2594,Z2594⟩,⟨Z3697,Z7846,Z3697,Z3697⟩⟩,⟨⟨Z961,(R Z5009 u76 76),Z961,Z961⟩,⟨(R u38 Z1930 38),(R Z6761 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2881 u24 24),(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4000⟩⟩,⟨⟨⟨Z180,(R Z4362 u124 124),Z180,Z180⟩,⟨Z1295,(R Z5466 u106 106),Z1295,Z1295⟩,⟨Z2251,(R (R Z6912 u70 70) u82 82),Z2251,Z2251⟩,⟨(R u63 Z3233 63),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z484,(R Z4624 u106 106),Z484,Z484⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5734 u106 106),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2477,(R Z7050 u82 82),Z2477,Z2477⟩,⟨Z3467,Z7756,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),(R Z4857 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,(R Z6522 u94 94),Z1797,Z1797⟩,⟨(R u20 Z2665 20),(R (R Z7177 u82 82) u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3756⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5043 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z6811 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z7300 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4108 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1151 u24 24),(R Z5125 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2138,(R (R Z6841 u40 40) u104 104),Z2138,Z2138⟩,⟨Z3018,(R (R Z7355 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4454,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5534,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2300,(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),Z2300,Z2300⟩,⟨(R u63 Z3270 63),(R (R Z7669 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4680,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1522 u22 22) u62 62),(R Z5784 u124 124),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨(R u113 Z2531 113),Z7108,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3577,(R (R Z7801 u40 40) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z762 15),(R Z4918 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1846,(R Z6722 u70 70),Z1846,Z1846⟩,⟨(R u113 Z2744 113),(R Z7232 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1218 88),Z5166,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2155,(R (R Z6867 u40 40) u104 104),Z2155,Z2155⟩,⟨Z3093,Z7392,Z3093,Z3093⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4500,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,Z5577,Z1390,Z1390⟩,⟨Z2347,(R (R (R Z7016 u40 40) u70 70) u104 104),Z2347,Z2347⟩,⟨Z3335,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z645 79),(R Z4724 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1649 88),(R Z5858 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2547 49),Z7134,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3641,(R (R Z7828 u40 40) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4977 u76 76) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6744,Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z7252 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4326,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1282,(R Z5190 u124 124),Z1282,Z1282⟩,⟨Z2238,(R Z6891 u70 70),Z2238,Z2238⟩,⟨(R u126 Z3209 126),(R Z7585 u94 94),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4546 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R Z5670 u124 124),Z1407,Z1407⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7035 u70 70),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3432,Z7743,Z3432,Z3432⟩⟩,⟨⟨Z693,(R Z4806 u106 106),Z693,Z693⟩,⟨Z1754,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1754,Z1754⟩,⟨(R u113 Z2622 113),Z7162,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3710⟩,⟨⟨(R Z967 u84 84),(R Z5017 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1934 38),Z6766,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7278 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z4012⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4378,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1299,Z5484,Z1299,Z1299⟩,⟨Z2255,(R Z6922 u70 70),Z2255,Z2255⟩,⟨(R u63 Z3245 63),(R Z7642 u94 94),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4634,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1455,Z5740,Z1455,Z1455⟩,⟨Z2493,(R Z7057 u94 94),Z2493,Z2493⟩,⟨Z3493,Z7760,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),(R Z4886 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,Z6590,Z1809,Z1809⟩,⟨Z2685,(R Z7184 u82 82),Z2685,Z2685⟩,Z3761⟩,⟨⟨Z1038,(R Z5051 u76 76),Z1038,Z1038⟩,⟨Z2083,(R Z6818 u94 94),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R (R Z7325 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4066 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27175 ok27175)
