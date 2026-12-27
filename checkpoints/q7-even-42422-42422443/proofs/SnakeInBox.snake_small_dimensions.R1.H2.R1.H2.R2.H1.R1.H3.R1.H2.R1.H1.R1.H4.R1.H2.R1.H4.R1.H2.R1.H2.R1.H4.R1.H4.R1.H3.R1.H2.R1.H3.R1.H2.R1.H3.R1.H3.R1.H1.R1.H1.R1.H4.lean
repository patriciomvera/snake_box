import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s21660 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113262784577614) (lf 90119) (lf 90119)) (node (lf 66524816023593) (lf 1044957719029415956) (lf 66524816023593) (lf 66524816023593)) (node (lf 66528037642343) (lf 1062958370958917644) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 134155184308340) (lf 3178789) (lf 3178789))) (node (node (lf 5570453523) (lf 864791188308672552) (lf 5570453523) (lf 5570453523)) (node (lf 6912925767) (lf 122610043519032) (lf 6912925767) (lf 6912925767)) (node (lf 16040943791) (lf 8560181044298291658772) (lf 16040943791) (lf 16040943791)) (lf 3424599)) (node (node (lf 1269911) (lf 136347495694380) (lf 1269911) (lf 1269911)) (node (lf 102158438020455122562727954) (lf 14764048392) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 8560199067492894195748) (lf 16712130791) (lf 16712130791)) (lf 963877533110681628)) (node (node (lf 59926403964965) (lf 122607895044152) (lf 59926403964965) (lf 59926403964965)) (node (lf 193520556818464) (lf 1098989367538040840) (lf 193520556818464) (lf 193520556818464)) (node (lf 16980549853) (lf 990899682509619256) (lf 16980549853) (lf 16980549853)) (lf 1116999921649516590))) (node (node (node (lf 1335443) (lf 117660831187030) (lf 1335443) (lf 1335443)) (node (lf 138001260109995) (lf 122610043355172) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449976939) (lf 1099008059235991564) (lf 7449976939) (lf 7449976939)) (lf 3408175)) (node (node (lf 10537312403) (lf 6443139112) (lf 10537312403) (lf 10537312403)) (node (lf 99739700883462732043010058) (lf 1062972120760156228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194349) (lf 1098999265290518548) (lf 16175194349) (lf 16175194349)) (lf 3260771)) (node (node (lf 1466531) (lf 105559559241780) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 1062930883167813640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 6789167522324991524902) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13086916648)) (node (node (lf 1974465) (lf 14967046152) (lf 1974465) (lf 1974465)) (node (lf 1990887) (lf 909808493555515404) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 9003056044246666379320) (lf 2056431) (lf 2056431)) (lf 878304194132918326))) (node (node (node (lf 13221798021) (lf 864776894657396764) (lf 13221798021) (lf 13221798021)) (node (lf 516151) (lf 122610043371558) (lf 516151) (lf 516151)) (node (lf 68727060930667) (lf 8560036929110215540756) (lf 68727060930667) (lf 68727060930667)) (lf 3375425)) (node (node (lf 14497022102) (lf 113254932578348) (lf 14497022102) (lf 14497022102)) (node (lf 13758980293) (lf 1044957722653294666) (lf 13758980293) (lf 13758980293)) (node (lf 16577896691) (lf 7748398213060121411620) (lf 16577896691) (lf 16577896691)) (lf 3178869)) (node (node (lf 56628003266567) (lf 136347495694388) (lf 56628003266567) (lf 56628003266567)) (node (lf 12765696389844702937114) (lf 118758396182536) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141303956054201) (lf 9003056034351061729318) (lf 141303956054201) (lf 141303956054201)) (lf 112163272884268)) (node (node (lf 64325255864371) (lf 122607492284428) (lf 64325255864371) (lf 64325255864371)) (node (lf 7315693605) (lf 120957285203980) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 1062970471492714564) (lf 17249050873) (lf 17249050873)) (lf 963877535123947578))) (node (node (node (lf 5033271307) (lf 113254932512808) (lf 5033271307) (lf 5033271307)) (node (lf 680003) (lf 1004403883919212594) (lf 680003) (lf 680003)) (node (lf 139104127590605) (lf 7231952420594004721684) (lf 139104127590605) (lf 139104127590605)) (lf 3342667)) (node (node (lf 18143888187405) (lf 963875879145439276) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040714439) (lf 134155385634932) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389300) (lf 990893084097576996) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3383707)) (node (node (lf 31338833158153) (lf 9150666030031676768320) (lf 31338833158153) (lf 31338833158153)) (node (lf 139103053652125) (lf 118759604289544) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846119099) (lf 1098999266766913578) (lf 16846119099) (lf 16846119099)) (lf 107214061076526)) (node (node (lf 135802102669479) (lf 860278798225293332) (lf 135802102669479) (lf 135802102669479)) (node (lf 7449944167) (lf 882806686598234124) (lf 7449944167) (lf 7449944167)) (node (lf 3260681) (lf 9002956974950468698186) (lf 3260681) (lf 3260681)) (lf 107215269396544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113262784675918) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16711688377) (lf 1099000914557960212) (lf 16711688377) (lf 16711688377)) (node (lf 8121098345) (lf 1044946171204288524) (lf 8121098345) (lf 8121098345)) (node (lf 3309861) (lf 1099005867192123496) (lf 3309861) (lf 3309861))) (node (node (lf 14161191059) (lf 918839882200645672) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575865442498) (lf 1099000916973879352) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8855513644349823500462) (lf 990902978628632596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391835)) (node (node (lf 1826967) (lf 1080959575597154350) (lf 1826967) (lf 1826967)) (node (lf 1089988771729391762) (lf 738671705165299720) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 8560235096289913225252) (lf 16577880247) (lf 16577880247)) (lf 1116999920441557020)) (node (node (lf 1351139264859291660) (lf 122606552645640) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 843877) (lf 129756868476936) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 7748524324844804292664) (lf 1056887) (lf 1056887)) (lf 107214866432052))) (node (node (node (lf 872488965) (lf 119859854442586) (lf 872488965) (lf 872488965)) (node (lf 12953542813) (lf 1062972118612672548) (lf 12953542813) (lf 12953542813)) (node (lf 7181262891) (lf 6789140490831622602772) (lf 7181262891) (lf 7181262891)) (lf 3277107)) (node (node (lf 5838921751) (lf 1117024657037197352) (lf 5838921751) (lf 5838921751)) (node (lf 120410416439435) (lf 1004418178912763974) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177961) (lf 6272640672762163413028) (lf 16175177961) (lf 16175177961)) (lf 3178861)) (node (node (lf 88255274378863047984037892) (lf 112156629106740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 135804250415303) (lf 801730896981164040) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 972878685722312742) (lf 136905775554745) (lf 136905775554745)) (lf 13087014952)) (node (node (lf 32439150206995) (lf 129757338238984) (lf 32439150206995) (lf 32439150206995)) (node (lf 1925315) (lf 1044916484389896204) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 8707755023276515573828) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 927848737836482614))) (node (node (node (lf 2617319431) (lf 864776894657429532) (lf 2617319431) (lf 2617319431)) (node (lf 1564855) (lf 1062972118746890278) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 6789167512429386874900) (lf 68727060930605) (lf 68727060930605)) (lf 3522881)) (node (node (lf 6107144219) (lf 131948911951916) (lf 6107144219) (lf 6107144219)) (node (lf 130306960629963) (lf 118761350226002) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880275) (lf 9002776810074652622884) (lf 16577880275) (lf 16577880275)) (lf 3375481)) (node (node (lf 100617059360903) (lf 9150449851752004452406) (lf 100617059360903) (lf 100617059360903)) (node (lf 138003542139035) (lf 1098969576328445960) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812229816) (lf 9002812842170206535722) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 13086916652)) (node (node (lf 31339638464533) (lf 122608834625548) (lf 31339638464533) (lf 31339638464533)) (node (lf 15906709733) (lf 765703198936973324) (lf 15906709733) (lf 15906709733)) (node (lf 17249018049) (lf 9003074065242245660740) (lf 17249018049) (lf 17249018049)) (lf 1080971125435793466))) (node (node (node (lf 13624500363) (lf 6442811432) (lf 13624500363) (lf 13624500363)) (node (lf 1728707) (lf 118760075051058) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416012) (lf 8707691946493453205524) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3440975)) (node (node (lf 10537361557) (lf 963882476215304236) (lf 10537361557) (lf 10537361557)) (node (lf 1974479) (lf 134155385667700) (lf 1974479) (lf 1974479)) (node (lf 139104933028069) (lf 7453367401470543560740) (lf 139104933028069) (lf 139104933028069)) (lf 3539327)) (node (node (lf 32438747504683) (lf 112156629172300) (lf 32438747504683) (lf 32438747504683)) (node (lf 1135028616763637916) (lf 1098979471933243400) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1711438235534573684) (lf 990899682106966066) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 878304193596047406)) (node (node (lf 9076653869361651826838) (lf 1004403881905946644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6912794663) (lf 120958627545100) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 8707908148962381332554) (lf 3293453) (lf 3293453)) (lf 927853678659469347)))) (node (node (node (node (lf 1335429) (lf 117653516222531) (lf 1335429) (lf 1335429)) (node (lf 11585104751532957843482) (lf 1004400584444756004) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 108807751488355205487820840) (lf 14765719564) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309863)) (node (node (lf 14161240211) (lf 1116998268757737512) (lf 14161240211) (lf 14161240211)) (node (lf 8486466157489704943750) (lf 1004413780731969604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242088) (lf 972892978165727252) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375457)) (node (node (lf 6510092321) (lf 864791188308672564) (lf 6510092321) (lf 6510092321)) (node (lf 46734814781461) (lf 828743699054886920) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 1062968270321975332) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 95668450738216)) (node (node (lf 11142328850567594819598) (lf 122607492284424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 942187) (lf 1062977062656868360) (lf 942187) (lf 942187)) (node (lf 974959) (lf 8707773031077955321912) (lf 974959) (lf 974959)) (lf 113260637044788))) (node (node (node (lf 1409392645) (lf 131952334995552) (lf 1409392645) (lf 1409392645)) (node (lf 12886425756) (lf 1004400584578973734) (lf 12886425756) (lf 12886425756)) (node (lf 15906726059) (lf 7748371182666264117268) (lf 15906726059) (lf 15906726059)) (lf 3424567)) (node (node (lf 1761431) (lf 819750793317302316) (lf 1761431) (lf 1761431)) (node (lf 8634058123378647646346) (lf 1044957722384859206) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974505) (lf 972868789983297572) (lf 1974505) (lf 1974505)) (lf 3285391)) (node (node (lf 15302172834) (lf 1080977167783411764) (lf 15302172834) (lf 15302172834)) (node (lf 9076798002144061571222) (lf 909817289648668680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283625) (lf 7748515307749944885286) (lf 141303956283625) (lf 141303956283625)) (lf 95668450738220)) (node (node (lf 133603213631667) (lf 134155384815624) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929278100447367282850) (lf 765702099425329164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 9002920942854914785348) (lf 8658067553) (lf 8658067553)) (lf 107214598307894))) (node (node (node (lf 4765048839) (lf 85768349843484) (lf 4765048839) (lf 4765048839)) (node (lf 1441222253865320504) (lf 882810541734133802) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 110016824881924623630630956) (lf 7231925398996240449556) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3260741)) (node (node (lf 12550643867) (lf 864791188308672556) (lf 12550643867) (lf 12550643867)) (node (lf 130306960629957) (lf 1062972121699680338) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 7453286336677250744356) (lf 16309182643) (lf 16309182643)) (lf 3187075)) (node (node (lf 1035927981061849222) (lf 9150503900445091135552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9224371956933029675210) (lf 1044928579017981960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 8560172049193664806954) (lf 2056315) (lf 2056315)) (lf 10939531308)) (node (node (lf 1499191) (lf 14967046156) (lf 1499191) (lf 1499191)) (node (lf 16443613413) (lf 828755793682972684) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1062968272603676742) (lf 3195139) (lf 3195139)) (lf 918841539252813888))) (node (node (node (lf 9887797112474035109892) (lf 95661001654312) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 125907840311429) (lf 1062972119552196658) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211023) (lf 972885281584218132) (lf 7584211023) (lf 7584211023)) (lf 3227987)) (node (node (lf 120956816408724) (lf 113256140750892) (lf 120956816408724) (lf 120956816408724)) (node (lf 50033618231379) (lf 81365202731016) (lf 50033618231379) (lf 50033618231379)) (node (lf 136355885498596) (lf 8707745998485074772004) (lf 136355885498596) (lf 136355885498596)) (lf 783715955829489692)) (node (node (lf 129205167055019) (lf 981902372551442516) (lf 129205167055019) (lf 129205167055019)) (node (lf 794719) (lf 120959432949768) (lf 794719) (lf 794719)) (node (lf 16980599029) (lf 9002920932959310135346) (lf 16980599029) (lf 16980599029)) (lf 927848737299611694)) (node (node (lf 31339772813353) (lf 909808493555867668) (lf 31339772813353) (lf 31339772813353)) (node (lf 15638257831) (lf 891820483057057804) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 1062968273408983122) (lf 3293461) (lf 3293461)) (lf 963882483530252364)))) (node (node (node (node (lf 1335431) (lf 131954482479188) (lf 1335431) (lf 1335431)) (node (lf 12550758555) (lf 1004410480049553444) (lf 12550758555) (lf 12550758555)) (node (lf 131957033582820) (lf 129757136912396) (lf 131957033582820) (lf 131957033582820)) (lf 3326251)) (node (node (lf 10182836931262867980292) (lf 1117004865827602472) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7046995977) (lf 122610312052804) (lf 7046995977) (lf 7046995977)) (node (lf 1657395039200723048) (lf 1044953870738718740) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490145)) (node (node (lf 417827) (lf 918839882200645684) (lf 417827) (lf 417827)) (node (lf 1531287650685190164) (lf 945837291111350280) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 66528306077753) (lf 1098999266364260388) (lf 66528306077753) (lf 66528306077753)) (lf 105564055535656)) (node (node (lf 1071961176664260774) (lf 108864469516296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1990885) (lf 747678904554258444) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 1062968271664152632) (lf 2105583) (lf 2105583)) (lf 119859854393396))) (node (node (node (lf 4630683653) (lf 1117024662070427760) (lf 4630683653) (lf 4630683653)) (node (lf 16912957596) (lf 1004410480183771174) (lf 16912957596) (lf 16912957596)) (node (lf 16846250155) (lf 8707601874500905631764) (lf 16846250155) (lf 16846250155)) (lf 3359035)) (node (node (lf 14564139159) (lf 95663954444332) (lf 14564139159) (lf 14564139159)) (node (lf 42336231399437) (lf 1099000917913403462) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 6567806592340562624548) (lf 7852679219) (lf 7852679219)) (lf 3457393)) (node (node (lf 30239724216359) (lf 138546787287092) (lf 30239724216359) (lf 30239724216359)) (node (lf 16644776150) (lf 1062939679260966920) (lf 16644776150) (lf 16644776150)) (node (lf 136905641238713) (lf 9002956955159259398182) (lf 136905641238713) (lf 136905641238713)) (lf 102265520603180)) (node (node (lf 1089973376418857106) (lf 122606552645644) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7047258181) (lf 891802890870751244) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 1044953873959944260) (lf 8658034753) (lf 8658034753)) (lf 878307492936286266))) (node (node (node (lf 1188972292462395396) (lf 100059182366760) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2105537) (lf 122610311839786) (lf 2105537) (lf 2105537)) (node (lf 110016824881924623227781164) (lf 990889784488902676) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3162443)) (node (node (lf 14698373275) (lf 1116992771199516716) (lf 14698373275) (lf 14698373275)) (node (lf 12322920488879339945998) (lf 127557845901416) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867061) (lf 9002812838871671652388) (lf 68727597867061) (lf 68727597867061)) (lf 3416479)) (node (node (lf 57727112241189) (lf 1080969471202066496) (lf 57727112241189) (lf 57727112241189)) (node (lf 9224371956382669815962) (lf 1098976173398310920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 9002902914162754109482) (lf 16980599027) (lf 16980599027)) (lf 136350381572140)) (node (node (lf 93696104730989123407855638) (lf 129755190755340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443547813) (lf 1044928579017981964) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 9003056051943247773766) (lf 3285391) (lf 3285391)) (lf 963875884313002048))) (node (node (node (lf 5301985295) (lf 5637570600) (lf 5301985295) (lf 5301985295)) (node (lf 125357547602052) (lf 1004411580903374904) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194343) (lf 9002893894868871446548) (lf 16175194343) (lf 16175194343)) (lf 3391829)) (node (node (lf 221207) (lf 1080981565829988396) (lf 221207) (lf 221207)) (node (lf 63228026183699) (lf 107756703023112) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 990900780679086116) (lf 8121147479) (lf 8121147479)) (lf 878307490923020316)) (node (node (lf 1053937981793255562) (lf 136347495694420) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1827035) (lf 118760543928328) (lf 1827035) (lf 1827035)) (node (lf 17249050861) (lf 9003074055346641010738) (lf 17249050861) (lf 17249050861)) (lf 981891932828155950)) (node (node (lf 66524279136297) (lf 1004418175557320724) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577781927) (lf 1062957271447273484) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 1098999269451268178) (lf 3522845) (lf 3522845)) (lf 1080976073842098252))))) (node (node (node (node (node (lf 155655) (lf 963883583041880142) (lf 155655) (lf 155655)) (node (lf 11511308769138242388008) (lf 1062930883168165908) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 7584161895) (lf 1098987168514752524) (lf 7584161895) (lf 7584161895)) (node (lf 3195173) (lf 1062977069904658536) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 918834384642424872) (lf 10134659219) (lf 10134659219)) (node (lf 5839052807) (lf 1044940129259290680) (lf 5839052807) (lf 5839052807)) (node (lf 16040911055) (lf 8707754996888236507156) (lf 16040911055) (lf 16040911055)) (lf 3490135)) (node (node (lf 1564827) (lf 1117024657037197356) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222074355730) (lf 127550328242184) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 8707773020082839044132) (lf 16712130775) (lf 16712130775)) (lf 981891931620196380)) (node (node (lf 59926403964941) (lf 14965374984) (lf 59926403964941) (lf 59926403964941)) (node (lf 1585337444088922144) (lf 120960372588552) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980484317) (lf 8560172056890246201400) (lf 16980484317) (lf 16980484317)) (lf 1135002774548742190))) (node (node (node (lf 1597587) (lf 1080981571400237142) (lf 1597587) (lf 1597587)) (node (lf 138001260109979) (lf 122610311790628) (lf 138001260109979) (lf 138001260109979)) (node (lf 8255283307) (lf 6125057704176870785044) (lf 8255283307) (lf 8255283307)) (lf 3440943)) (node (node (lf 10537312389) (lf 131948912312360) (lf 10537312389) (lf 10537312389)) (node (lf 99740291179273090748661770) (lf 1098986074036666436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194345) (lf 8707908119275567382548) (lf 16175194345) (lf 16175194345)) (lf 3309923)) (node (node (lf 1351717) (lf 1080969471201902644) (lf 1351717) (lf 1351717)) (node (lf 12618104422856248573974) (lf 1098959680723648520) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 8560054953404329705510) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 117660831105064)) (node (node (lf 16107700398) (lf 14967078920) (lf 16107700398) (lf 16107700398)) (node (lf 1892547) (lf 945837291111350284) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 9003074058645175894072) (lf 2023663) (lf 2023663)) (lf 864791194952532022))) (node (node (node (lf 107763146588293) (lf 918820090991149084) (lf 107763146588293) (lf 107763146588293)) (node (lf 516143) (lf 122610311807014) (lf 516143) (lf 516143)) (node (lf 62129722712141) (lf 8707610881700160389140) (lf 62129722712141) (lf 62129722712141)) (lf 3440961)) (node (node (lf 14497022100) (lf 5637570604) (lf 14497022100) (lf 14497022100)) (node (lf 14832738507) (lf 1062972121162809418) (lf 14832738507) (lf 14832738507)) (node (lf 16846332147) (lf 972870989006585892) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 56628540137479) (lf 1117024657037197364) (lf 56628540137479) (lf 56628540137479)) (node (lf 121510733439179) (lf 120957419438088) (lf 121510733439179) (lf 121510733439179)) (node (lf 136904835801273) (lf 9003074048749571244070) (lf 136904835801273) (lf 136904835801273)) (lf 113260637044780)) (node (node (lf 29140480991253) (lf 122607894986764) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852564549) (lf 1044925280483049484) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 1098999268511744068) (lf 17249050865) (lf 17249050865)) (lf 981891933633462330))) (node (node (node (lf 5033517067) (lf 5637505064) (lf 5033517067) (lf 5033517067)) (node (lf 1614019) (lf 882810542271004722) (lf 1614019) (lf 1614019)) (node (lf 9298240007368016167116) (lf 7305739396888977145876) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490125)) (node (node (lf 10477894764999764770828) (lf 105559559241772) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1071978770998051014) (lf 127558114336872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434528969722038816768052) (lf 8560118002699601379364) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3408255)) (node (node (lf 57728185999397) (lf 7896134317226884448332) (lf 57728185999397) (lf 57728185999397)) (node (lf 138553297944780) (lf 120958627545096) (lf 138553297944780) (lf 138553297944780)) (node (lf 9298289549712696230074) (lf 8707908131370195288106) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 819750800632234030)) (node (node (lf 135802102669463) (lf 1004393986301149204) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986815079) (lf 891813885987192844) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 1098997069891141706) (lf 3293449) (lf 3293449)) (lf 1080971125838446656)))) (node (node (node (node (lf 1106053) (lf 1080977173353726030) (lf 1106053) (lf 1106053)) (node (lf 136352328261814) (lf 860278799299035172) (lf 136352328261814) (lf 136352328261814)) (node (lf 66528037642281) (lf 1098989367538040844) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 1099008066215379052) (lf 3326245) (lf 3326245))) (node (node (lf 12013723795) (lf 105558753935400) (lf 12013723795) (lf 12013723795)) (node (lf 963883583311200390) (lf 891820491177246788) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 8560199058696801173524) (lf 1974385) (lf 1974385)) (lf 3473755)) (node (node (lf 122058542629014) (lf 1116988373152989230) (lf 122058542629014) (lf 122058542629014)) (node (lf 1089990970752647314) (lf 747678904554258440) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 8707809048879858073636) (lf 16577781975) (lf 16577781975)) (lf 1135014318951071772)) (node (node (lf 1433647) (lf 105014500835336) (lf 1433647) (lf 1433647)) (node (lf 876645) (lf 134154915053576) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 990900782021263416) (lf 1056879) (lf 1056879)) (lf 105564055535668))) (node (node (node (lf 1409359877) (lf 1080983770423492698) (lf 1409359877) (lf 1409359877)) (node (lf 16980123835) (lf 1099000915631702052) (lf 16980123835) (lf 16980123835)) (node (lf 16040960235) (lf 7231862348601457147924) (lf 16040960235) (lf 16040960235)) (lf 3309875)) (node (node (lf 1237139) (lf 1135039055815114792) (lf 1237139) (lf 1237139)) (node (lf 8634058124478226456770) (lf 122610043633734) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175177961) (lf 6789149506826970382372) (lf 16175177961) (lf 16175177961)) (lf 3244397)) (node (node (lf 88255274414891845003001860) (lf 1117004865827602484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311441649815) (lf 828752495148040200) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 8560118003799113007142) (lf 136905775456473) (lf 136905775456473)) (lf 131954482479144)) (node (node (lf 32439284424723) (lf 134148203733000) (lf 32439284424723) (lf 32439284424723)) (node (lf 1925283) (lf 1062930883167813644) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 9002902928456405270596) (lf 2105473) (lf 2105473)) (lf 107214598209590))) (node (node (node (lf 4764803079) (lf 918820090991181852) (lf 4764803079) (lf 4764803079)) (node (lf 1564847) (lf 1098983323579875366) (lf 1564847) (lf 1564847)) (node (lf 62129722466349) (lf 8560054943508725055508) (lf 62129722466349) (lf 62129722466349)) (lf 3547567)) (node (node (lf 6107389979) (lf 136347495333932) (lf 6107389979) (lf 6107389979)) (node (lf 14832738501) (lf 122610043732050) (lf 14832738501) (lf 14832738501)) (node (lf 16577880243) (lf 6789203550022498926628) (lf 16577880243) (lf 16577880243)) (lf 3424633)) (node (node (lf 819750800901554310) (lf 9150503894947532996662) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410684874907) (lf 828755793682972680) (lf 120410684874907) (lf 120410684874907)) (node (lf 9187586568371679461560) (lf 7453313361573549899818) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 117660831105068)) (node (node (lf 64325255864357) (lf 115461539381260) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443580645) (lf 828753594659684364) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344281792) (lf 9002920943954426413126) (lf 1157563659344281792) (lf 1157563659344281792)) (lf 1116999922454822970))) (node (node (node (lf 111062084173963) (lf 131948911886376) (lf 111062084173963) (lf 111062084173963)) (node (lf 1613893) (lf 122610043469874) (lf 1613893) (lf 1613893)) (node (lf 1135037413930598604) (lf 9002839851673342902292) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3457359)) (node (node (lf 121506572230805) (lf 112156629106732) (lf 121506572230805) (lf 121506572230805)) (node (lf 1974477) (lf 1062977070374420584) (lf 1974477) (lf 1974477)) (node (lf 1135043461982863588) (lf 972885282657959972) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 107212853018652)) (node (node (lf 90068884478223274941366282) (lf 963882476886474828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1135028616763637916) (lf 909834881834975240) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1711438235534573676) (lf 9002893911361545863218) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 864786796906020910)) (node (node (lf 9076653868811560468630) (lf 882810540257738772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040927463) (lf 1044936275599491084) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 9003056054142271029322) (lf 3326221) (lf 3326221)) (lf 927853686511222860)))) (node (node (node (node (lf 1597573) (lf 117660831105108) (lf 1597573) (lf 1597573)) (node (lf 12550824107) (lf 860288694903832612) (lf 12550824107) (lf 12550824107)) (node (lf 136905372803303) (lf 127557845188620) (lf 136905372803303) (lf 136905372803303)) (lf 3326247)) (node (node (lf 14161436819) (lf 1135012667535654952) (lf 14161436819) (lf 14161436819)) (node (lf 7047012421) (lf 945863686705791044) (lf 7047012421) (lf 7047012421)) (node (lf 13577380161132323242088) (lf 990907376675209236) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408225)) (node (node (lf 303139) (lf 100061195714612) (lf 303139) (lf 303139)) (node (lf 64327135158293) (lf 882786895388639240) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 1098997067341004836) (lf 2039929) (lf 2039929)) (lf 107214061027368)) (node (node (lf 11745452199) (lf 122607894986760) (lf 11745452199) (lf 11745452199)) (node (lf 106994141370981130044981282) (lf 1099005860212703240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 9002920936257845018680) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 113262784528436))) (node (node (node (lf 2483134469) (lf 131954482479200) (lf 2483134469) (lf 2483134469)) (node (lf 16913006778) (lf 860288695038050342) (lf 16913006778) (lf 16913006778)) (node (lf 16040943819) (lf 972867689397911572) (lf 16040943819) (lf 16040943819)) (lf 3506487)) (node (node (lf 14429905047) (lf 837765192095219756) (lf 14429905047) (lf 14429905047)) (node (lf 8634058124478159274122) (lf 1062972120894373958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105585) (lf 8560036937906308562980) (lf 2105585) (lf 2105585)) (lf 3375473)) (node (node (lf 125355399856260) (lf 1117005965339246644) (lf 125355399856260) (lf 125355399856260)) (node (lf 9076798002144061472918) (lf 118758261948424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 9002893904764476096550) (lf 141303956283609) (lf 141303956283609)) (lf 10939170860)) (node (node (lf 837769598262853778) (lf 105013292728332) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1876069) (lf 801730896981164044) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 972892981386952772) (lf 8658067521) (lf 8658067521)) (lf 1080971125167358006))) (node (node (node (lf 11208417415) (lf 1116978477548339228) (lf 11208417415) (lf 11208417415)) (node (lf 11806492703664705568800) (lf 1004410480452206634) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016382146554406048989228) (lf 7305712375291212873748) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3293509)) (node (node (lf 14698127515) (lf 100061195714604) (lf 14698127515) (lf 14698127515)) (node (lf 1062970472097464516) (lf 1099000918718709842) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224480056519836713138) (lf 972875387053162532) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3219847)) (node (node (lf 8486322024707295297670) (lf 927847081992372288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191345281055680184474) (lf 1062942977795899400) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 8707746001783609655338) (lf 8389615707) (lf 8389615707)) (lf 13087014956)) (node (node (lf 31339772796967) (lf 14967078924) (lf 31339772796967) (lf 31339772796967)) (node (lf 15906676933) (lf 882798990016725004) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 1062970471626932294) (lf 3219847) (lf 3219847)) (lf 927847087293972544))) (node (node (node (lf 9887797121270128132100) (lf 100059182432296) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 125358017388738) (lf 1099000916571226162) (lf 125358017388738) (lf 125358017388738)) (node (lf 7584210991) (lf 990899680093700116) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 270363) (lf 6443139116) (lf 270363) (lf 270363)) (node (lf 63227757764691) (lf 90162369495048) (lf 63227757764691) (lf 63227757764691)) (node (lf 138554908754148) (lf 9002893903664964468772) (lf 138554908754148) (lf 138554908754148)) (lf 878297595318222876)) (node (node (lf 129204361715851) (lf 117654187327572) (lf 129204361715851) (lf 129204361715851)) (node (lf 778331) (lf 1044942872669356040) (lf 778331) (lf 778331)) (node (lf 16980599021) (lf 1098997068280528946) (lf 16980599021) (lf 16980599021)) (lf 95668451049518)) (node (node (lf 66524279136309) (lf 909832138022010900) (lf 66524279136309) (lf 66524279136309)) (node (lf 16040911047) (lf 118760409694220) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 1098997070428012626) (lf 3326229) (lf 3326229)) (lf 981896882039767116)))) (node (node (node (node (lf 1597575) (lf 136352529055828) (lf 1597575) (lf 1597575)) (node (lf 16845856939) (lf 1004411579561197604) (lf 16845856939) (lf 16845856939)) (node (lf 136355080093924) (lf 134155183489036) (lf 136355080093924) (lf 136355080093924)) (lf 3391789)) (node (node (lf 10182981046450943836164) (lf 1135019264605519912) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 50033081294923) (lf 1044942878508122180) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200706664) (lf 1098997066267262996) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3514795)) (node (node (lf 1351843) (lf 927847081589604404) (lf 1351843) (lf 1351843)) (node (lf 1761367) (lf 118757188075528) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 8707908128071660404772) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107215269134376)) (node (node (lf 1581231) (lf 122608834625544) (lf 1581231) (lf 1581231)) (node (lf 1876163) (lf 765693303332175884) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 1044956072177893432) (lf 2105567) (lf 2105567)) (lf 10939531316))) (node (node (node (lf 4630814725) (lf 1135039060579942512) (lf 4630814725) (lf 4630814725)) (node (lf 16913006748) (lf 1004411579695415334) (lf 16913006748) (lf 16913006748)) (node (lf 15772246187) (lf 9002749779680795328532) (lf 15772246187) (lf 15772246187)) (lf 3391803)) (node (node (lf 14564139157) (lf 100059182432300) (lf 14564139157) (lf 14564139157)) (node (lf 59928551710733) (lf 118760813355082) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896979) (lf 6789167521225479897124) (lf 7986896979) (lf 7986896979)) (lf 3482023)) (node (node (lf 56628003282983) (lf 1080981565829988404) (lf 56628003282983) (lf 56628003282983)) (node (lf 1794139) (lf 1098968476816801800) (lf 1794139) (lf 1794139)) (node (lf 136905641107641) (lf 1044953871946678310) (lf 136905641107641) (lf 136905641107641)) (lf 107214866432044)) (node (node (lf 8929061901273685835922) (lf 105014500835340) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7047258149) (lf 909817289648668684) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 1062968272469459012) (lf 8657969249) (lf 8657969249)) (lf 918841538850160698))) (node (node (node (lf 1138699) (lf 102258474057768) (lf 1138699) (lf 1138699)) (node (lf 565315) (lf 1044957720505810986) (lf 565315) (lf 565315)) (node (lf 139104396091627) (lf 8560090972305744085012) (lf 139104396091627) (lf 139104396091627)) (lf 3244363)) (node (node (lf 8043618171440365453450) (lf 918839882200645676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12322920488879339913230) (lf 127558315868264) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528305913909) (lf 7231952429390097743908) (lf 66528305913909) (lf 66528305913909)) (lf 3441021)) (node (node (lf 31338833174537) (lf 1116998268757901376) (lf 31338833174537) (lf 31338833174537)) (node (lf 139103053766861) (lf 882806686598234120) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599019) (lf 990907378151604266) (lf 16980599019) (lf 16980599019)) (lf 136352529055788)) (node (node (lf 93696104730989123407757334) (lf 134153237331980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15369543845) (lf 1098971775351734284) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 9003074066341757288518) (lf 3293443) (lf 3293443)) (lf 963877535526600768))) (node (node (node (lf 1204243) (lf 117653515960360) (lf 1204243) (lf 1204243)) (node (lf 1026932878448541828) (lf 1004413779926663224) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194319) (lf 7453376399873705295892) (lf 16175194319) (lf 16175194319)) (lf 3424597)) (node (node (lf 221199) (lf 1117010363385823276) (lf 221199) (lf 221199)) (node (lf 102158438020456222141603906) (lf 108856348868616) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 8560181053094384680996) (lf 8121147447) (lf 8121147447)) (lf 918820090991108124)) (node (node (lf 1053944578863022218) (lf 138546787385428) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1827031) (lf 1062958370958917640) (lf 1827031) (lf 1827031)) (node (lf 17249050845) (lf 7305793459875714990136) (lf 17249050845) (lf 17249050845)) (lf 95668451147822)) (node (node (lf 35737953542185) (lf 118760074805268) (lf 35737953542185) (lf 35737953542185)) (node (lf 15503777959) (lf 1098986069003108364) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 9003056058540317540434) (lf 3359007) (lf 3359007)) (lf 1117004865827602467))))) (node (node (node (node (node (lf 155659) (lf 981897981551394894) (lf 155659) (lf 155659)) (node (lf 12953526455) (lf 1062930883168428052) (lf 12953526455) (lf 12953526455)) (node (lf 8121032807) (lf 945866977925742604) (lf 8121032807) (lf 8121032807)) (node (lf 3227941) (lf 1099008065946943596) (lf 3227941) (lf 3227941))) (node (node (lf 10403094675) (lf 963870381587218472) (lf 10403094675) (lf 10403094675)) (node (lf 98531217821735768159698950) (lf 1044957721445335096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 9002902902068126203924) (lf 16040911023) (lf 16040911023)) (lf 3539287)) (node (node (lf 1826971) (lf 819750793317351470) (lf 1826971) (lf 1826971)) (node (lf 1089990970954113218) (lf 129749619933192) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 9002920925262728740900) (lf 16712130743) (lf 16712130743)) (lf 107212853477404)) (node (node (lf 59926403915789) (lf 105013292728328) (lf 59926403915789) (lf 59926403915789)) (node (lf 1585337444088922144) (lf 1098993765584617480) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445872513900345131228) (lf 8707746009480191049784) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1135014320159031342))) (node (node (node (lf 7158066364012550996100) (lf 1117010368419266646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 138001260044443) (lf 1044940127917113380) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742795) (lf 6272631656766815633428) (lf 7315742795) (lf 7315742795)) (lf 3506479)) (node (node (lf 85771907383428) (lf 136347495694376) (lf 85771907383428) (lf 85771907383428)) (node (lf 99740291233316286277107722) (lf 1099000917779185732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194345) (lf 9003056024455457079316) (lf 16175194345) (lf 16175194345)) (lf 3342691)) (node (node (lf 29140078370853) (lf 1116998268757737524) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311441748167) (lf 747687700647411720) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 6789203551122010554406) (lf 136905775554793) (lf 136905775554793)) (lf 119859854393384)) (node (node (lf 1466419) (lf 127556167467016) (lf 1466419) (lf 1466419)) (node (lf 1892515) (lf 118757188075532) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 972886384317087812) (lf 2023647) (lf 2023647)) (lf 878307492667850806))) (node (node (node (lf 1006706695) (lf 85768349745180) (lf 1006706695) (lf 1006706695)) (node (lf 1581247) (lf 1044940128051331110) (lf 1581247) (lf 1581247)) (node (lf 68726792478765) (lf 9002758786880050085908) (lf 68726792478765) (lf 68726792478765)) (lf 3473729)) (node (node (lf 1269787) (lf 117653515960364) (lf 1269787) (lf 1269787)) (node (lf 15906480331) (lf 1098989372571549770) (lf 15906480331) (lf 15906480331)) (node (lf 16443662547) (lf 990885387516067876) (lf 16443662547) (lf 16443662547)) (lf 3309941)) (node (node (lf 88859811084653856798556166) (lf 1135043453861691444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138003542139083) (lf 1044926379994693640) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360920) (lf 6789203553321033809962) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 113262784528428)) (node (node (lf 64324987412517) (lf 107764957872140) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852564517) (lf 1062939679260966924) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 8707908145663846449220) (lf 17249050817) (lf 17249050817)) (lf 102265520914490))) (node (node (node (lf 11476885643) (lf 117653515894824) (lf 11476885643) (lf 11476885643)) (node (lf 1630403) (lf 1004410480989077554) (lf 1630403) (lf 1630403)) (node (lf 1135039063399416036) (lf 7748461254658811691028) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359055)) (node (node (lf 1279039888305635348) (lf 1116998268757737516) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16174932173) (lf 127558315901032) (lf 16174932173) (lf 16174932173)) (node (lf 112434676543674628493180980) (lf 8707691955289546227748) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3473791)) (node (node (lf 57727112224777) (lf 963882476215369804) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510666272924) (lf 1044936275599491080) (lf 121510666272924) (lf 121510666272924)) (node (lf 2072701) (lf 9003056036550084984874) (lf 2072701) (lf 2072701)) (lf 878301994572759086)) (node (node (lf 7010591510958326464662) (lf 1004396185324437524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274567) (lf 909828284765110284) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 1062970471895367754) (lf 3178765) (lf 3178765)) (lf 1116999922857476160)))) (node (node (node (node (lf 1138821) (lf 1117005970372755534) (lf 1138821) (lf 1138821)) (node (lf 1531963) (lf 1004393987374891044) (lf 1531963) (lf 1531963)) (node (lf 7584161833) (lf 120960372588556) (lf 7584161833) (lf 7584161833)) (node (lf 3162407) (lf 9003074085033454960744) (lf 3162407) (lf 3162407))) (node (node (lf 14161207443) (lf 105559559241768) (lf 14161207443) (lf 14161207443)) (node (lf 1035941177349128326) (lf 1004411581708681284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856946281) (lf 8707773011286746021908) (lf 62129856946281) (lf 62129856946281)) (lf 3490139)) (node (node (lf 4362346525) (lf 7896125293534955274286) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 765693303332175880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 120960775913508) (lf 16577781943) (lf 16577781943)) (lf 10939105320)) (node (node (lf 11142328850567594852390) (lf 122606686879752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 876647) (lf 127558113624072) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 8560181064089500958776) (lf 1007735) (lf 1007735)) (lf 107215269134388))) (node (node (node (lf 2483101701) (lf 1117012567442522202) (lf 2483101701) (lf 2483101701)) (node (lf 16980074653) (lf 860280998456541222) (lf 16980074653) (lf 16980074653)) (node (lf 16846266603) (lf 7305649324896429572116) (lf 16846266603) (lf 16846266603)) (lf 3326259)) (node (node (lf 1237127) (lf 1135043453861691432) (lf 1237127) (lf 1237127)) (node (lf 8043708269824413548682) (lf 122610312069190) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952557) (lf 7231871364596804927524) (lf 17248952557) (lf 17248952557)) (lf 3309933)) (node (node (lf 88255274414894044026257412) (lf 1135019264605519924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 135804116066455) (lf 882795691481792520) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 8707691956389057855526) (lf 136905775456441) (lf 136905775456441)) (lf 136352529055784)) (node (node (lf 92487031301390908245950482) (lf 134153237331976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990851) (lf 1098959680723648524) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 7748542345840383574084) (lf 8658067577) (lf 8658067577)) (lf 981891933365026870))) (node (node (node (lf 4764852231) (lf 85767544471580) (lf 4764852231) (lf 4764852231)) (node (lf 1581121) (lf 1099000915765919782) (lf 1581121) (lf 1581121)) (node (lf 68726792233005) (lf 8707628896098669903892) (lf 68726792233005) (lf 68726792233005)) (lf 3178821)) (node (node (lf 10537361555) (lf 138546787024940) (lf 10537361555) (lf 10537361555)) (node (lf 15906480325) (lf 122610312167506) (lf 15906480325) (lf 15906480325)) (node (lf 16846315731) (lf 7231925407792333471780) (lf 16846315731) (lf 16846315731)) (lf 3449251)) (node (node (lf 1035927981531652258) (lf 918839882737614912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 138003407855771) (lf 882798990016725000) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302006923448) (lf 8707691958588081111082) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 119857706909740)) (node (node (lf 64325255864341) (lf 122609640030220) (lf 64325255864341) (lf 64325255864341)) (node (lf 15638241477) (lf 1044926379994693644) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 9002956972751445442630) (lf 3162371) (lf 3162371)) (lf 1135014320964337722))) (node (node (node (lf 42334217805837) (lf 136347495268392) (lf 42334217805837) (lf 42334217805837)) (node (lf 5704884293) (lf 122610311905330) (lf 5704884293) (lf 5704884293)) (node (lf 1135039063399366860) (lf 7305793440084505690132) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3490127)) (node (node (lf 14832345243) (lf 1080976068271767596) (lf 14832345243) (lf 14832345243)) (node (lf 16107815116) (lf 1099005867393450088) (lf 16107815116) (lf 16107815116)) (node (lf 1135043461982863588) (lf 990899681167441956) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89620667007004)) (node (node (lf 90068884532266470469812234) (lf 9150666036628746534988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138553297830044) (lf 945863679390810120) (lf 138553297830044) (lf 138553297830044)) (node (lf 1711438235534524524) (lf 990900781618610226) (lf 1711438235534524524) (lf 1711438235534524524)) (lf 878307492130979886)) (node (node (lf 1515577) (lf 1004410478975811604) (lf 1515577) (lf 1515577)) (node (lf 16577798375) (lf 1062950674377408524) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 9003074068540780544074) (lf 3178773) (lf 3178773)) (lf 112155823800355)))) (node (node (node (node (lf 1138823) (lf 119859854393428) (lf 1138823) (lf 1138823)) (node (lf 12550824091) (lf 1004403882979688484) (lf 12550824091) (lf 12550824091)) (node (lf 136905372803301) (lf 129756868476940) (lf 136905372803301) (lf 136905372803301)) (lf 3162411)) (node (node (lf 1220629) (lf 112156629106728) (lf 1220629) (lf 1220629)) (node (lf 4765294601) (lf 1004418178778546244) (lf 4765294601) (lf 4765294601)) (node (lf 1657386792662171752) (lf 8560235087493820203028) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3440993)) (node (node (lf 319523) (lf 1080963973643681844) (lf 319523) (lf 319523)) (node (lf 64327135043605) (lf 891794094777597960) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 1044956070835716132) (lf 66528440393833) (lf 66528440393833)) (lf 13086654504)) (node (node (lf 16040452267) (lf 107764957872136) (lf 16040452267) (lf 16040452267)) (node (lf 1892581) (lf 1099008059235991560) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 9002956965054864048184) (lf 2105595) (lf 2105595)) (lf 10939433012))) (node (node (node (lf 4630618117) (lf 136352529055840) (lf 4630618117) (lf 4630618117)) (node (lf 138551351525532) (lf 1004403883113906214) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040943787) (lf 990882087907393556) (lf 16040943787) (lf 16040943787)) (lf 3522871)) (node (node (lf 12416376981) (lf 864786790262095916) (lf 12416376981) (lf 12416376981)) (node (lf 1679437) (lf 1098987168514752575) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 8707610890496253411364) (lf 1990771) (lf 1990771)) (lf 3408241)) (node (node (lf 125355399856260) (lf 6443139124) (lf 125355399856260) (lf 125355399856260)) (node (lf 9076798001593970114710) (lf 120957285203976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 9002902911963730853926) (lf 141303956283577) (lf 141303956283577)) (lf 4496719916)) (node (node (lf 1089973376620322978) (lf 122605478772748) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7315726437) (lf 828752495148040204) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 990907379896434756) (lf 8658034801) (lf 8658034801)) (lf 1135014320695902262))) (node (node (node (lf 13355901063) (lf 95660598984744) (lf 13355901063) (lf 13355901063)) (node (lf 1441222253865320480) (lf 1004411579963850794) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 110016824881924623630434348) (lf 7453286327881157722132) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3342661)) (node (node (lf 12550627475) (lf 963870381587218476) (lf 12550627475) (lf 12550627475)) (node (lf 1695823) (lf 14765719743) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 8560090981101837107236) (lf 2007157) (lf 2007157)) (lf 3375485)) (node (node (lf 31338833174565) (lf 963875879145603136) (lf 31338833174565) (lf 31338833174565)) (node (lf 9224371956933029675162) (lf 1098971775351734280) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 8560181056392919564330) (lf 8389615675) (lf 8389615675)) (lf 131952334995500)) (node (node (lf 31339772796951) (lf 127556167467020) (lf 31339772796951) (lf 31339772796951)) (node (lf 15906676901) (lf 891806189405683724) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 1098999268645961798) (lf 3227907) (lf 3227907)) (lf 927848738507571264))) (node (node (node (lf 81000834017453136196747268) (lf 105557411659816) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 112163408068740) (lf 882810542673657912) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449731119) (lf 8560172037099036901396) (lf 7449731119) (lf 7449731119)) (lf 3293523)) (node (node (lf 270359) (lf 131948912214060) (lf 270359) (lf 270359)) (node (lf 63228026200147) (lf 93461307031560) (lf 63228026200147) (lf 63228026200147)) (node (lf 138555110105316) (lf 7453376408669798318116) (lf 138555110105316) (lf 138555110105316)) (lf 878301993364799516)) (node (node (lf 837765199679471754) (lf 1080981565829988436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 778327) (lf 1062957271447273480) (lf 778327) (lf 778327)) (node (lf 16980599005) (lf 1062970470284754994) (lf 16980599005) (lf 16980599005)) (lf 107214061338670)) (node (node (lf 35737953558569) (lf 909808494965243924) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040911015) (lf 120959432949772) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 1044956073922723922) (lf 3391773) (lf 3391773)) (lf 112156629106723)))) (node (node (node (node (lf 1204363) (lf 138551552344148) (lf 1204363) (lf 1204363)) (node (lf 16845856923) (lf 1004418176631062564) (lf 16845856923) (lf 16845856923)) (node (lf 136355549880550) (lf 1062977062656868364) (lf 136355549880550) (lf 136355549880550)) (lf 3522861)) (node (node (lf 10182981059645083369476) (lf 113256140750888) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 58829979623499) (lf 1044957722250641476) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192107241) (lf 1044956069761974292) (lf 132507192107241) (lf 132507192107241)) (lf 3539297)) (node (node (lf 1368227) (lf 105558753935412) (lf 1368227) (lf 1368227)) (node (lf 65426781003847) (lf 120956211331080) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 9003056033251550101540) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 112163272884264)) (node (node (lf 16174817455) (lf 122609103093768) (lf 16174817455) (lf 16174817455)) (node (lf 1876131) (lf 801722100888010764) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 1062970470687408184) (lf 2105535) (lf 2105535)) (lf 13087014964))) (node (node (node (lf 11074183301) (lf 1135043458626453624) (lf 11074183301) (lf 11074183301)) (node (lf 532543) (lf 1004418176765280294) (lf 532543) (lf 532543)) (node (lf 9224444023324234301610) (lf 7231871355800711905300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506491)) (node (node (lf 12349259924) (lf 105557411659820) (lf 12349259924) (lf 12349259924)) (node (lf 59928551661581) (lf 122610043666506) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332435) (lf 7231889378995314442276) (lf 8255332435) (lf 8255332435)) (lf 3506545)) (node (node (lf 30239724199943) (lf 119853210615860) (lf 30239724199943) (lf 30239724199943)) (node (lf 67626072694859) (lf 765703198936973320) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956185305) (lf 1044956070969933862) (lf 141303956185305) (lf 141303956185305)) (lf 105564055535660)) (node (node (lf 31339638579237) (lf 122606686879756) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852630117) (lf 945846087204503564) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 1098997069488488516) (lf 8657969217) (lf 8657969217)) (lf 927848738104918074))) (node (node (node (lf 1006739467) (lf 105557411594280) (lf 1006739467) (lf 1006739467)) (node (lf 581699) (lf 1062972119015325738) (lf 581699) (lf 581699)) (node (lf 139104127639757) (lf 8707664924895688933396) (lf 139104127639757) (lf 139104127639757)) (lf 3260747)) (node (node (lf 1286173) (lf 927847081589604396) (lf 1286173) (lf 1286173)) (node (lf 13893198023) (lf 129756869156972) (lf 13893198023) (lf 13893198023)) (node (lf 68727329169461) (lf 7305739405685070168100) (lf 68727329169461) (lf 68727329169461)) (lf 3539325)) (node (node (lf 57728185999399) (lf 1135012667535818816) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510733389981) (lf 891813885987192840) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599003) (lf 8560235099588448108586) (lf 16980599003) (lf 16980599003)) (lf 138551552344108)) (node (node (lf 101717107957927) (lf 134155384815628) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003074085041038983332) (lf 120958224842764) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 990907380299087946) (lf 3318163) (lf 3318163)) (lf 981891934036115520))) (node (node (node (lf 3422724115) (lf 6442876968) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 1004418177973239864) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 972886381095862292) (lf 16175194287) (lf 16175194287)) (lf 3359063)) (node (node (lf 188431) (lf 119853210615852) (lf 188431) (lf 188431)) (node (lf 102157552558725185994768402) (lf 111055640559624) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 8707755005684329529380) (lf 7986667575) (lf 7986667575)) (lf 918841536836894748)) (node (node (lf 8633913991695749628042) (lf 1135039055815114836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1827023) (lf 1098987168514752520) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 7453367412465659838520) (lf 139104664527069) (lf 139104664527069)) (lf 107214061436974)) (node (node (lf 66524816023605) (lf 122610043224084) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076870068535266164902) (lf 118760543928332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 127558114541672) (lf 3490079) (lf 3490079)) (lf 1117004870861127756))))) (node (node (node (node (node (lf 286739) (lf 113260637192270) (lf 286739) (lf 286739)) (node (lf 16711622839) (lf 1062972117538930708) (lf 16711622839) (lf 16711622839)) (node (lf 66527500754985) (lf 120959835652108) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260709) (lf 1062977070173093992) (lf 3260709) (lf 3260709))) (node (node (lf 12013707411) (lf 1116992771199516712) (lf 12013707411) (lf 12013707411)) (node (lf 118211393151111) (lf 1062972119954849848) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 972888580119150612) (lf 16040714415) (lf 16040714415)) (lf 3359067)) (node (node (lf 1564823) (lf 95663954493486) (lf 1564823) (lf 1564823)) (node (lf 981902380672499858) (lf 134148203315208) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 990907377748951076) (lf 16577880279) (lf 16577880279)) (lf 1080971123422527516)) (node (node (lf 1351139264859291684) (lf 122605478772744) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1585337444088922144) (lf 127557845188616) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 9002893914660080746552) (lf 1056891) (lf 1056891)) (lf 107214597963828))) (node (node (node (lf 1089541) (lf 1135024766928781398) (lf 1089541) (lf 1089541)) (node (lf 9224227823600260169882) (lf 1044957720103157796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 6567779561946705330196) (lf 7315742763) (lf 7315742763)) (lf 3162419)) (node (node (lf 1237015) (lf 138546787385384) (lf 1237015) (lf 1237015)) (node (lf 99740291233317385788735498) (lf 1004413780866187334) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974511) (lf 9003074038853966594068) (lf 1974511) (lf 1974511)) (lf 3211625)) (node (node (lf 88253503491431971867082756) (lf 112155823800372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119311441748119) (lf 765702099425329160) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 7231952430489609371686) (lf 136905775554777) (lf 136905775554777)) (lf 10939531304)) (node (node (lf 32439284441139) (lf 127558314950664) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990891) (lf 120956211331084) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 990900782826569796) (lf 2023615) (lf 2023615)) (lf 918841538581725238))) (node (node (node (lf 1543577607) (lf 1116978477548240924) (lf 1543577607) (lf 1543577607)) (node (lf 1564859) (lf 1062954526560845862) (lf 1564859) (lf 1564859)) (node (lf 68727060930637) (lf 6567806583544469602324) (lf 68727060930637) (lf 68727060930637)) (lf 3506497)) (node (node (lf 3959660571) (lf 6442876972) (lf 3959660571) (lf 3959660571)) (node (lf 121509793849541) (lf 1099000918181838922) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662515) (lf 8560054952304818077732) (lf 16443662515) (lf 16443662515)) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 7527136373262611120182) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510733373595) (lf 1062940778772611080) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 990889785965297706) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 10939433004)) (node (node (lf 64324987412501) (lf 122608700391436) (lf 64324987412501) (lf 64324987412501)) (node (lf 6778560549) (lf 1098968476816801804) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 9003056050843736145988) (lf 17249018097) (lf 17249018097)) (lf 107214866743354))) (node (node (node (lf 13624369291) (lf 119852807585832) (lf 13624369291) (lf 13624369291)) (node (lf 1663171) (lf 1004411580500721714) (lf 1663171) (lf 1663171)) (node (lf 1080994218402152652) (lf 8560117993903508357140) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3408207)) (node (node (lf 1279039888305635340) (lf 112155823800364) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1695949) (lf 129757339156588) (lf 1695949) (lf 1695949)) (node (lf 139104933028083) (lf 7305793448880598712356) (lf 139104933028083) (lf 139104933028083)) (lf 3506559)) (node (node (lf 57728185999369) (lf 981896874993287244) (lf 57728185999369) (lf 57728185999369)) (node (lf 138553297944732) (lf 1062950674377408520) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227619436) (lf 9003074050948594499626) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 837765199141748782)) (node (node (lf 9076653869361651925142) (lf 1004400583371014164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274535) (lf 118759604289548) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 1098999268914397258) (lf 3244301) (lf 3244301)) (lf 1135014321366990912)))) (node (node (node (node (lf 1204357) (lf 1135020368882270286) (lf 1204357) (lf 1204357)) (node (lf 11585104751532957909018) (lf 1004396186398179364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8121032745) (lf 1044950569250865164) (lf 8121032745) (lf 8121032745)) (lf 3211559)) (node (node (lf 12013756563) (lf 1080969471201902632) (lf 12013756563) (lf 12013756563)) (node (lf 1035945575395639430) (lf 909834889686761540) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084186217) (lf 9002920916466635718676) (lf 70926084186217) (lf 70926084186217)) (lf 3318163)) (node (node (lf 6509830173) (lf 837769590141796404) (lf 6509830173) (lf 6509830173)) (node (lf 64327135158341) (lf 801722100888010760) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 1044953871812460580) (lf 16577650871) (lf 16577650871)) (lf 13086588968)) (node (node (lf 11142328850567594852366) (lf 122606955347976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 942183) (lf 134155183489032) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 9002902921859335503928) (lf 1007727) (lf 1007727)) (lf 112163272884276))) (node (node (node (lf 4630585349) (lf 1135026965952036954) (lf 4630585349) (lf 4630585349)) (node (lf 16980123805) (lf 860285396503117862) (lf 16980123805) (lf 16980123805)) (node (lf 15906726091) (lf 7453223277486374420500) (lf 15906726091) (lf 15906726091)) (lf 3359031)) (node (node (lf 1499287) (lf 95661001654316) (lf 1499287) (lf 1499287)) (node (lf 8634004080183119200394) (lf 1044943978019749958) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974509) (lf 7305658340891777351716) (lf 1974509) (lf 1974509)) (lf 3342701)) (node (node (lf 11074289796) (lf 113256140750900) (lf 11074289796) (lf 11074289796)) (node (lf 9076798002144061571270) (lf 891802890870751240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 9002839861568947552294) (lf 136905775325369) (lf 136905775325369)) (lf 138551552344104)) (node (node (lf 92487031319405306755432466) (lf 134148203995144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990819) (lf 747687700647411724) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 990902981849858116) (lf 8658067569) (lf 8658067569)) (lf 100066497658934))) (node (node (node (lf 4764917767) (lf 85768349777948) (lf 4764917767) (lf 4764917767)) (node (lf 1441187619047669792) (lf 1004403883382341674) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 110016824881924623630630988) (lf 9002776801278559600660) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3227973)) (node (node (lf 10537361547) (lf 837769590141796396) (lf 10537361547) (lf 10537361547)) (node (lf 15906611405) (lf 1044957723190165586) (lf 15906611405) (lf 15906611405)) (node (lf 16846315699) (lf 7305712384087305895972) (lf 16846315699) (lf 16846315699)) (lf 3539321)) (node (node (lf 1035923583015338118) (lf 7896125303430559924288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 138003407790235) (lf 891806189405683720) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854496202495295672) (lf 7305793452179133595690) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 119859854393388)) (node (node (lf 64324987297813) (lf 14497079308) (lf 64324987297813) (lf 64324987297813)) (node (lf 15638241445) (lf 1098969576328445964) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 1044953874094161990) (lf 3187075) (lf 3187075)) (lf 918839888039215168))) (node (node (node (lf 9887652997285959254020) (lf 138546786959400) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97926681115943859833552900) (lf 1044957721042681906) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1957999) (lf 7453367392674450538516) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 14832345237) (lf 963883575726948396) (lf 14832345237) (lf 14832345237)) (node (lf 1728595) (lf 1099008066416705644) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 8560172045895129923620) (lf 138555110105330) (lf 138555110105330)) (lf 107212853051420)) (node (node (lf 102816082649227) (lf 963883575726997582) (lf 102816082649227) (lf 102816082649227)) (node (lf 1826911) (lf 118760409694216) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 9002902918560800620594) (lf 139105067245789) (lf 139105067245789)) (lf 918841538044854318)) (node (node (lf 35737953558581) (lf 1004411578487455764) (lf 35737953558581) (lf 35737953558581)) (node (lf 15638257863) (lf 1098979471933243404) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 120960776290386) (lf 3277077) (lf 3277077)) (lf 112163272949836)))) (node (node (node (node (lf 1204359) (lf 13087014996) (lf 1204359) (lf 1204359)) (node (lf 16845856947) (lf 882810541331480612) (lf 16845856947) (lf 16845856947)) (node (lf 1117024664621465828) (lf 134154915053580) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309867)) (node (node (lf 46732801187861) (lf 1080976068271767592) (lf 46732801187861) (lf 46732801187861)) (node (lf 7047012361) (lf 122610043617348) (lf 7047012361) (lf 7047012361)) (node (lf 1657395039200723052) (lf 8707809040083765051412) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473761)) (node (node (lf 352291) (lf 1116994970222805044) (lf 352291) (lf 352291)) (node (lf 1531287650685304900) (lf 909808493555515400) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 70926621122665) (lf 1062970469345230884) (lf 70926621122665) (lf 70926621122665)) (lf 107214597963816)) (node (node (lf 16040452263) (lf 122608700391432) (lf 16040452263) (lf 16040452263)) (node (lf 1925349) (lf 738671705165299724) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 1044953873154637880) (lf 2105591) (lf 2105591)) (lf 13086916660))) (node (node (node (lf 2483200005) (lf 138551552344160) (lf 2483200005) (lf 2483200005)) (node (lf 138551351525532) (lf 882810541465698342) (lf 138551351525532) (lf 138551351525532)) (node (lf 16846250187) (lf 8560027921910960783380) (lf 16846250187) (lf 16846250187)) (lf 3277113)) (node (node (lf 14563860629) (lf 963865983540641836) (lf 14563860629) (lf 14563860629)) (node (lf 59928551710789) (lf 1098987168514957382) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679251) (lf 9002758795676143108132) (lf 7852679251) (lf 7852679251)) (lf 3441009)) (node (node (lf 1368103) (lf 136347495596084) (lf 1368103) (lf 1368103)) (node (lf 16711885015) (lf 1044925280483049480) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 9002920926362240368678) (lf 136905641238745) (lf 136905641238745)) (lf 100066497314860)) (node (node (lf 1089971177395601554) (lf 105014366601228) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852597349) (lf 882795691481792524) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 8560235113882099269700) (lf 8658034785) (lf 8658034785)) (lf 864793393975787578))) (node (node (node (lf 13356032135) (lf 3490021416) (lf 13356032135) (lf 13356032135)) (node (lf 1581241) (lf 118760074985514) (lf 1581241) (lf 1581241)) (node (lf 110016824868412175078228012) (lf 972875385979420692) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3162439)) (node (node (lf 12550627467) (lf 100062001020972) (lf 12550627467) (lf 12550627467)) (node (lf 61028197556295) (lf 14967079128) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 8707664933691781955620) (lf 68727597867093) (lf 68727597867093)) (lf 3391869)) (node (node (lf 22542605918217) (lf 105559559405632) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224371956933029609626) (lf 1044932977064558600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 8707755008982864412714) (lf 8255135803) (lf 8255135803)) (lf 131954482479148)) (node (node (lf 65424767508531) (lf 127558314950668) (lf 65424767508531) (lf 65424767508531)) (node (lf 16443547845) (lf 118758664650764) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 8707908146763358076998) (lf 3260675) (lf 3260675)) (lf 107215269298240))) (node (node (node (lf 9887797121271134789636) (lf 113254932578344) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1026932878448541828) (lf 1004410481391730744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194347) (lf 8707745989688981749780) (lf 16175194347) (lf 16175194347)) (lf 3342675)) (node (node (lf 270351) (lf 117654187327532) (lf 270351) (lf 270351)) (node (lf 50033483997203) (lf 101158827950088) (lf 50033483997203) (lf 50033483997203)) (node (lf 2023543) (lf 972886382169604132) (lf 2023543) (lf 2023543)) (lf 878304192388087836)) (node (node (lf 1053944579064422562) (lf 131948912312404) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 778319) (lf 1098986069003108360) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 9003056040948131495986) (lf 17249050869) (lf 17249050869)) (lf 963877534318641198)) (node (node (lf 66524816023607) (lf 1004413777510744084) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577781959) (lf 1044942872669356044) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 1062970472432238674) (lf 3490077) (lf 3490077)) (lf 112163273048140)))) (node (node (node (node (lf 1597579) (lf 981902379597906006) (lf 1597579) (lf 1597579)) (node (lf 102816351084699) (lf 118760074936356) (lf 102816351084699) (lf 102816351084699)) (node (lf 136355549880548) (lf 1099005860212703244) (lf 136355549880548) (lf 136355549880548)) (lf 3359023)) (node (node (lf 83418980840616371454885892) (lf 1117005965339246632) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 50033081278475) (lf 1062957277017636932) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194349) (lf 1062970468271489044) (lf 16175194349) (lf 16175194349)) (lf 3162467)) (node (node (lf 1400995) (lf 963875879145439284) (lf 1400995) (lf 1400995)) (node (lf 47834326425623) (lf 1044916484389896200) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164280) (lf 9003074047650059616292) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 113262784528424)) (node (node (lf 1974447) (lf 122609640030216) (lf 1974447) (lf 1974447)) (node (lf 1925351) (lf 891794094777597964) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 8707908139066776682552) (lf 2056439) (lf 2056439)) (lf 138551552344116))) (node (node (node (lf 13221666949) (lf 85764860084252) (lf 13221666949) (lf 13221666949)) (node (lf 516155) (lf 118760074952742) (lf 516155) (lf 516155)) (node (lf 1941613) (lf 7748380189865518874644) (lf 1941613) (lf 1941613)) (lf 3350935)) (node (node (lf 14496743572) (lf 112155286732844) (lf 14496743572) (lf 14496743572)) (node (lf 1495254455082844172) (lf 122610312101962) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7718199347) (lf 7305676355290286866468) (lf 7718199347) (lf 7718199347)) (lf 3539313)) (node (node (lf 56628540203047) (lf 131948912312372) (lf 56628540203047) (lf 56628540203047)) (node (lf 12765696389844703002650) (lf 828753594659684360) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141303956185273) (lf 8707908129171172032550) (lf 141303956185273) (lf 141303956185273)) (lf 107215269134380)) (node (node (lf 31339638579221) (lf 105014769303564) (lf 31339638579221) (lf 31339638579221)) (node (lf 7315693637) (lf 118758261948428) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 1044956072983199812) (lf 8657838145) (lf 8657838145)) (lf 107214866645050))) (node (node (node (lf 2885787659) (lf 112155286667304) (lf 2885787659) (lf 2885787659)) (node (lf 614467) (lf 1099000916034355242) (lf 614467) (lf 614467)) (node (lf 139104396091621) (lf 9002812830075578630164) (lf 139104396091621) (lf 139104396091621)) (lf 3293515)) (node (node (lf 15944730714125) (lf 105558753935404) (lf 15944730714125) (lf 15944730714125)) (node (lf 16040714443) (lf 134154915668084) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187077582389332) (lf 972878685588095012) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3359103)) (node (node (lf 57727112241161) (lf 1080969471202164800) (lf 57727112241161) (lf 57727112241161)) (node (lf 139103053766813) (lf 945857082320945160) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 1062968270724628522) (lf 16980598971) (lf 16980598971)) (lf 95668450787374)) (node (node (lf 101717107859607) (lf 1004392886789505044) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892455) (lf 1098976173398310924) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8707809069770579001418) (lf 3350935) (lf 3350935)) (lf 105564055797824))) (node (node (node (lf 5570207763) (lf 136347495333928) (lf 5570207763) (lf 5570207763)) (node (lf 5839118407) (lf 118760075100216) (lf 5839118407) (lf 5839118407)) (node (lf 16040943823) (lf 990900779605344276) (lf 16040943823) (lf 16040943823)) (lf 3408215)) (node (node (lf 86441664369572614215221262) (lf 131948912312364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438002440724053245970) (lf 14495612936) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 9002902910864219226148) (lf 16712130803) (lf 16712130803)) (lf 107212853379100)) (node (node (lf 24741897609229) (lf 1117024657037197408) (lf 24741897609229) (lf 24741897609229)) (node (lf 193522637217886) (lf 1062960569982205960) (lf 193522637217886) (lf 193522637217886)) (node (lf 16980549869) (lf 7748515317645549535288) (lf 16980549869) (lf 16980549869)) (lf 1080971124630487086)) (node (node (lf 66524279119913) (lf 122610311659540) (lf 66524279119913) (lf 66524279119913)) (node (lf 1908841) (lf 1044943972181000204) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 129757137797228) (lf 3522847) (lf 3522847)) (lf 1135019269370642508))))))
set_option maxRecDepth 524288 in
private def p21660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc06130830086ff0dc41bf438186e20e02353c2630d4d31c60888c7088b30de422c4ecb8b7e383a743c4291d0d398e1338e629ccb13447324e3984b638e271dc3c11c7538de0908e369c9f08fc72744558236115213bc26304ed3b261e682789c3b0d7c70e4ec7807a04ba762c03f04e9066612581988263046c09842e386fa0b8a0bac11f02e905e608f817882ef047c0bb435186f20d42139c26304e50ace13382b2855b099c15642ab84ce0aaa27ac12109e907a612481e883d709240f54227848e089a0a8c11d02a1053608e814c82a704740a9417b823e05ea0d9c121036506de09081b6861b09a4186430784d20c1a0a5c11d02950a3e132828e866b0dec19a433386f60cca198c37b0661079e12481e6837704840dd41b5824206d20dcc121037105f608f817c85230994148428d84ca0a32144c26505110a2e132828a855f099c15742b184ce0ac2185c26906150cbe1bd832e86b30de41ac435586f20d521a9c37906a50d5e1bc83569b23099c6c84eb984ca3ae2648c20719210c1613483049b9f047c6e74ec387b204ca718c37b1c6139061248e40829f0fec0a74ec181d2042a341c3a109d918ce319869b0d0518c636686309d7f138c699c6530d8930f661e8d329d7b17c43624ebb87f20fc42a346a787a61a9a75cc05707f60a426d9c013073604d2698c3a300363962648c2490a0a02bc0f34c7186e216fc1c14c3f987e0c4c1878c70987f324418a8db2987b30f461f83151a6130f6189830f18793ade1898db49b6f0c541898db69d6b16dc1ba8ead05e21a1c34486e10db21a4433f838301ea0c82759cea9021e3ac634e80e50bf3192c2fc4eaf82223a7a756c0cb0aae0bc419f438786e20e1a23cc37b067111de23c84770761079612480af03c93aae34a86cb8d9a1b2a754c371021e0e0a753c19302ed3a961ea81349d47065c25281a29d430adc15e8c0a971f0f6c5c74df99942370c1888df89a73165c2cf85849a67311469c83111a653a7e1b885bf0706395412a4e9d820202f274dc42700be0e4c0b586a50c3318fc30c4e99821202f2182c37906f60c1274bc3f907ea16a20d6c11903590c26134808906113a5613483088bc71a3c2f14e9384ca0fbc1464659823a0fc40a6461f8cb2187a748c393028e177c3524dcf887601a40bd4db99d2205b260cc48509020ec20b6c11700be05b2603cc071b720a5c6d2461583061852603c299052a373a5facc0717ea0adc60c46d38306017c15d86d29d2338a42f24e8f8b3e16542a646d384be10a43698e869d1b0ae46e04e8b806a3a12744c101017d3a1e08b806302d93a161df826e8c2b0af41df842704b6045c02f803502da185413746538d1e194a741c10101813a0603f8037039e0c4c7198e7f9c5e02722f8c68f0be139f62c084ee9cf719542f9c63f0be52e3e020813497072e0c5c7830f16e139e65c18313171d158e1cf83a10ac539de1cb83990ac525261fd89489ceb025c0724e7388e6112424b4e718b66094a1c2c3710b760e12737c3c1084e045c02f8e3b02d639b671486009cd715642e085a89cd309941be837b0521399e296853f0b51336e031816a8c4f1b443134133823600f40994cad99b605840ad8cac99b7349c0ab8cda9ccb024c18641d984820762707c23d1c1d053e08e8057032e053a731c0d3019e0ab2730c6411cbf1b8430f40e386e20e140718e5d8d2617d636c85f49cb702c40604e5389f6394a2adc5bb06e211c416d84990cb219922acc55b0ab20ec272cc11d029d252608e8948916f066c45b4e5788e6126272ac6470d331a6c34c4e53848204e4239819101fa076a728c0af040a0302727c5570196083a726c379048e15842d44277807e09da721c3931c86115a725c3bb0255153e2af85a88a97153c2cb854a9c931aac3024e4782ca04a2722c39b072a0a32721c6a90da21a7a71dc1130066061409646ab8d8e1aaa30ace3b0c29390628780b303cd38fe1ce8399042606e271ec40d08a538ee368864c9c730f0c01c831504dd38de2678561037138d6189807f013d38ce1e281cf025938c628780b3066138be30385ef8d6217ba716c5250a6216a222cc55d06a911561e78130871714ac29e85a8810b11641c5845481070214041810a9c4f098c7134e1b86fa121c17146138242386a2efc5df0c2538ae2c984990dbe196637086b28caf1b4432c427b84c609ea2e7c5cf0cad38861318e209c531b4430a4e27859a0f4c13d427584c609d2339c0b1021517662ec86728d4f0b4413d45d38ba61a9a254c4a9083118a62ec86289c4b196c36386709c470f3c09a46d38546177430b460f8da6183a710c3d704f5197e2588418825f046c09745dd8bba197a13cc26304f111b62368bb7079a2f0a306c6d10c1904d608d813488db0f3c1ed8bf688d311b41cb84689c3f02b405580249c3b157406983549293015c0a848878c721b8436a4255847a095227ac087036d13be27a839909dd220644081fd03de07ec4434881910225240f88890910307cc0ff88809c37021c26381b69c3302bc0604d91819e034c1584d7d9c32364415e8d7c9c330aec15c8d849c2b03440678e1496f30a4c14c8b788253044c0944e1785e21fc270ac087004a0eb40dc4e1380a6042a708ce111c2600a40168b969c273844584803315e138460158031006e2bca707c11104a5) (ReplayFast.packedGroup 6 0x3c5c5058f131496071c0e089e1146604cc10583cf1e293c5e7878a2f049209140de81c51466292c105853b147d3c5605d85449e273c3c51781070492091476189e1037e28cc1058f118a7602fa787c247049206d40d98ef30732131c00789e1026a292c0e78a0a899f08fc2aa86a08997133c265456b8aaa15aa4a0c07912813c3605880be9de3154c2d8810f1de10d5606c856106a93c2e2d88ef09e13031c2aa820e9e0f14340f54f0589fa02a40ed4f038c761a92780c40911453b562058ed48adb11242b64de581660cd25fac4f90a391b665fa86d91b5e0af46f2408d812202340854eff85c60bb277ec24701a2042a77dcd3309bd242e054890a8c7b05a431e4ee3886205e2730ce61031d39d60888ee2883f032473a441d883a0e5420f4ef98092051a77bc43902f539be0878e6e9c6f167c71b81e69deb19ac34b4e4f834e393a779c08703650cce05983329de30e1c36fce8b0ad118d631a86de926709a41338352921713f40ec4669921619a2152c93305493bbe2f586549ddb002430b4eeb87ee0a3a773c3d902613b960978131001a0e5c0bc467d8d121a4a12ac25501ce17dc32346298cfa1a441c345d78c52175a30fc61f092d3b4e22584969da3131418446678d12199a724c07517af115c2f586ae928b141c2d449438536250623a82d88997132c2d4493788ea063a499c5dd0bf924ae2d18198924b10c40bb467386f619ca050c0a30142009248bc1690421242e340832291973b4424b487f8c161952429c55705360d0236ec07905b51ad62b083588cc73b4c24b45f98bf21b7231ec0cb0aae084230dcbd7030a357a07dc94101f63b922d9c0af03d1162e079821089370fc472c449387a609ca07dc1a101f50d5e1ea81308313034c1ab418787f60a3a07dc943031203ec0c3822f124a16f44a0811104aa191435c8925128616f4499887e830f214c0c38925021a3a7c4a0418d8782061471d8e4908ad061e429887f030e250c07d88cb0456245c4a0810f0b76031c1c386930d3217d4073818502fe189431e86bd0422163c0cd8493121605640c640fb92823b944a18945093608a446589171dd61554372847302d21acc72f863901f6063a24dc943128a16bc4298941021e0e1c773844911950afe06c856106ad062615f81890b66214a0c4c87f128610344958189124a3ba432286b9092a112c46541899256232c03688cb0456245c43f89431256112c20684950d6a186c0c481691dd5125624d858b09290afe43f8943081a24ac4a285af088e126c35e86b50d32198c36182bf10a625041c3856b022215544928229122d0afe4a18945088e232c03682bf04da24da774c10d1dd13bae0cd890a9dcf1a4c34b86c30d723b9a774c5bd04a93b9e2b5858f092d24ce17389329dc305a40c74187830e3b842d9c22f0b653b9675789249dc716fc12a4ee190a62504087887f1d3e24940d0819b1286242c20685bb1da2395a76fc0af04153b7676884989db71ae424c4ed9818e039a76bc0e71cba0e1a769c6490d7d061e0c385b3924a3abc4a041878b66251411488cb030e245a07dc0fb042116ce42989451da624942d9810d04aa191c34c838712810cfe064855305e20cfa499c933081a3b5623884989da7214c4a28941021e16c40d0819b1286232c48586e51da30e1c767c6990d793ad623a81909d5b154c19f4ea78d2a3a6e34083209d1b15ac745c6c30d253a1632985fc9d0318642ff4e73807a388a738c6a10d21187600485fc830f06840c385af1285061e2aa819b0342242c4a181690892061c2b5861d0db939be2d883869ca72c241898b3a9c97024c26881b89c67002c00b80a49c2b092c0854cdb822e3a6a374c4f91d69038e08780e28dcf07e472943838b6e0e0a372c5af1ce51b8e0908e148dc30dcc75646d985763a3236bc2bd1d151b4608e8ea68d9b08f473846c782263a0235dc25b1d091a6e0c28e6e8d1f10a466d468d806e38ca325c1131c95049e0898126831f090c0c7416b822e05aa153c25f054d076e12081da828f04540a34145822a05120c8c24303210a8e12f82a2831b090c0c6412b822604aa096c113025906be08c81ae84a708f41294251847a0942127c23d049d09be12d826e85ff098417f428584ba0a1217dc26105f50c0e130830285fb098417e434186e60d0216cc37705b117ee32585fa8c93192c32446358c9618d230ec64b0c3903fe34d80fe8bef1a6c2fb46638d36198a336c69b0cd918fe34d868c8c1718fc30545eb8c7e17aa316c63f0c59002634780088bd31a3c2f446758d1e19d235cc6bb0d7119ae35d866a8cf71b3433d46818d9a1a02361c6d90dad1a2636c86888cf31b6433c463b8db218ea30dc6d90c351a8637086a08bb71b842ed46878dc21a1a33ec6e10cf9199637086648c731b8431c462f8dc218ba358c6b10d8518de35886368cb71b1c32d45e78d8e179a34fc6d10d3d173636885cc8cdf1b4433745938dca164a36fc6e90b251a9637185928d471b9c2c946a18dbe164a1c9c6a107251a7e34f83928bff1a941c945fd8d460e4a07fc5fd01fd17ee2ff80fe8bb717ec07f40098bb600222ebc5d7001117562ea80088ba3174400445cd8b9a0022766c2dd0565083e11f820e842308fc108433f86e60cfa190c37506410c8e1ba832285b70ddc16d42a184be0a82152c25f0549)) (q (ReplayFast.packedGroup 6 0x44c0c2816502523c7430086570cde39fc0e1846d000201240258c99051a0a3c16a831b05fe0bf41c8833b0562340469ac2bb054532666c78d6f193234d2680cd931ae234dc64cc1dd036d11b6337860d004e003c006800b04c2173402f806108da06dc0dc81d1052e3264147831b05fe0bf41c7833b028e0ac469b81dd1b2532661098d5888db00340058d7105620cec17e831b051e0a5c6b7428187320ecc013800f04c2326403f82811c1a347460f8b93030a11b4604c113004e003c0e181c91ea635dc6d081dd0372350410981570092359479e812888db01fc0138e7f1c750a0603f83b3004e12dc1408e031a1e304c0898185039e3d6434683010c12181c19d85f10d6238d427280dd0aca0dac6fe428180fe0e5c1ca8027001e003400582811a362e4460e81cf1eae12dc03f8027001a002c17f830106360cec14782b11bae37a402580611dd90a0625b807f07320e5c1d9839504c234042368113039e3d6417f830106360cec14782b117fe302414083390a2610947a083929eb3073c7ab4eed839e044c03f82610b9a17b404e4d0180fe09843638b371a02071c0e68cd519c606dc0dc81dd041a084c6598cc7022a0124213818300be3bb40b64d018d8e2cdc25b807f1a020bfc33b866f0be61b0471a84e501ba15941b68d149a031b1c25b807f04c20c6c1478cfb00963d643f682811eae0c0419d82b11a020184212861c9eb301fc15d8d0105620cec1808f578cee3d562f9809c8d8f06143634c999946329461b8b1f175212dc6338e3b0c0e1ac42718f570a260c6c19c8c9898cf06140e281cb1eaa316c63381b903ba08341098c411896055c736c427025239b40b64f57896e38ec30086070cde1ac417d84e5067615941b18c9c9eab07140db8c5a9ea7070c0db8d769bcb143c6f24f51872e0e5416e828d002a0aba7a7c03b02593d36019802d15f126960ea8249048a05640ab820b0a722692519ca3302553cb630786029e23091c12280ef1e212abe1e284b9025606b4519c6270c0128b60ea81571329276e29d8e7c93b3091c122823084ab043412a49d5810212fc18049cb87a213ca4dfc6490d9d22ce459813910b526de1cb84ec936726cc51989b6936727145718aaf1366075401d8a4b022a27544e589bf13b2276c0e78f2d0d1927661238249145926fe1238249049609140d184ab13b206044df8f4782ea00740d94f458a72082a796c31300fe39fa571c24704923bca557c24704923bcc4d989c5155e2b8a790c07f01392b8e01d81d502b2192c30485f11496272c03f831101392abe1238249039e06d426389da8cb3061409441d583aa1964124824b1e892946005839504f126664e2817f14a119664cc89950cb207547908f469333266432ccf2d134a196457182cb155e2a6a7a5c6ad1e9317a479c4f47852e2a2a7a2c14d072a052c79ac00b04f126664cc81d4955f3cb40ea8f2105320a545574f25898a3a5232cc1d50cb23c92547c05f00c2294479a8a8e9d0f10a47408e869e6f002c09a4f1b82ee3c6c0ba4f259e4a3cdc0ea4f43895e068a7a0c6b109c53cfe06e836c89db0e9c2764f3d80be3c8a314c247048a18a24ccc29913313cee1238249154628b45314f379e423cdc54d8aaf052a269279cc05f00e53cde79b899513333c8414989989e6f3c8414b829915153cd6123824b1e6710ec034817c9e4b0754124824b1e4a0e540a64f279e4e0bfa798c02d038a192a797c4270d3d3cb632c81d49e57002c13d4f29873e0aba792cf2503a9262e03e81c313153c9e33a86089e4b0924125827b0016052a791c0090c113c86124824b07f6015c0a946598492092c32c4f1d806e07244c54f1b873e00540a94f1987a60b3413b4f1789620bb2789c3d71d4d3c462c082369e1f091c12282369d4f0b2c1394e2f879a09ca525c2470492024e04984d10375291e01f8ec8948b27840394a37848e092c4924a2f813a3af42714a2d898e06d2505c05f00e927862f386049377091c122823293170274717864a920b0e342084633813a38bc09541d787de0a3a0eac1d714163c5c124824b03aa2414123890f03ae282c45d8169145a05dc2188a47030a26ea0ebcee7146628bc5c78a3703aa292c31989e103ae00e418a898b097206b43158a3f8be20272519c247049206d40d98399001e04d24c5cf0f038e28ba319ca4b048e09241228ef3007a3c6c517813503820f3c5198f19041518a62bf823283af091c124807b00fa06cc51741d5947e07540f68f1114163c747898543066e29144c58165052e21ec27e80a91e0a18cc19141d59e3a041c2ce85a70c52151c0ea8a37079a09e401f80bc83ab09147898a331e3a16742d386290a9221e419b8a4b1e22282c1238249062a0c3c4f08ef3145e262c0ea81d702c221d443d8ea710f921e643c81f5123918a65198f11141618a40b0898a8c5328cc12482471e3e3bcc51781d703aa28fc1228f1310ea3c7429b8337148a262c43d887d022216fc14b862906453a9e7538c709e233c740838f211d8602f40838f109e432e3c51b8f1d1e263c6c7908f23148a0a644c54f23820e150c05f4f219e263c6c78fc10701793c767898249048a03ec1058a3303ee07e443a4f1b94960924122803d026a0f3c5228f1901f6082c28c8a329e3316742d38f159e2a151a789c59d0492169c1228f0f145e) (q (ReplayFast.packedGroup 6 0x13840e28efd03722e720a3c399072e0ecc1ca8027001e003400582610502051c1b5829d17562e5c5d68113096e0a8c300866f09be2e84212869f07ca2e7c147831b05420bec5ce833b09c62e9a26fc2b106760bec14b831b051e2e7a203c16503022e6c0bc818b03262e641f3804902890a8e0b2839907663cc40948b9d03020e4c5cd429d87320e5c1d983950546329c61c829d052e320a14ec165096e0a3414782d506360a8462e8405053a1804646866f080e0ac2150c165096e02047938f30853b01840b28113096e098420286010c0e195c33786b105420bec14e833b0d3e327c1f38c4309be072c0db81dd18d1137e30784e485430a8419d84e3193d1016094817f189a0e4e10981b885470e641cb83b3072a09841518393187612dc14b8c2d051a0a3c7a882d5063630bc21282bb088a1fb432e85dd0d6217642fe82fb080a0cec26f8c350c1f15941b14393872617b42ffcc8f055e0b7414b8c848bdb05940c281290bbf18242f4846c872705940c281290c0a1aac300811304c212dc1c985ed052e177a2f6c42505761a7c20184528bbf12dc0b28185025218043378c7b051e0c6c17d833b1912138e1b18365045a06e21c9c4b702ca061409486070d62180433782b106760bec18d828f052e31f419c851309c6072c0db820718c50a8e1cb83b3072a0e4c30082a302ca1962151cc3b184e12dc04082a3185e0abc16e82ff852e30b2151c061084a0aec14b8c2d051a0a3c16a831b0546389417f4393872e0e54130866f072630ec61384b7023202044ea82ff06760c6c158828f185e30b4030804b0b990e4e3378397076605940c281290c1217a41c98c5f13aa11b419d82b1191d0e4e1d98657072e0e4c0e285df052e314a2efc395051a3d4416a8c55088b01842128d34872712dc0c281650252181c35886090bd219bc27284e30aca144c1c98c5718b20ce41b1831b080f0cec17d43938cde02044ea82ff08da0cec18d82b10672321a1b5c399072e0ecc1308b2116122c8c5788185096e0bf471d86010c12181c714866f0bd21ac42728565163a0e4c58789d506760ac41b58b1701ba018415d8074872706e4106821302da2c3217ec11307320ecc0e281cb161e2c440db81b903ba08341098b0b161a0f9c2138e8102d9051e1cc839707660e54013800f001a002c03f8147096e0bf41c98b3915e6101c33b866f0be618643608445038e2ca40dc820d042605b45934445896e38d427280dd0aca0db459a440784c20bfc180831b06760a3c1588b2f16620f94030842505761fb4141861c872712dc03f82610226073c2ef8b05080e0bfc180831b06760a3c1588afb15fa0f94212839316021ac42f784e51c6a159406e836a880f073c08986770bb219bc30586c10c961a3427284e3080e11141c945df839e12dc2ef86770cde182c360864b081e138a2efc6c7096e01fc17f830106360cec14782b116f62dfc03082831dd90bf603f839907660e5417e85df0bda12dc03f83b3072a17fc30b81c70c1e17c433a8e3501ba0a5c64c4617872e0e5431686710cb61b1415d8cd1055e0b7430b46c5872a0a5c667828d1ea20b546688061084a0a8a316c2ff06360a3c30bc297199d183e3628bb08bff12dc03f8cd7038e17fc362898a8bff01fc51f45df87660e5430785df02ce057c2ff8ce50c5a32d22ffc4b700fe0e641cb83b3072a185c2ff81b88c2f0e640db45ff82be059c14b826117de185c33a82ff06020c6c19d828f056217fa5f7c20d02da34040ee8e59032632ea2efc3950766183c25b807f07320e5c1308bef039a06dc0dc85df0cee0bfc180831b06760a3c15882970bff083466e8cfd19ea077410982bb195e32fc3f683e703063a1a2efc20d03a218642ef85ff1a020774672816d042632ea680c20d196a05b41098ca882db109c0c1816c99330bfc180831b06760a3c1b28cf897df01fc5f78a3f0d892fbe1ca83b30c1e2ec625b807f1317138c2898f57096e01fc17f831b051e0ce414b8cf68c1f01fc2f6c1cf0c1d174614b8dd085fb12dc03f82610ba217b417e860f82ca18ca17ec60f05f918b60ee815085fb12dc03f867705fa0bfa307c261096e17b403f8f548bff0f9c77c45ed839e07340db81b9178a2ed40e881dd04262ebc5d8811507ce057c02484271d2117462e881c7039e2eca2e8c4b700fe09842e8815f02ca2ebc5d98bc502a2396408c81d1032606b45d886270c5a109c36085ff080e138a2e8c4b700fe02742f685ef0cde181c17f864b05fb0c6c14782971771051e03f839907660e54013800f00160bf45e38b0702ca051c5ef84bf038604ac300866f05fe0c6c14782971805051e03f8bc702ca3c745f78c2102ca06dc0dc81d103ba084c5e78bdb07ce01240c081471e5a04a217ec07f0732009c007826105fa347c5ca811302ca3c746d1898b1af206dc0dc81d103ba084c6a18d6707ce012402f81470c1e17424c5c165004e262a17ec3990766009c00782fd16762d5459d818511852d560c281c316b232640dc8b49041a084c0ac8e6d16a932660e481b703ba2da2236c061057601ca17ec399072e0ecc1ca800f00160bf423682bb0da734147a8829719fd11b603f829719fe0a3414782dd05aa0c6c6828061084a0a8c32e85d905fe12fc66c82d5037208341098cc90da60b7468242fd80fe009c007800d0016) (ReplayFast.packedGroup 6 0x131418242af81120c1a153c2691cc90a8e2c182a181de0d9a142c9c91d7226f2141c3d502650a061bc837d085e0aaa0c3c3790b060d8a0a3c057030d0516755851c81ff171c2a640e18b86153a06fc08d1d2901de0bf8b5280c7018c0e281c71611018e58781cf165101761d3817a809f0004139404d8aba0d42023c43108d501162188466800f1804094400388760ac2000c041007e009c007800d001609ac17783b3072e0e641eb83d304e20f340a38007062601fc03b8001172a39e472989af160e26ac5c58b55030a38ec30086090c0a173c2f885e90d56000c1c8838f09760bcc25e846d17020abc16e82d516fa0a14027804d0132037407080df06da03fc2b28280800738ec30185d30c1217a42f886010cde044c0c289ad135626c44d7807f04c211b45c082b1055e0d1416e82df06762df418183e5063e0c7418d869f0672108421185130132037407080df06da17042d4852f16d2058c2088283091e1734351805d01fd0006005800d001e009c003831300ee000461082ef06260ecc5e38165072e000c0948601052e300c1ca828d0cae0e64022839105ea12fc5ef82d5072e3d4460582a700c62f6c0bd8221043e0d6443340459836059400181290c020a5c601828f063619bc03f8303067601142718bde808b044c03f81c30cde189c7148261035e06b410681d102f62f6c213869f07ca0f9c6018bcf051e054c18d818b06061a3c19d82b11815000e03f818117b605ec1068213008a2f7a000c00b001a003c0138007062601dc1cb80011a3e000c0c18cc902f2062c0c98cb707ce057c024814505421842001c3b30da6109415d846d0bca17ac32b86af088a114c16a848b05d90006005800d001e009c003831300ee0e5c1d983950002000c6f682af052e0b746ed4045897e070c51981ae8007044c03f8313004e00341308061000605fc6b3817b02f2083410981931af2350c25f81c30092175c0d7400380c20c4c7058165022601fc013800b04c204a430086090cae19bc2e685e30bd2012c6ed828d051e0c6c16a806100de03741b2833b00060e441534001801600340078027000e0c4c03b83b3072a000414b8165004e061409486090bd2002c2368ac7158a378c6f38dcb051e0cac02280ed021501160058ac7158a378c6f38dcb051a0a3c170836506da0ca42bd855d0b5100060b280270766061409486050d5618242f485e30be218043378297072e003415782b100fe0c4c01380010132016406e80e101be0124023804503aa0de419d83b31ea20b7c55b8ab51baa17ec07f83450d0a0db42b2857b0b5213dc1918303072212f4140c451091e12343514001812e0164000806e80ef01fc1cc839707660e541308e0d1a3a307c5c981851812002c1408e3b0c0219bc306811300fe009c006826100ee350402485cd00be01846b28deb05620cec14e818b028a0e3c1f483031bb20c6c147429d801a05e203bc00b00ed0a060ab8d4100ef39640c581930d363592003c39907660e540038ca3194a30dc58f8ba918ce061471d86090bc617a403b8157188239640c581930d36312a03bcba908da322c7a88c8100960162003c39504c2001c5908b0916462bc40898185096e0bf458d8b1d1c76180430386050c06195c35886ab0ba60a8c03b848b05da0b54222829d162d01de1cb83b300ee0aec58b82b1068e0a02151c159161639640c581930d362c3214ec3b31ea22c541f2869f088210242704281930e26141d98f51162a0f9420885191622021605c810a80ef021422984d71209001e1cc839707660e541408007053a17fc1cb83b3072a01dc6178f5105fd01de0898165030a04a430086090c0a180c2f185e90d56174c1518c89190e19bc25b8261052e31ec146828f05c20c6c195832905ee000c1b280dd00ee110c201869e80070cec181800300b10d261b180d306d90bde64489f313ee0bbc17b85a90b560d242288565071b0d8c1b6836b81a60d621a4c9f313ee27d44f884b7071a1084211834908210bde64489f313ee27d44f884b70aa20bdc228838d0842104428b83498a2a1a8c31f80590216000c062834106050bde4f989f70aca0d8c1a4810a854705940c281290c0e1ac430485e90c0219bc25b82b1055e0cec1bc82970546000400180490606075418d828f18fa31fc1a282df06720bdc1b682fb81ba01ba17bc5130aca170427085a9039614bc63142a382ca061409486090543178c02c429d991a0abc14b82dd1905001e1308061000e329c61c84b702260a743008627054210a4626839318ba071404081af0b9a0834024817d0326310a150c29d0c0e1ac430086570c4e327c08984b7140a280c03082610d3e0f8c1f083e507ce320c14682d5054e0cec17b833d0b9a011c1b185650542138c62e42a1838a06b427085190a2e18d40ed429d82ca10147988c5c800f17b461d84b7186a0a74330865d0cae17742f585d9052e30b4147831b0d520aec212806104c2001c2fe83e718460a8422b80750aca3cfa150c183184a064c0bc4007800e04641818c270676138a14ec44505aa0a3417f428187320e5c1d9839517562e5c5d682a3174a18043038605174e1ac43558281052e2e7a140c60d080e0a34147831b06560a0416e8ba085030b543378657096e044c13084250d3e0a0419d82a7000a0c0a140c9b506c60d942b284510802)))) (q (q (ReplayFast.packedGroup 6 0x26a456182af00e20bec5148165000d0bee01e82fc800f0eec17d800685fb3b0c09a8b8f07660bf217dc65100c2097c08983bb0b9a04a403d86090bd20bec01f829915410bee17d80a48caf03bc052465186f60df4025804915663ae452444bd8cc217ec020865d055e19c41bc80ef05ee18b45688aef096e01c455086571d8e28a40bf8a5d05fa0c3c32886b115de1a1412b84bd0462159410984e5038a29c2342ca8700e2166c2d28aef0a8e14640e580fa8cbb01042fd83790cea01042fd80710ce20ed40c28ec70cb919de27d86a08cbb0abc03883791432287407783670aca160451582fd0cba0c3c25b8efa8ce30de4338867581de18b2338c033006a009c0978a188cc3010415185fa8cbb1464510865b81762852151c3790545195e1dd83b9076e28647618aa48ca710c40bd42fd8b36169478a82fc8c970f9c1f28635941a3ae450d42fd88f20bf22f6c5ed1521186608885bf0c2f094c72a8c7085fb2a5c55e8ae115960c3c2e940418082061c03842a586f216041b14187852e261a020c9f70bf601c44f78187054a27b40208a0707a60b4417cc37b06fa3cac145404186fa0dec75c89e3130e01240af8029058e27e408a806104be185c1da842505f2180432c89df07b6010417e42f98b9a0be434f444386f2160c221418793de061c4f682a58c3201c20c3c37d06f63ae44f1811500c2097c038861706f20b1c16589f906c6061c2c08a0714120ed421282bb096e0a92316c2cb06c917ee2fd89fe8c330a644c3461786f60df41f383e513c63ae44f7461186f60df41f383e50c1f28e475c8a8c8c1b0dec1be8a411d722aaa301c37b06fa293475c8ab88bf717ec56b85178b36169428b45ff86f60df41f383e50bfb290c75c8aac8bf701c44ff857d15320a644d140478afe011a2f7cecf092d17b614c899c8bbb021c0dc454f878e3d3a164c2c905010f865058eef0d750e461bc858105960d8a19dc4b707c238d218ec305073209ea17ec2cb04f50b1e1bd8379060e0c1400b83a11cd1026e755852080e32b940388a9d06f20bf41b3809b063a03bc500409b86f20bf41b380dd00e22a744eb8035058e2b041c882b706f61aec32a85f301de280418f809b159e01ec18342fd80e22a744eb8035058e2b041c883bf056e10942b2858115da0cec35d864f0d560bf422b433b862a0c3c19d8a008637153c4b44071858e2b041c8807106f2178c5678ae506360bc44eb82bb05960d8c1b28969045e153e757894c86372b942f18acf0bba2bb41c8843f0b36169418d83130a9e280218dc37905960c6c4b345e386f60de41838305001e0e6413c45dd95b615f42ecce990b9f14ec23c457d87ae137e01f82788723275c575839115ca15f41bc8443859e0d8a1c8caeb15da2b9426f85cf08860e4454245cf855e2b3c2ec8a9d061e0b1c5608283144e0f1401985cf0ba5176616885d787a609da2e9c2b904dd173e1e282af159e12dc1bc86510d621044272454f95b6145e05d854708f1110e0e5844289bf2bb426f8a010062153c56785170bde194471c8a9d0b570b440c3451780fe145c0188379013603742c183668a9f145c1bd837904d239941838a6f001e01ec0e386a7013a2a742f786511c71145e1bd8379062a0c4c54e8acf0d4e138e007830689bf0b1c56082b50572124c54e44bd84ae08ea25dc26f10fe3d3a211c37b06f20df415682ab003a0e9c18642c786f60de41638acf06fa108c159801d060d123e7aa865488470b1c56783a706090b1e4eb8ae5084628042208aeb091a296c0c1842704c20de4077848f0aca160457683bd06ca0ad41638457153a1ab418786530dad123e1bc8366891b0de41be846d80d210ec1594451810e111626381b888870a0c513442388462bac220c2c50501108e211831f08522a72203c2c7080d10a61608406863f00c403f826106220c7c36b442395ca03741bc836505862b92210c56506cd10462b282a086770abc567431b95d60c6c54e840706762b02203c37906fa0ab41558405801a0e5c13d431b86360adc560440386f60de4153440186f60de41be828905160e7c00a82b287c33af42724393898e13ca14fc079126d01c6572829f05962a74038831d14020abc567830f15da0bde1bc80ef0b020d9a14fc07105ee0f8454e839306f203bc1b2407185ee2b940388a9d053e0f867628e98853f0b2c572407180e22b04161837b06362592038c37906f625c44b9837d12de204414d829f12ca0f844ba8471059e2bac4eb86d7006a19542f585bb00e20f8e0878edc87c30dec1be896f06f225c414d82eb12c90bde1bd82f715ca0b2c54e83e104ae2554757897287c30e441c9c31d14010e4605d8ada863f39ec04d42f785ee0c7c0f684af06f60df44b1896b15d606840cf88e913ae253c48681830b7e383c1a2c07908ea398218fc31f158212bc575833b8576275a18fc37906fa0aac156831b072e003413d8a9c86370a044eb82bd15d50bde17b831a863b0c541888aed05aa2b3a18dc37d05d90c0e767849885ff155c7818e4e85ef07b41bd837d05ee23e447b88ef0b7611c424c86b70d661afc3188e5f0c923b2c47082050412219446a88fb0dce22da17bc2f715d6275c17ec37b06fa06145138b8f025e2a7400589a705160a5455842f7859e2b9217ac5bd04a10bce76d8644855f0dec1bc82ae85ab) (ReplayFast.packedGroup 6 0x76a4bac69906fd22ae04788aa92e700cc79c89e1025125c65c48dbb052a37424b7c5430839018e09180631646070c5ac456d9cde3a2c2b6496b80a605424b3cd9f16ce0a646c24965841210724b1c1c71849255667f8c2d038e333a4a7c0cf01ae08e24a1ccf1178a0ae4681493786b61612489c0d9044d243602b8e5883bf014c0ef49058892112c44d48fb857a2eba47cc0631675094e12989bf0a4123be4ac861912ed23a65c38b7916dd23565be8b9305262dda466c0d901a608e245bc05506560a3a455c2150371214e2d684d90a3907be42988d903de23920efc1df02a121fe5998ceb052a33da43cc87910c11b3e36486cf0c5e19240ed80f504a521e613f886490a707cc0fe88d09023233422388be8dcf0a5c14c8da88daf146470246d38aae39c204dc09b070d1b1e27d852089231a5c35c84908d8b1b1467482bb176d1b1615e82b717751b066e48ded0572308235fc86b112e113445546bb802a05e219dc3130675037e16a80de8d5f060c66d438980720e222b6c5af0ad917b604785ec89770f1c25d4675877619d232cc0330cb10e3e1e8838e8ba700d42e940e1848e0382356c07912851aa6065885287070dc41c14671830619c2353c03b1e991a6e12d86d68d1f0254020468d86f23872342c121023e08cc11d80d1044d19c602f842702d5198601e86568cbb020c05243338a1e0cca0ecc4fb03b1105e1d1839b082d192e02a828a8c6b0404078463387e60a32316c3151939184630881c503863212308cc53039e35ba307c60f1aee073c62d460f838a070c652460d83aa05640aa8a828bff3a5c70981508bdb041408184cb037117ae08e826507f615622ecc2f11925138e21d806906c20d7c158447f88fe0ec225ec2c300ce0d1c15844bb807612ea229c5990b421612220c5c10a89100670f80bc863b032417ec10f01cd06b625c81ac85f7073c0e38a10850b0dec1bc84e30639077614281dd07222b5a0eec28505f60772142c2fd050a10041eb83ff09be00a2142c28503b9100604a85d887cb21e448943df842608e2182c29305090bf614981dc850b0a5c4cb41dd83ba0b445c784bd05320a12168c37b06fa18d20eec3ff03ba114a142c37b06fa183a0eec4bd005a05941dd837b06fa0f940ee862d06260c4430182851d7228e41eb82a59e6a0a2a142ca8d155a0a9420382b505a20a145538ab3030a1964030842505f907761ef837b06f209a473282d5060e0c140ee8603001e005c1d081c5155e0c547348aad03a22a3451d81530d4e0a140c5819315661a6c52a43e587be12f4016816507760f9431943df80fe01f41ef862d09a207721f2c60d039e072430185cf08810f7e1bd837900f601fc186862c871f15fc23243898622174a04ec3e707ca027425e41dd86f60df4325409d87ca0f9c306809d0532184204ec09d07ca0f9c1c48441071e07240ee438f87ca0f9c2ff438987fe19441ef84bf013a0f941f383890c0614ec1eb84f1098e299c0e181dc871302740e781dd971e100204ec3e507ce0ffc2f5860d097a19441f283e70ce2180c1ef84bf147617ac1c4838f06f60de401585ed080219d430086090c4e17c40ee809d0c5a1984183409d80fe0c4c04e45ed8cba17b233ac165025519c61f2809507ce17643064661802e05420eec1d103ba299c03e81ac8cbb0f941f382990979194605d80288c97299c75c8a308c5b0dec1be8a3d1d722aa22ffc3ff08a517b65c786108bd73a641f383e507fe025422944bf86f60df414444bd86f60df44cd8eb91319114e003828488830dec1be8a791d7228d2142c37b06fa0a12211c15902ca2632200c37b06fa192a17dc293152d061e212869e82db045c1da8f2e80833b1c014c9b5000f001c22080710052061c00340298082001c03880291446101c2008a18805301c417d80070852108c15783b5091a0de42008a530c222a5408b805f030609840b685e505860d944cb80dd005201ba211c48d14b201c421482af08463b0c5744423884e045c1da8a9904b617fc566830f096e3a1436b440185260a64200899a85f701c421180068083001c038804105f6108e2008ab3052e26a217dc00700e20bec0c3c401030e27ba17dc5eb084e001c2468041097a00cc03883bb06f20df42298423055a0aac00a839f072e39a425f86510cb20bec0ac85ed1c7912fe15e827700660eec0898a8d0c222a5412e816d0c020bec4cb416d884e38a434f816d097e12dc1068a6508a22a922f6c05f0d5238a40b5818b1cb22632229c007008217ac15a8427091a12f40198071077617b4229862d0ca33d24304462d80660eec20686588bdb00cc7a545eb800e12344f2848d0bd62964161837906c917ae24680ef14b112f60c2817f14b9010622080078c5a17ec0208661097a001c2f682bb084a018412f867100e20ed417e85eb0cb2056417d8113076a0abc1bd837906fa267c4d8898d096e3ae44cd80ef07ca0d9c2b28e428bd717ec02085eb06f2262433a85eb02322862316c5fb05ee010217ec3790c1218142f482fc8bdb01c41bc80ef0c5a17b22f5cec700810bf6355807508ae03742104119853201c2003c007006a00cc5508b8f1451001e4d486511586018412f8071000e193432a85eb0c160bec514803d0232029406e8075171e0ae4550411980f6021c2e6811914e10bee1dd8e46800f)) (q (ReplayFast.packedGroup 6 0x104e20985a8972b15741ac46b581b21ad25c9c39f08cd2e462e385030a892e2e23883e2832301e40c8447f89ce13a423f4b85849214142d44b81824a1124672400380d2000a597c057165d2d3628185468f3f1e7c0e781c518a12cb66a78d51052e2d324d6cbc1038a2f722c4cb2d135a162259bc0bb12a92cbe1fd828c965b2cdc5968293165d278e10d8ef68f3f30ac0e38ccc89b3136440e883d09b61e7a26cc4cd103613643cb44cd89ae278a264c4cd099216a2283c5070b52133419a4b7f861e341a5bec3f102a1221e44382108983130c26085a896f314e473e4b77879a3a9a1ecc3d909e52dbe2af822696db16c426e85550dbf1b7c1bf4a8180f23ad253fca8114fe042a30bc5bd0222185a5b4c50109fe0ec22d9c2070b652d9e15482e296ab17042c245918b2212625a9cb97038e2eca4b1c96319712d1e273844082b3075450f815915b10f8615e83e096030a2452083f787ee16a255ace8901e129be5378d8e956704740cc492b925607aa506c4091cad18962da8ab2832311d44a086250321263605780bc89db0f44276846492bf2cc46e3466d874a28322acc395073e119220ac5b51569104e20a84130ab118963368624868b0d1473a41dd83ba01c2331c5bd0cc6094230ecf23024d0f8e2dd83e2893f127c30e4951878e2c024a5c5b512bd1b7623a86dc8ceb00b433a4659878219620c4c55d0311251e287898c921b0fec486447b890e11ec0d148839106252c4a38950929707d4100894a928f07e44a34ae585c218ca24ec49d15c92d160c28cba967f2cfc0c2818319792cfe5e98181176d2ce6411882b05e22062562cd1b158a30722dfc5bf11212cc66fd831119492c763fb86190fa1186e30d8b1c959f2b3c5924b2b958e2c2a2f7c5bb0bde26ba1fac3f502990fae1f583cf08312c8621284271a952b3e65d818317692b1e5658ac716422b3a441c899111207dc4414b27965633945938b3896572cac5938155168d2cae5b381571a592c9e0b0815b19692c966728bed02fe3532563c185158d2c8e5c38b4102b22cca590c183161d2b2e5908aca958f055c563461b8c36330c0c18bbe9643060c0c28b26963b357c60a817f1a212c2e5858d3f1a36055c5c84b0b96162ce40ac8b46961705945854b1b859e119a581caf705322f82420c111021e210257dcafb05262c0a58cc299052a376230ec2cd0c392c5e46f861911e52c465e18157179918761e9848280a3014430e4b0f9786057c5d74aeb987a055c5754b0d87863472585ccb502be346a584cc6118d60c3c6324b07840207e44684b05960a2bd459b8b2502ba2caa57acaf502c605545a24af595ea2d92582cb0502ce056c0b08cb2960b2c14655815f19c52c160b281571a552c061df83b91a352bf61dd83c1078e371257ac159167d2bce579831506223652579cd87062635fa578cd2d03023482576caed16262c641878b2295db2bb418a831117092bb65bb831316d9139625b84e495d730f40af8d1d1b6e30da572c3eb0792106256dcb6119be055c6944ad7867202c419a496d881e10344b64acf959e057c0b28ca8959f331c0ab8d2295972bd40c08af2958f06045e44ac582fe358a03bcb0500ee2ce230dc1810c352b0e6dd8e05061e37c2560c4270306017c5eb8072957b07dc30c42fd821e0bf2179c5bd05e63ba255bc0bd018602c419c48cb8b76232a183c08d060d232e22588ca956b0e1420483029567102424c4ab199260c3c6394495935e3b3c24a4aaf852a2ffa553c5bb11952a7672a8e7492e705fc4b9420f852a2fca035c10100d6387a0ecc1d901f2083a542c4d71e152a0e08883868acf1b0c2b34a718b6e13e404d4a6f96d20a546c34a6789f607dc12942fd818e0bf252ec2930c21296e6cf8beb057a360a52ac4090c1d293627885849493131c0db495f8b6e16e44af42538b72094a520c3f3051128fe1ca8397091128f600580a48647023c10a81b281fb13e413f80fd064510d621a81789217069c4854a3b80ca042a51ac3590d2a0bbc74d4015802a0a32369c3710da63aa2519c43502ed24b6224844b1259289e13f8a27070d28c61f58418944f3bd436e4a0d80320a324dfc1fd0c311b3608686cd137e281a505c3a1074e1222352c3770d52155c34486a4890710ac233447f890611fa503c5ad09ae147217fc5bd05fd28162048a02865f09a4132832e8eb71d643ad83b08ea71d443a983b0940707dc3634a01815e081c06049f7838e334a2c4ccfb052a33ba291c409081e21aa28fc5230b12147a4fac5b106fd27ce0fc86c693e3034c07841458b6e136c0a2431d821e0c7217ec2fd0701272608789c8863b0e04349806d0bea0c724f2cef50d59199e74a835885b71aa433386ac815301e405482da8bf315a42fc80e493c7137407d49d789ba329a16dc27f09fa0b6a0a2c14506fd06261af818893ab084c0bb49c99d620e024dec0b303d525563078611052e018a47cc0a906410bfe12082fe8c1f183c4aa89bd1a390bf672e82fc80c7018c47c49bd838e073c66a4669845606e216dc66905b526d614d8dae935f16ec1bf49558c1e30da308c61112a903f607e82da91d3301c47449ad85320a5c673426f807609ba248c5bb09220e1a4d5cd7d17da2f8415b8be4934f036406a830a931b02cc0f4498b807604aa4c2cb911b8a0a546eb41db8c5e) (q (ReplayFast.packedGroup 6 0x48e3cf8122885710ac21685a88977326c61981c518ad128e2e0854c891f170427944138b4616642a643e795fa254467883b519dd0f6627384e907610efe68785191a250d1e36b8e02866316041ec404f809e09d212dc0b10a060cdc19841ad83f224420b5c0af12d5050e28789bc8247048c679407d811a0d0c183807d064e0e9c0a1415985ba192a0a1c4bd0215050616e8b2e827f1324185413b856a3c5a075c34701d60d92049c4b1083902267a882dd04f60206005800d1e520a3203ec343061501be28285b2807b1704251841280770e5c1d384f2806b273c01e8add0102295c02f8035143e061401d803300fa18242f4806e80fb00d450f803d15ba075408381030492091403e865915be05540ac8f4514fd020601e8add006a287c0c280330782020401d8247049609147998abb0466018415d85651c9100d601a8b8f012501f603e8e3a8103091c1258427084a295c7998aba80fb091c124862a806b00d456e803d95aa160c4dd403b81ba276201ac03515be00ec787858115a900ee01a8adf048e00ec081824501e21604119403b806a2b7c7888ad4806b091c1258035061e0c5456489fb15aa292c0448a69007a01f450f803b0102295c7998abb139e0adc0308e3b030a2912040c07d143e00ec01a831513f62b541878ac90112292c534803d09720efc12d81d5022a109c0c0812d0c0238a4313869f010206b4002816b0276092442c408183aa04fc33889ce80fb00d41878ac9062a05044fd403d838a198450f4035877e096c12382490496020452b8f33157610944e780350d36018432686550be600f44fd807d038e3d1c534407d884a075403e8a6914963c84564407d8c4e045425c807d0d3e17340a181ac807b182c0ea8115091e287c01e8ae314d212e434f83e71c462b62247c247049238ec0e286288103123c25d80811591123e4fd89cf0d36123c3178a68891f071c03e8039091d12ee25d82bd139d12ee25d8a1f028302243308ad4810318bc53484b90102050434d89ce8283109c1df825b03aa04543268e290d3e273c02f8671028200d42e6462f884e0efc135825b03aa04545718a4b136627ec564803500be1a6c03f84b70c9a1734714869f028219c225dc2470492060425d862b839e07144fd86299de629a230ec37b12890d0626581ba85b301b412a40f78536155c06586a906821a2c07b866b05b117f625b807f145d17ee04180a5016e3b022f3c215037516462da86430c8a1b2c35c85910a410c661c383190cf21a4a2eac29b06830e1c33e834088c70e541d084f288af05340a5839f0d7510a651d8174850331a41888d8484ef2bcc584425f8fa21f3c012422387560e74235412382461e7c6b581c318f1076e1dc8b0c835f25b444c8409112d06ae225844d12f904f61d4839b08c504a608f8ab2824f2cfc6a98cf102fe2fe2049c129142e09240d781db138a2a3c01981ab13d6049c5318f3b039e024c45d412783aa09240e18127027a22ea0d5c129142e27140198a8f03b606bc0ea824704923bcc5318127027a22ec0e281bd154629d44d28858827b04540d581a7027204f439a861c824f092412588af034e22c2049c129142e28b4124824701262a4c1308129142e07544d98033151e01fc08a824b024e18042e6813d10a906be0d781d5048e092c45981db83b627120d7c2470492233c0ed89b3035e298a0edc129142e06144cc8a37153d06be1248247119e04a450b890f038a2a8c4e28629030a2a7a094c24b048a068c22a8131025e2a6c1ca899500160ba414b828d1515044e05782490225045e05782490a1e044e2d481eb044617b207ac4750151026e2db840f03f204e4363809b0d9203d40ed407b884e115a023c11700be1732004c04700122e3c5114051822a014201bc37b06fa2e6a004c9a300122afc2148036801301ec57483c513a60024429815714860fc40898037806e2a62089c3cd0cbd0026030825f035e00cc0048113025200dc3008609153217342f4862f13fe001c1e68073056a09da03dc07b035f0dec1be8049009617f203dc9d306fa01ec15a81af157e0aec57384af05d906be15a828115ce0af42148a9880f7274c0d78abf091a296402f803715320f5c16a8acd04c2175403d862f0102179c4ff41af93a6097c03080371532175431781ae8bcf29b401f8451098e029411684f28bab00cc00481130baa179c03941af87ae137c4ff40098012011e54c89a3006f0dec1be8299052a01c45cd8aac801300241eb89d3030a05fc5738a59059a011a004c00914b205fc4e9400995d2123455f85fb13a606140308ae70862073c01b862f091a2afc12f8689078a044c1bd837d174218040958ba514863ae43688aad035e18ac004804b13452e960ab89a29743123455f825f0c4e17340d786d1148601244d141af841a084c0d78a6c8bf72ba42fd807117420f2421889ff091a2afc1e284ab173e119c2b289d3059a2a645d281c514da084c2ee83a108312e9627282af1599139618785d31a6613925d0cae7030a274a2fdc3ff0bf52e7e1e484ab08c918be03f807d0c5d214e038816513451a2625c84b70c5f29b42018acc860312dc18041d983e6069c27d855503b21b2442941d98c5e18e40ec467f8d1219fa242c24b090a16a25cec10f1dad2e6e1f782888d9b07dc3664b998812146a5cbc3d704e5) (ReplayFast.packedGroup 6 0x1b5c11f80e304ca09a434584470fde1fdc3fc86610fe61ba408885570fe20e0c27bcde50d2219dc3d344478d160bf419786d7088e03dc414882b0222232c3a740f781ee08fc07187cf0d49111e2c78471106620ac08880cb0ba90cbe36b823f01c62004404880b100a0dc437485570eee0dfc27d86990d4611cc3b88abd0d150bf613282690cb2168c4d140e381c60cbc3e540e385fa19e413382690d6a038c1b1844681c708b4071432f906a0bf441c881b135e1a44343861f0dae038c3c0837104ca099c1348671107a062441685570dc21a8441284f7065d19c641a86790ffa0bf441c89af0d2e1ae430f86d70ce10bf613280e304d20bf4416826706d6167c4d142fd906a19e43fe82e9101a06840c78c710d221994356898a81c719e43fe881b05fa0d9441680e305d2265440640e38e120bf441680c90eb620d440d86d701c6025c07d42fd84ce09a435a87cb0eb620d417e87088eb71c2433c87fd075a0e6c1d483a300da1d6a3c6c26704d20d641a483508cf320d41b889a50d220bac36b88390c3e1e0433c86a109ee099413489a28cf320d43c68679105a155c3e58553045620f23c0c23d04861a2c3c049a5906a0bac36b837e8cf3269433c8708934b20d4026883d04d2099c35a87cb0aaa08fc17588390c3e1b5c1b882651d521a4435084f713472b5c32f4447875a0e6c27587fd1072206c1318269107a04f422389999bee37041878e0a932b098c133829b04da36ba4c5c19f0f0125f613282670b420b8a4b6c22d0f8d2546117818e928b16dc75449438d161bca1c0c26504d213e41c04941984a311c0e28c4e9267351c0e28d60922307f476547d784ce09a435084cf0aa61f5a487c1f70f0d10562398414919f11d451348b1881e395c4f987b29007067c3be47e784021f960d0818e8f9f099413484f909f61f3a3d4c37506e6207a3bbc26504d21ea46f28802870313ec1c0476584ca09a43b28de50eed1f8e13282690e46379438b46c984ca09a427c84fb0d911f8640f8de50f59159e2b386928fbb09941338efe8fb708f4121868b0ef91f5e41486b50f8d1f562388473101219ac3be47d18b7611c435186991d511ee660282bd095e377a3c6ceaf031d1db60648eb28e7f0814126868b1a6207922e9c3c70ba51cb608285a88df306145f346bb878e262a354c68b0ee90ae61318267057236f232fc39b04c60e8c132865f11d11a2601180130cad19f62c084f28573305c15c8de28cc311cc238876f0cd61faa30fc47308e2203433587808bf3167c2ca85488bb72a7454145b187360ea458d443f84c609a41c2cc3f1b7a326c1888df2865f2b5c19743818f6a3794413425f831e1a2c0d0825f0efe1e04238841484bf0e0434886650dba09fc1c2825f081a1024396438584ca09a441c88231bca1ecc04d872a84bf11d41f1418f831e1be41c287e70d161db400f83a904c6099c13481790e7e097c3ee86b5009a1ee43eb87d102d209b40368bd284bf1a2c3b6843f0faa01e423a87e1031e1be408783710486008c00d801f0026099413480c907021a4433286dd0d5a176c13f825f014e1f6c17583350fc6140c344443f8fc2063c37c810f0d161db417482e70fc61f4423988ca831f1f84345876d031e1f5417482e70fc61f44239873f089617ba0c7c3850fce16c4345876d00f211d413383850fce06243ee87e10046006c00f801305b6097c17588b30fc610fc2dd873f02d2187c0c745b1845a1ee2026c35b009915ae133826917290e161c286f90ad619842d8835d0bf116c62b585b10faa0ba43f182e7088e1f422d8c56b0b621f8c224873e8b631f74345876d05d616c43e846618cc215aa2d8c9e50b61198621f88b08bf31aec3e8456b8ad61f822d8c9f50fc115ae2d8856b1d1a0dfa1c2c3850fc115ae13382690aaa19821c2c3850bf215ac3f285ad0d521a2c3b6824304ce09a41b8810f070e1a4434c86a3099e19822fcc68b0eda11cc23a87e305ca1f522b5c7e1021e16c413382690fae15ac35a87b9018e15542fc878c8ad71f5c3f082690fba0cfc12d87da867f043c2d8833f0cfa0e1a1c2c565070a1246257813c870b12441c282e90fc512463f0810f0b621f44345876d04ce09a43ea83870d221a4c33285f50d861ab44a087dd0d6a1ee476c82bb0ad50e163f0810f0b621f4406e85650d161db4131826504ce09a42398447070a124434986c30ad61ee435a83691ba60a4c6e0471b881a1262345c19b0e7e0e6c13183a304ca067c38d8db308321a2c2c448b384c6099c1b082d29163098c13382d30db21f4244cc899045e1c2244cc3ad004608bc37a86691921214e587816516211f3e3d88de510411e9605284f3012e275a24bc43f092d1e7e20583e28e6b16dc1bf430386060dfa380c6b90c491b5e36b88350b7620e236bc5b50b6e20ca364c6f51bca1c02362c9ad18350136133826900991aee226873e8d53099413484fb09f21e946f287da8d1704943c645f9812e13742fc4689882a1f9233cc35d0c5d19c622384968cd7121c32c46618f72154c35a87dc8cb3099413382e28c8709b4131826704fe26d440f462f81a624ca315cb71052e369a314c7ab1bca204a313cdb5092637da300cc9f1aea071c70545cd888e2a9a2d9c6c51285139e10281e4813713ec04d442d818e01b45ce42c180ce0aca044c2c10111))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc41986d7027a032406387c901c605141bf86950cf609b418b414589ae08b441d413d81ee20cc07b80c70f921c1c13482670d6a20ac18e875681ef0ad4063826704d2051409e83650d6a03dc0be413d827a031c102844b045a1cea102c13d056a0bb406382050bde25b2102c66b01c61f54239849508161c4a0bec26504ce09a435a87c70bde11bc23882e30f7904f606482b501c60eb41cd826304ce13ac09e817d09ae054a0bec145056a031c13382690f9a1ad41b14145856a0e6c1d4846704c6099c36c40f788961cea079c26504d21f046f287a081cb07f40a240cb84c609a44cc40c98e92038c07285b9019620741348267018e1efc35a8815019208b437f40c981920b62072c0cb103a031c3df822b031d032e06387bf0aca09a413386b5056a0d8c1d6839b0aca13ac26c80ca818f03dc1d6839b09d6039407185ad018e05f426c8817056a098c10280f309223722079c26304ce03ca102c2b50aaa099c0ec8ea104ce12446f641d9856e159c4fa40cb856a0e6c1d4826304ce032a0bec0c701ee039407184d7075a0e6c27582b504c6099c24881538d8203ce7508db105762fea065cde71b860adc2358e0a818f032c06380e301ca1c1437f84d70b5a15540a98a850ad203cc4434153818e038c07287050dfe0b5c34586f302d21bba065c1530c5e032c10887f68197054c31780e501c605f410280cb0f5607643cb420581c60bf4072417d81ca0eb41cd80f709d60834071801f07521fbc26b82d70d1605f43b78d6102d21d020a9c26704d203dc0a9836306d6038c07287ef0fee0b5c0c78023047e02bc1028e36847f054c07180e50f4e07643c7415381c603942d68555047e0d74065837505b6205c3d5837102a50dd61ae80e301ca084417ec55509ae16b436f42d78aaa0444542421181ca038c06587b103b21e720e8c3830cfe1b820a9c2e7100225d432386a308ea10b43ba40cb81c603942d68555047e09941348de50f52032c16d881705ce20044ba86a308ea0c0c3ba40cb84ca09a46f287a901c603942d68555075a0e6c07b84eb047e099c26b80cb10421f3c41486e105e218fc6f08dcd0d460b5c3ea880905ca20ca065c0e501c6135c13282691bca07442d6855502a6207c065874b150a15a408886d50d1618e448b876482a71ea407280e30dd213e426b85ad0aaa2a142b481110daa1a2c26782e70ef211d440240e581ee099413481531bca209c071881d01ca20bc374883681cb03dc063870b04ca09a40a98de5104e0dd407280e3070208fc1088837101e16dc1bf86910d3a1a8432484750f0a0bf4345415381ee1ed4063870b01ca038c1c0823f02a620dc1b885b70422203c1bf86910d3a1a843248475085a1e12108c0f7018e1c2c133826912fa0daa0a9c0f7106e03dc41780cb0f6a031c38580e501c61cd4348869d0c7208440a98649085b1a2c11ac1f71d95054e3c281690eb9039613382690aa2155c1b5882e818f0eb41cd80f709d6038c00d8263074609a40638235103a20dc2db810f070e1a4c2fa842d0d161e1421f87b502a6039404a8c3d02721cba21fc23501ee038c40e8837021e16dc1c386930bea09941348de5018e0eb41cd84eb01ca025419c843e885b038c07b8235106e043c2db83870d3a192417ececb04021cba11ac0e30b5a155407b820d075a008c11a82db09b206e43cb856903b21b6c3d586cb0a3a07f439f818e846b0eb41cd80f709d6155407185ad09ae15a436a86391e121b6c36580dd041a0bf411a824d0d1610b4131826904ee069469881e5187a0cbc0e981ff0e2d10b6126868b0736098c009826903da147428f8bf515da04d469884fb07fe2bac3f1441784021ca217ec0dd0046004c0524255814a37e207bc42d01c603dc026856b018a111c290841705fa1b5c1cd83a904c6099c6d9846704aa066c69884970b1e01b42d9825710a62bd22c7c7f70fd61dbc3fc84750f3d125e07183ad07360ea41d187530eae1d142058b8a84ab0eb41cd83a90746063c10082551d5e125c58e4521875a0e6c1d483a30342063c2dc8520885b111c07b804d085a038a290c2551d5e1fdc24bc06d0ea510b638e87290b6e10b4387444781ee09a434680e30e0a1bac2db86c906fe1a5434b86cb0d72111c383840f0fce1482223c6c90816148472b820112850cbe3b0878702721c5216dc0e304ca09a422340f781ee0b6c197882885b703dc16d832f9d5e1f9216dc32f01ee1fdc174880905b6200a197c2eb01ed097e087825e86073abc34540f781c6099413486d701ee2064419882b0dd2208c6f287b306fe1a5434b86cb0d722af4345877f11621caa07bc0f70dae0c0c414832f05ce2012197c32f1cbe11c42ed868b0ef201e4770874e865f11c434886b31d521c0c24b88b2860708fc2ab830306e61b5c3ea80e30f9e0cba1c1c2f111f10c0e07182e7060611c423988010ee21ba43458abd0eed0c0e36b80e304ca09a41818383088f13e427d86288707155c1b9823f0d421b4c34886ff15062542181c6d70aae0dcc11f80e30dd20dfc34886a109f60c0c20587e2865f1c042c940f785fa0cbc223838301ee11c423a877e81ef1b5c07b8829105626bc34b86b91da61d3a27bc26504d213e427d87e0888f0ddc36b823f01c6099413487ef0fee1fe433087f30dd2155c3f884f7135d0e0e17e832f06ee) (ReplayFast.packedGroup 6 0x16ec754413d81fa0374072801b09160eb4011839b0752004c2b284491cde11943d2881681fb039407e801b08920e6c1d4848b01f21194065813d028a1f5433141458736004c07281350036032c036818f04122e04394413d803603f42d7837e81fb03e41cd8013026a006c24580cb00da0e8c41b86190d16063c10484191a622c1439740f9819603e407e86f30d16186438240fd81f2032c1338189045e063c30c822d00da0eb401181b9192209a412d87a900361f543be882110521f1c3d8868b09fa0bfa07cc0e50036032c13380f9031e16f430c82510c8218e43828189045a20a431e87c681f3039400f83a9031605e4065806d0a260eb40118209113208bc11586690dee05a40d38d4481cb0eb41cd83a9074603943a940e7852e35ea072c01b091601b41cd83a300263abc345818f083204d4698870f04122c12071c12314ba183a054c0cb04c60994537830f01c5006e00d80a901ce1f94174819f01f203f409c80e481fb3abc3be40e59d5e1df4065806d04d2202454086230c623c1412d8820803702a400d80e707460544036839b083203940c782091b662c1207cceaf0f6102a6073872b0e2e067c38982e90e3e11d4036826904b602a439140f796ba0a4c5b240f3852a0a646c640e780da01bc07380e50cbe03cc036806f1a6211f42e38505040e324412483ad00463a642d48217037103ce0118013014a01b410380e300de34c423e8505192202bc073813704ca092406583ad0046006c13180130dc606e40798a6f01ee0c3c53b810a81ef032c30c881681e701b41d6839b0a6e077407084f281cf1a2c69840e59d5e20ca071c0cb04c609941348d891afe0a545af40cb81c6032c39481fb0f39038e75780cb80da36cc3458d3100de09a412d839b0fca0e8c20c81ed003e0ea41318b050e261c8c390871701ea1c7c0bc870f0cb20b9c241871d04da049a064cacb00ed031e14c8d5480db01b406380e307360ea4132826704d2039406487bb0fee1bf435a894506ca1a7406586491bca02c43d383350b2e03cc23381a1046a063a064c0e50192038c17586d710661f54204849901c61f3c40b86b70d96146c26d879c8193197c06480e70456099413483391bca038c2db818f15061a743248ecb03fa243a079c0c90abe0eb41cd8a4c81cf0b9c06380e30f8e1bdc3de89450d2a1a4434086cb0cca097c07382eb0f91039e06387c701c616dc2388a0501fa03ca072c0c9018e038c116822f0f121f1c4df818e819709a419c8def00da1fbc70b80e68193039441b80c901c6135c2d680e501960ddc063826704d21f1c3ed87cf0d6a20a42a985690db61b5436587d7140e11d43be84170d15039618180e30192039439a86930d861a5436580f70b6e03e409e8a0681f303e407180e50e6a1a4c36186950d9603dc2db83ad073613ac09e851b1a621c540b3815d169104f62c6856881f3038c06480e50e6a1a7432486950d9603dc063826704d224440c780f9027a1e8435a87ad1de208a437a413d89f607cc50340f981c61cd434e86491222063c1d6802304ce09a407c86b503721cfa07cc0e30192039439a86930d861a5436580f70b6e15a42c68553140e07fc39240f781c6032426b80e580da1ffc17580e30e6a1a5c35c80cb107611c431240cb8192038c06584d701ee203a065c06d018e038c1338269019603943fb87c70fb61f3c41b82e50d6a16b441988290faa10241b985531c55039606580e501ef01b417387fe81cb038c2db80cb0cd6099c13487350d2a1a5c36586b901ca039c17280f70d6a13dc5cc882a81ef031c07187c9141a1da2073c06d018e099c13487bb0d6a1fca072c0e30e6a1a4c36185b70aa615a2065c0c9018e038c1338269101e1ef440486b50e6a201434a86910d021b2c34380cb0eee13e4178832101f23ab2065c4fb140e07e438f40c980da1fbc06482e710010326064881d04d2099c06387bf0d6a20542a9837301c616b416d88170e6a1a4434e86490d4211d43ba868b12221e5a064c23d04861aa2036c06d01920eb41cd826304ce09a427880cb01ca36b46d883130d1231ba072c0c901ee01b41cd83ad09e2099c13487b904c6099c18784af02a5032e131826704d236bc6ee830f1bcd01b6063826704d2032c35a87c701ca09a413386b5018e1a3437b810f0ad6031407185b706fe1a4c2fa826904ce1ad437b873b00da039a072c0e3018e09a413380cb0d6a032415a83ad07360994275878d0f9a167c26b8ad70571032e07b82e9056a031c09e80cb0f7a20140be80e30b6e03241d6839b04c60394275880f09ae154c0ec8dc281cb031c3de80c901c60eb4011839b04c6004c13484f10f26136c11682548197038c06480c705361f0c0a287ad040a032c381821109ee08ac072421181c613dc07b80c9105e1b343f240cb818e1f0c06482b5075a0e6c1d4874f045a13ac417846b089a032a102c0c70f860ad40be4145853605120bec17d06c90396072818e828b09941348de5018e1f0c15a8205045a0d8c0a24205856a0d940a2c0c904c6099419c826d0c863692072c0e50f3104f6414829b101103de15a80c701c60994133826901ee1f2435a882b06e61b5c4198145167237943d9824109f60dfc348813d067a1a8423787dc827b032407b826904ce031c3e486b504da04f415a82631b5e05f61168362828b)) (q (ReplayFast.packedGroup 6 0x14dc1b3802901ba07240df89b9143a284401884c709e6272c0da83d71452084c50c8a0f0622060c1f0437f86fe28ac0e689de86ff07240e58a08822b07b42d28109026e07a408a80090b360de4157838106ea0dfc2a38037148e0e0c0e58ad314e62ae45528261010e3bcc1f483c701de0a8c0db821306ce0d9457784b514be159415a84270302390a1c1c38106ea00241578a1d1456284450c8ef3061e083410982a31372283c30a8a2886ff11e41bf838185ee00221bfcae103962882017c37f007200bc4c3437f93da00ac4cb407b830201ea1b9c37b06fa0dca1bbc1cb14210dd60e081bd14550dce1f7829086e3268414a8a9686bb28840e489fc86a70a4c4cb42d185a226241a2c29514310c0e1bc837b05f60a9c18189f8865f0a4c53c426f87863afc13743218a6e11e218ec9dd038a2702099c133079e1a3a18bca210cb6277a186ca6b03862882181cad3039e287217dc2fb1412277c0e289e685f70bec53981c314550bfe1d3839908cd0bf61868a9485eb12dc25c8a9508062992178c27504e6002c72242238c1a088a172c1cd0bf90b6e23985cc85b302bc0f542d78aba24da15cc1831a3d006600c870c853f0d744f84281879613ca134c0550215099e034843b02f1045e0828116824b16e409281f709f61b3a132c5a30b32151a131c3f10831097e1f983f68027004c1ec425580262da2127c01308fd08fe009840080d7004c03540a18026028211ac013183107960098476834f004c735418f8026387a012c013004905a600983b080472d4c5e3401983ca063c008818b0e6607c40d381a30e7a006411886ed004604343a6824f02d2191a0d3c1e5031e1ccc0f88235075e04841ce811d04ae08fc69281a7038a1ce46978243845613ca120c4b1047b0e741204235802204e40f2c18f0242047439b81e5031e1ccc008818b03da095c10381a30e7a1d6400c85b904621bb412880230c8e1d340b4c5f702d21d1a0c7c23d046a063a11fc0110236047409c81f1195508f608f812104ae00440c581a3003208c411d8b6f020a157c123839d074a08f42528e67083508d6008818b046a095c7a1423582360e7408e83a509522c120c7c11b023a2c9c11f811f031e08d40ad8baf030632a2120c3a5083108fe08d811d023e2c9c0c0823f02ae0584578423f823a047c5a58155167908f6008818b04ae068c08d811d023e2b1c2578b0a846b046c08f8ace84470754512815d1425040e081872c8423023c2f341db878e076a102c0ad018107f627f8b4681bf131406f4169821a107a092c5b91405006609280190236047408f82eb044612c459541258ea20684757873c803300441178019024a05a439e8eaf0ea10496116822f0f6e3abc3e24019845a08bc00882e9040a07f400c873d068a1d0a00cc22f045a0ba410281fd0022046c08e811f024a32a409c801883fb00443e287df100e07ec14f86211cbe18ec32081fd049e161c2c5401985d208bc0908019023604741d2811f1d5e1e8c3e9814305221f6413f8cbe840b00443cd878b068a1e420fec121023a094473a81ed046a1c9a008c01103fa08140cd87de840b00440cf8205002205f40fe88070242047441884710e4e084433181ed046b07d40f287ae842307f4393811b073a04741d2811f08322b1a102c75103fb07f4008812908de066c0cf82050eaa1cf42dd8e750c8a1ae438d42059d5e07f40088129023a047c0cd819f02fa048408d839d07560e943368419158e2c14585838f093e23a459b878a83fb00440cd8eaf0e3107660ad8cb083a72dbc11841d197b206045e1418f8236047c06441898242047408f8101125505f62438128812f13f40e840118ef6025c0088e9f0ed5025e008876b02221dea008c121023a004427387628023095c38880110ece1cc43af81a70242046c0f881251995004611587830ebe08a437883af00420e74008877309e6029404b84dd04ae048462f811d188a07943b181d318d5008e06c802282a70e741d784f2828b12040cc403d802600f209ec5b70d8d03f60af8165196103e60c981a281cb149c29985a88197168c2cc8544815314041fe406d8c4e303415d8ddc80a3057c61e404d87d20142011c121023e1584113401f86b20d4c2ae836c8037228430c888a8027006c009879c8037004c00d848b019601b41cd83a308323abc345818f1a6208240378715065e1034695401381fa1a2c02686970d72039400d802300262074372877480270eb41cd802309e60ea400d848b01ca119407e801f0d1605e407c8013026a098c054812681fb013434e86490036032c17a40f9809a1a74324801b019601b410482f5031d008e026869d0c920e6c00980e5026a006c24580cb00da008c00f83a904c609a407c80dd1dd20294345818f02f2082407e809704ee30a46328c49071e060414040fd80da0eb4011801b009a1a7432480f91dd2063c3348c9104561a54318826904b6032c40987bf12161eaa026c06d04d2096c00d848b00460e6c1d4801301fa03740a2813d08ce119402688211052029440b80970b62176209ec65f00da09a412d80fd028a208409e80dd0736004c07281350036008c0528153102e025c0be844b0fee013441482f1186206145d1417d819601b4131826504d231a46418c9718ee150c29d8293061e2cc20a2c1450035054e00d8837028b) (q (ReplayFast.packedGroup 6 0x6fc1e2812b0c0e1ac4030841109c1018617a84b7052a2aa2020c04d007205b404a83210232001c4e34039800a07b474c4017800a07b40848041002e26244ef803900e200dc5238345143500e600b83ff012a001c4dc4005802e001401c804d00c228640e4807103ba286c14b898880c3005c0028989009a01d401c4005809a00e4030800500eb11e42a18118800b013401c800503921942002c04d007201840c38009010e001416589c6800b002400282cb1541001615a802d000238ec0c286090be217a403d80dd00ea001404c407b80120b2c15a800906f210840008e3b0c0a1aac1e0807b031a294c212848d1521021e004837906c60d942b280dd13b608bc043809d138e0614550409d805a00040e4828500e20eec33a86090be202740c289dd0676273204ec00115a238d45774087800201fe45e8619118d01860008009130600cc0308997080e267403f89a91c7606142ef407f8b560022030c087130600e4000800900c201fc32a860b1c761aec2a789a902fe263c21882570b062e7c0388423095e03e2043c04d007202ec4c3407f8012174c34d899d059226a2030c315062226c416a899e809b2684004837b06fa0134038829705322aac54b82cb05120e5417c404d810e00241be82cb1e2d00e608480390083025405e4039932627a40828037148e29e414a8a76802f04cc00b8e98805f26c44cf830f132d005e0998187002e01045c7802f00722a82020c5cf022900e622a8071076a005c04e804106f60de41be8b8f138e2a94098812f072a0e5c1cc800b001a003c1598a9100c2109417e837d06f60a44546826100fe12dc0268a391cb2062c0c986af14a5005e22a804100e206944c1801703d2267200bc3b900720004004837904fa01fc18880170caa17cc04f80dd06ce15942c084e5136109f64cf82c70526266a0f4c12f00120de41be800d05860ab20d2c4550231067630c891c830f110c00441158266042405f4087806e0692014c91f04fe246a000c001026200a400083951cd2002c0974029810e00a400083cf00e204541828299151904561a9899a810f04c40004029971e00060008029017600a40c3800100120c0c043819d022a150c038829314320b2c0274115810e09f401481150b4a2b5a0cec087005200040e48071052e06720e4c37b0a860ce2043c1e9039200dc038819d03ba0a6404341dd86f60df40ee41e986f60df450d803700e2262414c8a1903bb12fc1ca82a48393061c4f781cf157106760c389b1039e261a043c187154a073c4f6402980520024535819d13fa03bc04380a513a2002c01f800706e606961b88aaa833b061c57081cf1441061e000800913b6061c038819d152e0a644d0419d8012160400089db00520f5c27984c714d5061e0048b79000105b61c88008822b0bbc16a82af0605005e1dc83888003045400b8a8902da28540e789e90b4a00a45308109000207a40c38ef2800304540008017151205b450a81cf13d200a4530819d030f083408a8187149e00a45308017151205b450a81cf13d200041bc837b054e29f40048a47054629dc54381c913850676043800901de0fc40d285dd04620e640ce8418834b28f472c4187822a005c544816d142a073c4f4802914c204242d282131de617740f483a70da105b622a8001822a00040b68131142905b608a80171512073c082c0071385000600b85a50b36151c08a8a8906f20dec0148a61054e29f400481050b0605b450a83dd039e00044f480870cad05b60048583150e15941cb8071076e02741bc837b054e29f425b826100820f6c1898a77030e069415a8e390c9a05b452782131c7e071e00e817a834b0c4c03f83b7013a12dc130898106de0de41be82ab14f6109415b8e390c9a193c337869f0d560c043f486fb0ff61fd4227833d0a2a1f420c3c0090b062a1c1bc837d06c2270c15582bd0d3629ec3f681870c990416038811506f20dec0148a61054e29f4082804107aa0f6c5438a77034a037418f89c2834b027408a837906f600a453082a714fa005c54484b704c200241b482b51c7219340b683df149d041608a8017151200241bc8a15039e0a844f44017822a00a4530800902120dec2d2837d098e041403881dd026e07a40db80170b020e4c1ca83d705220cbc53b4105822a00a453083cb098e19f400440298052071c08a8109020a069454482d100e20c8453f42d1822a070c50a811513260a645c78a76834b00a404a81a500120b4417d89db06190b460148ee7038e26c41688071038e2e3c14c8aa485a3115404a81a5062e0022014c1a5022a002416889e900520bdc18bcb7905f50bde22a802885a30c5c17b8e7305a10bde0e2800905ee045454480bb15c10c5e003800905ee069418e868f05a3045418b41c9861e18520dfc9b1154a0a5455c4115822a115408a8041039a01c40df8b8f154a0a644d841bf822a01040df807103922e3c53282991321072600484c706610456004811503920dfc1ae808706ea03bc052803f05a10dd60e4837f06ba021c08a81cb0c06002407780a5136200fc14a8aa486bb0dd41bb8a72839304540ee832107020d7208ac009022a0dfc2c08383039206f401489e707960e4a1c1c1ed0b4a042409b81e9022a0e0c004837f0b02277c0df8a11098e166c2d284ef050215321c1c00906fe160416a83791cfa) (ReplayFast.packedGroup 6 0x742042c5c70a8a169c08c40158962129c0cf802d0b8e0bac1748015048e040419a8201010a089417e4101802a0d3413d8101026a0e247628b97169a0dc64aa8326869b091c10f8374802b00541c58388866b0c5c21c817902ee003406b802f0ce6192c710838884030bac258819f05d200b42e385450a022e441448389071605342d381010432084c01780b512aa0c9c585820110a603f40c28d0e864f21ec439887101ea21da157cbc30306331a0f1c27304ea013c1cc800f03a20c9c185834d005d07466078d0902fe35720c8c8a71d5e224a03bc389024e2cbc03b8b2b03a104d600a82470002089404f80e505fa2d32000c001055e00ba08cc5c70a8a2e4408c41018a9a152c74785a70a062e5c04f8388805b00b425882e90202042a040cf51010204d208bc28905160e5479b410b971e04c4097839500160a34082c341018e060c17a4101805a02ce0cf8ee4805b12cc25382e9005a092408880b3165e045c08c810a8167067c25384b3005a02cc088861b01220ce2014c25f12aa08cc2ae810100523abc483893d125e0a6c0c8410192323abc4944091815e09242878de5020a00cc04881008233167c04f40b381660464124836f04320dc208cc24902ee046421c81e28167092408880af1d06046419c824901650806599818515fd06b66878167166506965c485d11c0502ce05981a51c8100b60d084b105d600b410581ac8203040419a834d0615074644a8eaf111106b61c8888300ee049c1bd81d0830f061c07d82010359074619c861a80ef01dc56582bd0532074203bc07705322b121c8cb250722060c5a24391976a06045e8438f9b321be466f402d8966129c258819f05d60ba4016437b81623b1405e427b960a088c1c18f1b044a014a016c02d07120e3c13d837b048e0e2e0bb840502e90dee1b7837b006509ee1ca839f04f50dee1bd838a871f0e9c1cc827a871705dc08c83a7016214421c1cb0504460e0a016c36f002a091c0b68015043200b21c4c58905ea06141a0438380c205320a4c149004900560bb8175073e00521c0c9690c32253213dc29d04f50dfe1e4846686fb242448a893101ea24ea091c61102460a54031437b843219cc288420f95fe083c5fe43798b4616642a44303860604621bbc57f07a204fe09f846486df10e41b74375805e09f6045827c86e715844894371805e078e0f1803286df086c0bb436981c23a52197cc130a32305a0a5c001051d014e029814a85f315d4197421788be15cc17c803283cf167c10b81e686830d0457d8299155d0d7607686d886a70a3c47443458b820272168c12f0262002c168415180c205421a0cbf117ee0a5c57c433d83c200ca18ac18d062a37e219dc61d0a1605a2130c4bb04c227dc689431d873e0c72198c0751d290cbe2bd8032865b05b41464293852631d458f829519010a4e196829905262c52196cb13052e31b217cc50d0a1205a20b7c18b0022092c0b7821905f106ee1d381ba865717040c580110a52044c009432193c60bf218fc43700650c761d38510862f14a429a80328623048c03182990c1d0c3610c8230860f11840b44305843201943294303843200ba180c5730af200ca17ec52f0a8200ca17dc24b05f3063c01741e995ee2f8414a8be280ab01540f442f785ba398a17ac9850dce2dd41498b7a818f2cb417a80c7169d0bd6149829516a10bce12a854685df02dc01742d596062faa168c39502a10b260208464858f167c2ca8546856f021c72683628083095402042b387a60b3423342af86560a2a156c0ff0a960f4412a42ab9b723ce2153c0d101e10a964978851127e0a8e23882f283df07bc45d88bd03ee03ea150c4d304690a4642c886110ca03d442a42858862275213fc5a70b3a1522003c185000d011e79c80470bc909f604181b684bf097c13e8c0102fe355a13ec181030a2f52137c34d020509a6112817a84c312ec0e781c31ae5097e5dc8cfd030632fa101ccc51782060c68b41e9865a3baa0eec0670561072628984cd1c01044612480af005d01e646088c504fe01e4464847d034222bc45e86dd1dea31c203cc27f022222f40cd8857115e103403c855a822316ec63881110d2e1ae423788cf115e11f44648499081a215a0dfcec5017d014e029802e834f080c31b85e0834b087c017418d956232820c3c88110e603ec0fb887480030004134416d8002097a01ec0010079039600080e4827f0004215413b800204fa099c0010bf504ae000838a810b00040424119800210a208ac001068101f6000807c82270004242410b8002044a084c001060d0416000850681c3000426440dd8002130204fc001160102760008b848133000432e408d800217fa043c00101c1020e00084ca80f7000477e407580020232038c0011c2901860008e96809b000473340418002069a01cc0011c5900de0008082806700042d4402f8002042a00bc583002d00b600082690519005e1678468801304e40c840079c7600cc522400587420e6420c4001801200140f6837b0002013419c8e990a6e02540038982800300244d0800503da166c2d2800103ba178c56b8547148e3a62000c0091362005c000837b06fa265c01c82af0a2e267c0178339096e144c09d826e801301340208005002e058401681ed000200242cd837b0b4a0de419c85130a8e3a6401b82af148e)))) (q (q (ReplayFast.packedGroup 6 0x20fc17288668073396c08f84b10126041c0618e83040a0b5417480390146028403482e305e100e60bc8e5b0962001406080ab006a00e41e583cd03e60b9c74a82171d5e21a44518895041e228210bc85d111e2224445820f88962b0a0f9c039079a05e474181071cb60ba425880c31ce60ffc01a820f10fe3abc0f9885c807305e474181071cb60ba4258809305aa063408f825500720b9c17180031b9e39342e0823a807312c400280c3018202ac72d82ed042e137c01c42179b9e0b0c2368e9506a9083e4518845111a0a8c44e40398962001472d80c305da0b4c184811f031a024c12a84191d0600e42fc854906b2085a01cc4b101260b54125803880b7016c00341798962063406180c10156066c0bb81790452080600680a483e7083c0c28970820f041c06041c990da21640f98856812309641b78032807b21bc0e48862806b00f412480c3006a152c7478ec3160a02367418e1901820234100896a806b0924741809100690bc617680ef1d920b4a175c00905aa0a0201ac0c31ce600d2174c3ef02950b962dd876c83a712ac24e81d285ab0de41e58a30807b030c7638093007902461f88090830733045de81831a1505ce0b9819883ff07fc0f888d8857325dc224897a83b321a40ec886a806b00d456d42b7859a124a0d6c3bf030a0cba0b8c487033100f601e81ad02c605c20c9c19308ad0a6e5e382b919910a060cc81a284ff15fc276417182c22e1a04ece8f0826153404e850104aa25ac0b8814484fb065421a41d9907e2e2c4304035806a076213dc47307c509be224893884a7131c455424b898615bc1404249848a092c0d140398a4a14c401c8113048a068a123c87d1d5e21d20ecc1d91665074e0c683c908ca10641f683008373022c0dc41cf920a1afa0d1c0090345070e4a081d30386073c6a44181874e0602112cf01114903fe07f8cec844711244ae42178b820d9a07fcdc3038a35a2076c0ed005d022e04580fe84030e541d0848e83a7258c664415f82be074a0fac8750c3221f20dac11b1bc9034613780d0811f29242638077811e022c03b81b483d707ac15841d183a236fa042c5c50109037650580dc83d710cc18f419d833a24d20f3c427055507962b8818683c702740a841d5887209a20afc40f02be25820e9c15f111d07463168e0883431704179419f86fe06361cf83970831061e2cf85950a8906061cc846482bf1034204889082ab0e545c940158626005209dc92d102104de083827c80c304dc030413987f200ca036c2b500d904862da8ed4823713444d38e4a823336046c5829516c50436136831880830104009827e81ff023c01740fd821a299c12984f91109038e6fc83151d6e0632010c3af0242008408d81531d2a0e14071879481a301d409d409b867600ca048c16b005d021e11d807b046502162ae803281072c8c07e8d3b02ae343a007c05f000d00260d0800f024a12c425984a7095e0bac17480090342067c0078083012202bc4c68111018203a411d8231010a021a048c0910135020e0688337026a03fc12480af1922263404e81e70106177207fc0ff171e3b9c08b85470a02053408c815f1d5e07d446b411994b60b5417a82bd0231049642e8eaf10d103fe1118b050706014c0a682c70ae208742b180d3046d03462a580ff1d1e3b9c2828382813f074c11d4091960e23940fa88d8807b337c6cb816516c100d60b081551681002600781a1033e0344004803d05d2129c11882470abe021c17e8035010b143c19c406183aa018201ec00901a2170c00781a1033e0ba417584a7096208c4123855f010e00d4057850f013e06fc474403583da082c28181810249002606885c3001e00640d0819f05d208b4004820b010a00d417584a7096204442f6803d02862434048403d841602bc0e881ed026a061c5c78b97166e01fa01ac0af017e03a4088400981a20ba40f681a1033e003c01a820701760cdc175813913e2002201ac0d105d2003c00c81a1033e00f417581e3017e03a401a802e83c707b405a80b10c6a04e61af8008807b0924282803d088207f42b884e903ca0d12068c1a101a208ea092c8b911ae23dc07a88f081a30bac068409b8136238c45c886911ae240409c840f0249026e30c88d111ca217404d88b481a303440d08233041602bc03d40d1834208cc12380d10ce6078a004c18111d622e443488d711e2002447e41e3834208cc12382070b8e067c253807b016a02ac13e8635056e0d8c2cf84ff06e63a54133836a82db05b40a541d1921a3c1c14441879cc60d720c0c61902bf238446888b501ea237209ac8eb1d5e236a08ccd2702be2d6a085c30b1bc904065b18d9b02ca3382059c21d046e034c73b400f895e003a042c249095a128422d821680ef091c017402d9102061a015c181030a2f62014c3950d05005601582e4801f00540cf84b1005a003c17582e90342129c08585c7013a141403b8ec5010a08c411980290aea17b40784085810e087411d82b701e100a6064861b172e14141248231046615d431a81eb026e2cbc014825f052e078a00ac00f005a171c0cf84a706de0272004c29b0011003e00784b1171e00b4174819f002a3b940828337022d00565c7802d05d202cc0828ee70109003e01682eb05d200540d080c90962186c19b807705e209d4139804f04be003c1cc82971d2a) (ReplayFast.packedGroup 6 0xb3c0ba8efe81ab06d472040bb93922122038c04300d5002e12b800a80db065c19e405d80ca087c02e81b8801702e40d1807103a602ec11d8231061a087410a820d01b201b45c7812f02623b9c1ab800b072a0e644d380d506ca0ad4173828d0405035605d8d3916aa038c0d68ad700ae050436c831a80db02e40d180710462036410a821d031600440e982490176002403689db002e0d94165804307ba035410583370a5e0bf408482a080db02e40d180710462036410a821d0476062c0088249001201b419b852f0a820bf429d8109022611ec240858509a60c1c176406d8176384405c81a300e208c406b80d90476159410a821d061a062c00881d3049207b4004820b125603540cb81e10086040c1358577042e07d41738273009e0ecc1cb8399056201d40e786271ab601b456041f5847608c410e81a3032e082c0f081030aee09241808215061a07b40048b2f03ea04f4015860f00fd07d64aa81f484f7248c757893e842f071c0ce8a5511dd071600481a31c360bb20acc0ad02b20a3c1d2806a81ff0a3c10b839f1e0e087c0bd4041838a010414a80fe84bf002432588b705ce055212cc03504ab0d04107800e849732b40b0815b11f508962c4834112e6031a110c0c9024e0a5412f40e7814205fc073400f8b12031c1a082f50396003a0bfc589018e05fc1a041cb814216240e580fa80af015c1fd82e70519086600482e705a606341604217828e06640b88a40841f381c15e8dbe84070d0414980310405081617a80fb077a0522101c105018e0d040f382f482930bd41a08ac1018d0356118821901aa035c10a814912550806118823b0432085417c81e1125503d646088c5117603d445741ff8056032414b825e8007386c00181708377084c0dd89d4814f068c053809e83f3095c0d141f784c2091a0eec3cd04c625945188280838b35b467c81c51ba905e63628179040507061528920827b103c20681c081fb04f407e894b0b7d04f607e88410c32057c09e889081fb2294422888d1146102407e41db8c320892015cac5055e00ac562413d870e29c434a88850d9604f20a6cb7516d60aec57c410786c60d241c683250ccd01465768051020d04e60a683f50ac604e209fc13f171a058c59a41d3896225ba042c2450109020616e8080839f2e9c60d8313181907262438069033103de07b8032838f256c30c897880eb01d4185416782ce00ba0e0c97f0c32258204dc5970135022e04581b2836f252470d81b6834b06940ed8cf3076e33ba0dbc90d07ea0b8a030c061006506b616c820a825b2784096406180c212220d2c1db078a0eec6e34165970606b40b281a481c3038418441ad9a322dfc67641a59c1236fc1878df4830b051c474418189ea06dc05580be82eb10bc25e409b8b3e168c2d3809a82cf10bc0ee407780ee06da0aec1711292386a09fc16102ce345208ac0e91d39041e4af8db7192a0c3c63a40fb91aa2c646d582971b8d03de21c8221038e0452079c15d02ce2d0a077c123124d00761b7817704ce05d41d3801d0ccd039e0e481ff01f607e445d40a1814203cc07b409790b2216c4318867012e2192060c57101c902866c180e716b502766c08be9057a3672046c0e30635010602081cb03822ca2020cb59037a2cea01cccbb1a42055c5a540358a4621b42068902805b05bc1194029807200a401680351d1e152c2bf86850a96272c01d82ad030100d608380c1005200d42b98579016200e40618e83011a175c020408d818202c40838e8302da0b344744035805a00a401c81070012081406081810ab2172c05780b10a2204fc14783d311d100b601680c3006a08bc72d80a3018202b401480390ab2389c1a940358186396c0148039020e3a0c01a85c50ae6026401f804182da23a201ac009006900f601f8098806b00a423480c1015a396c01c82cd0ab20d4a016c4af0053041c01a80390052386474180c31d8e00b40e98e8f0a96023420980a303460a04094816f05f605cc11984a309d21404020402d8052030c7638039006a08bc0cd80ef045200b42a5803b02ee083a016c4ef030a00f44364029807200a4209854b018200b40d18129046208ec2e084e9013900b606180390052152c06080b11da202ac50086131d863a3c0048035012a3a0c0cd802d044e08e42c08459014100b6016822b040205d2016c03b053a0292014c009006a00a406080af005a21a4436886b10ba21640fb8616805b00a406080af01863b1c01640a782de08c2014c009006a00a4434886d10d620fc087819b082a2152014c02901863b1c30d40298182029c72d8e51006a030c04a8e83005221a4436883f10b221942db810f09f6066c133836f0eda0e1c51a88668053396c7288107033600a41158a3302ee0c740484029806a041c01c80091cb6066c1b782591d0600a4173816d039e0692014c035020e00247288e5b033600a40d688a5108e22a444f88ad021e11c42248aa6835b030c7638039035900a612c89b701ba00a42448511012106b61c781ad068d074e0e9802d805a0e3a0e9c86910da217455e8858830b37fc6868185182105e60bf8932807300e408381d2807300e42588093018639cc1ff8035140208145be82d505d606640bc822f0452083e30d81f390de216c434886316da215a0bcc61b10d221ac41f827b10a9028630d886910d6)) (q (ReplayFast.packedGroup 6 0xb8a02dc193160a0b1c124823b0b82151c0b684ff00ee01164aa8246808326340c98b05017a02ac173864b0082066c0dd8370808302f4173864b056a047c02080430b120bd41a081cb00b608fa020c2c705962d5411d40398492001c0058ab700330bbc00c819b061900661248018806b0f540224019816e0c0a007c0710179001e004800f000e14dc20e4007801e0024003827f002b0924299852706ed001e00784d50492002c0048015012a3b0c2be82ef00de006400382e7007200d41b68062806b002426a809500723b0c005856505ea02841a08589006a058c0b082bd16e5001e00c8ec30afa01bc1f3800905da0ad411282f501420d04063858900be109c3538163000e05840de82ab16ae0834228403587ce030200cc57d1d8601bc04a84d50012006419b81471c662c1414582e700710066761806f012a13540048339006a00641738039160a25241298e408073218c434883f10d6217c08785bb021900665978b0503b100560078ee7001e002c05e8ab70492010403080b1008607fc00c823f00d6005415482e706ca027c01c8063827e0402030c0b102b2012e773804280832e3c5cb82e7002900e6437886310d220fc432833f10cd005605e80b10c963a744c681ff011e066c0298b050521003e124801505de002401c800f083a098c020804a80b30d3c158404b8492012c0cd8e330935012e75180b302550106004841d07e20924177803700963a8c095855d0abe036c0068098807f213c47188ff054623c2007c0390012003c01f846900ae0ad400a8f190506002c02081a50682031c0e5858900be1a9c0968072808300e4004800f007e11a402b80151e320a0c0bf403f802a003c78c828300720924177800b001200fc19b85c104ca051c75d80e101ae012c0bf812502ca036201fc015001e3c64141803904920bbc05b800b00120ce401f82e702aa010402581a31c36059c1a58de5014205fc0f7404b833638cc72c40418672053c1948300807f0ce408e824905da118422e809b0af215cc180819700c1003e01c8249002a0bbc005803f00820b9c76283491d8e012c19b8147001e0bd41a08255057a18aa025c009009607fc12c404b921a066c11d4041802a3b1c00482ed056a00e4597800b0096003a01fc03904920054177800b007e3b1c1738ec5023a01042e082c700c501061738ec507ba0ce40208e4101aa04744868141029e0fec2f5819b087a05a40d8823080830b9c7628009129206dc037800f068203ac01a820e807f00241768b2f007a3b1c15a800e8073092400a82ef0016002401f803900960164739841d000a0634295853d066e2e7c03c82e70692084471988cd129e075c0f5822102321b6402088be80f3002417688cd06ce086202cc04b001600fc01c80150012016417681711d8e11a4582806f10de217c434883f10d6215408782da80b3012c005803f0072092402c801480df032409382990055016617382ef00123b1c7198099160a003402c8559051a01e202cc2b5001e0a341cf8059119a0d9a02cc2d3119a3b32025c249007a005201fc94700de0ce201cc0150492026401f800d1c663b1c17780370016002401c819b0456171406d855d00960bb402c83ff083a067c095846f05c20b7c1108085164e027407389ab04da092c0a640e791d6212c1f188ec813b23cc47a83e310990216434883f07c621aa02cc5c5160a016419b85470a020a3c03cc17f0396215a031c26507ba1614075843d05e5016619c80e706522b94042404b8aba002417382d706b60cb4162835100960cdc02c4039802a092404c803f004e38cc763800b0012068c14081710c660bb415a8059066e09941ff849d08a608c4161820d001208840928b270072018c03c81c080c707ec0f888d0807307a459082ab0071016620e80e680970cc45058368809303cc5c6815b1a79011e13b8c3d15da01240ad81a700b1005600580bd0162002400a835704be011c0c68241033e0acc1628070808f2adc05e800904ca011c2e485c1050215640b54047956e0b1c1328357017a02c405680ab131a092400481e3026e0da40cc8b05002e008c24980e302fe218a011c2e7059a0c441934015956e02f405880ab1d3a263412480090276066c2e48053004608e41068047000a115417480771d2a0dcc1b380151c5e038c11081231185005617382b506ce115470880bd016202ac00480051d2a2adc289898d002a03d40e1860103ce1b12023c265058e04dc1134023956e002409d898d1d3a09240cd80530b9202f405880ab0aca08ac0d98175000a115412082e91d2a011c021823f00d6008c17682a906ca038c11088e710c6234c46181f10139008e05e80b1056a0b9c16180e30442008c4614047817a02c40558009000a3a5422a8ab70a2626345bb8e2f056a0b9c00a80f50047384403181c30c22097443c804b164e109c0118ac1008e0aac1e083bd03523362011c02302ae05845e54015872203240bc8b2702c2056c14d818318460ef400a417982f20c9a0bac98d017a02ac0d98e9d00a62adc0588265058e0da40b68149171e03ec08280a10526073442b80511185052658281ff12aa215a09dc1a30316004409d823b074e0e6400281a0818316243538148813f093c060408f931a3a74047809e8277263474e8077013d044e09d827a81b323cc75788de81af) (q (ReplayFast.packedGroup 6 0x25a008cee70086068c0c58011005a003a00cc109000e2634289800904ca006412682290336172409c82f5014203ec1498341039a00c407a837d008e09ba00cc1a3025226341198019008605bc007401985a20062006c009000e006c74e80f1002e263405e8013066e00341178229033617241b1808b00a6007400f8b8f1e26052402a8546803f004c19b8007001a08a400d819b1d3a03c41178363003a26340298009002e02f400f8ee700c22c140ff81f2803f004c19b8007001a08a400d819b1d3a03c41178363003a2634029808b0b92093400482ed002e02f42898265058e007c0b680a1029204bc01380fb052604140e6804711850036004800700363a7407882ed017a02ac4c68013066e068c0128b8f1d4e09d47898395072e00340a5896b038a05c4582817b0426138c0118246804b001c00d80091d3a03c4176847b002600942c080e506c61584119402580260cdc00d80bd000e3a74078800905da11ec00f81a3002e0094163817d017a02b40038e9d01e2010c1ee82fb005617041b182a9071900ae16381e302e60bca012c009004a263474e8007025e04c4168800d072a0e5c0b8814b02f608b417a80fb05260734089402584ee2c5c18d88ef0896259a00fc07d06620b8c1d088b68037004c19b8007001207b41048207017214ec00d89f1054e03c411980cf0646042401282b505ce007c5c782cd00662d544f1895503fe01fa00fc2330aca038c0ce831106ae045c5aa89e3003d00960d185410a5e0bb40f5847b06420572011c2c712aa0c4404488b70742041a00dc0ed000d004e00980bf0186095c76f4013956e02e40038257034601ec01780ed010e082c06680250672004c22285770ae201b40a1401384ae082c287800903da001c01182e70346034c067801b171e0adc229802b1bca2cbc0098198805701d408d83a70c1e05ec015807e8037095c0f681d1038e23bc00d894b0b2209444ab8953024225d435e402584ae02e4017820b000e021c07681ed0346062400380cd019e002419c82ed0a1e11ec180803d1c360c941438023004a00dc5cb804a806f002401b804f1be900f606980cd1b220bdc1d3810a806f1b640d781d1063500d61048044802b03a4017400b84462562003c2490016001c014400b8012002c00a83cd04f228c420e800d009a278c0ee40158016005416682cb007a001c05f80af1d12095c0d1818b0022082c0d1823b00b207940fe827116aa08d418b401584ae002c00381bf04e60e641ca81df015e3b145cb8b8f000e060404181f68017001c005800912ca107450080050302115429f852d0a7207b401b8095016a38cc0178b7d006a0b9c74980c507fe0c34140849d0442005401f40379e1a09841988385033900d60c6841d05da11ec02080348017095c024800700b602d4017800b140238cc0d1823104760c3410e85c102a20514140832b0195002e024805b016a00bc01b80070012014410583331c62143c719811b035a2b9407c814100ae068c005820100de1b6409a4051816a068c0f6800700a20294719800d11d2051c07f405b83da001c78680bf1d12010c057805100b308ec05381fd0301014600480fd030a020a024c0071d8e3a247868131072a052c474404185c2075c068825a807302d4038403585c6019c02c810280670a2c52882888047057c09e81da803f0a4c1a080310409005630c80ba802701740d6400b83f2095c11d8231041615e42b9821500da24aa003c013000e002400f8007002600542188b9f146e002c55b852b093a0c0200ac013000e002400a801f816e024c295853d003e091402d401f8492068c0c682ef032a01941348032802b004c003811f001600244c680bd1d3a3c7c55b80ab01620ba429b852b0a7a007c00a8e2f05da010c11f806905c6386c5198023045600140dd836d0662038c36c80ee804711ec171401580123c7c00f82e7002a066c0488a3f1461007e1f58e23006600344f140159e3e3a744c6801516ee010c0d1819501ee029a00ac23b0b0a086c1184013800e09240098015060a0bba00ac013000e002c004801f0336249400a822b08d100564c6819303363b8c0068ea5160a02f40588009156e00541428022803f002c003898d1d3a004c00484310566007c01a82ff008601dc053401f800e068c0ca800b017a02c44c68193002600242188249023e0b9c3258ab701520b24230823a8027004c77380131d8e002c0038039066e004c028801f131a064c5c782490012017c1b6823700c60204024804080c70afc36c81090119017e005800700720cdc0098051017a02ac4c681931d3a0b1c1328b8f049217041b4816d003101460cd8ee4803f26340c980bd05ce192c0558b8f0492007c11d404980920282020c12503220bd422488a31d5e223a00fc2650b820da400cc0fb052602840e6824700a20f92009c0390492001c00c801305de019413e81d501c9004e1248039066e006406f84d5000e047c0058009131a02f474e8193160a004c1738b97008608fc034801f06ca1b6442f8843112e22542b6809f1135004e00381930a66149c19b82490012192c009819b01ba02445198a3f0485004e124811f0346065407280a90872004c11d40198492001c00c804080b7066c18140418072002c1638265066e09240038009131a3a7402082ed00b6066c2e4826702da) (ReplayFast.packedGroup 4 0x9240018029000e00240008003083a280400281ed0a7225940c0800b156a3c345bb8331070a1154130819c800700040038009083a150c08a823d005e02b40888b7d066e0ba417780f116ee14ac0c684550086063c00182c306c201ac0068229033628cc048400d805a068a001c00700120bb4001822f0452066c1b181770552003a001c1a303920712000c003000200a4003800b816a0052001c0070002028c0994001800e004c00080c31e1a02fc55a820900060b9c1b082cb0586192c010800b1dce010c006803880170004786800700060a7c08480bf05ce192c55a82cf05960d8400980c3041207b40048385162e25c400586190571003601681f88007000405f8007156a004c0618e891e1a28040018b8f1d4e3c4c1ca8399029625ac0c080830069000e00482ed000202fc00380ab156a3a2478680031e4a16040a98ee708c60d8c021814b031e0aa45b385a10719000e00482ed000202fc00380ad0026030c10481ed156a3a2478681870196005c0fc8003001a0b740a5838d07420cc2006c3631c360d0c1c28381162e06ac4b840038b820d7c0b681e3000500060098337000e002400d8e9d131a03c400b800d05ce0a7c1b082cb0586000400c85331dce0044114819b027200ec582817703fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21660 : (runProg 6 (evenMask 217) (s21660,get4 s21660 0) p21660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h72 h76 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21660 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4624 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1412,Z6160,Z1412,Z1412⟩,⟨Z2652,(R Z7007 u70 70),Z2652,Z2652⟩,⟨Z3488,(R (R Z7845 u44 44) u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z426 1),(R Z5236 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1773 36),(R Z6476 u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u127 Z2847 127),Z7142,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3719⟩,⟨⟨(R u79 Z747 79),(R (R Z5413 u86 86) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2108,(R (R (R Z6727 u46 46) u68 68) u70 70),Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z7269,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4168⟩,⟨⟨Z1083,Z5906,Z1083,Z1083⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6862 u68 68),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u94 Z3222 94),(R Z7648 u46 46),(R u94 Z3222 94),(R u94 Z3222 94)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4680 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1491,(R Z6216 u44 44),Z1491,Z1491⟩,⟨(R u49 Z2701 49),(R Z7036 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3538⟩,⟨⟨(R u76 Z486 76),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1893,Z6564,Z1893,Z1893⟩,⟨(R u88 Z2889 88),(R Z7169 u46 46),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3771⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5538 u90 90) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2212 u44 44),(R Z6746 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),Z7295,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4228 u84 84) u106 106)⟩,⟨⟨(R u88 (R u72 Z1228 72) 88),(R (R Z6012 u44 44) u68 68),(R u88 (R u72 Z1228 72) 88),(R u88 (R u72 Z1228 72) 88)⟩,⟨(R u113 Z2531 113),(R Z6893 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z7686,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5062 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6276 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2755,Z7065,Z2755,Z2755⟩,Z3614⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R Z5332 u86 86) u90 90),(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u104 Z1951 104),Z6620,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2940 113),Z7196,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3842⟩,⟨⟨Z936,(R (R Z5582 u90 90) u112 112),Z936,Z936⟩,⟨(R Z2319 u46 46),(R (R Z6774 u44 44) u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3116,Z7396,Z3116,Z3116⟩,(R Z4280 u86 86)⟩,⟨⟨Z1292,(R Z6052 u70 70),Z1292,Z1292⟩,⟨(R u49 Z2548 49),(R (R Z6913 u46 46) u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),(R Z7764 u46 46),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4492⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5200 u84 84) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6404,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2796,Z7108,Z2796,Z2796⟩,Z3670⟩,⟨⟨Z682,(R Z5367 u86 86),Z682,Z682⟩,⟨(R u104 Z2009 104),(R Z6688 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2987,(R Z7234 u46 46),Z2987,Z2987⟩,Z3881⟩,⟨⟨Z984,Z5750,Z984,Z984⟩,⟨Z2394,(R (R Z6824 u44 44) u68 68),Z2394,Z2394⟩,⟨(R u127 Z3166 127),(R Z7485 u46 46),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4316 u90 90)⟩,⟨⟨Z1376,Z6106,Z1376,Z1376⟩,⟨(R u49 Z2595 49),(R Z6972 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3355,Z7807,Z3355,Z3355⟩,(R Z4540 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4636 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z1439 76),Z6168,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u36 Z2664 36),(R Z7013 u70 70),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3495,(R Z7850 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z441 65),(R Z5259 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1812 u100 100),Z6492,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2855,(R Z7148 u46 46),Z2855,Z2855⟩,Z3735⟩,⟨⟨(R u79 Z753 79),(R Z5428 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2133 u106 106),(R Z6731 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),Z7280,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4184⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R Z5964 u68 68),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u49 Z2509 49),(R (R Z6876 u44 44) u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),Z7654,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4376 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4696 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1529 94),Z6228,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2719 49),Z7041,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3559⟩,⟨⟨(R u15 Z531 15),(R Z5310 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1912,Z6580,Z1912,Z1912⟩,⟨(R u104 Z2897 104),Z7173,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3810⟩,⟨⟨Z887,(R (R Z5555 u90 90) u112 112),Z887,Z887⟩,⟨Z2223,(R Z6751 u68 68),Z2223,Z2223⟩,⟨Z3101,(R Z7338 u44 44),Z3101,Z3101⟩,(R (R Z4240 u84 84) u112 112)⟩,⟨⟨Z1241,(R Z6024 u68 68),Z1241,Z1241⟩,⟨(R u113 Z2535 113),(R Z6898 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),Z7739,(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4440⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5077 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6288,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,Z7070,Z2768,Z2768⟩,Z3619⟩,⟨⟨(R u15 Z622 15),(R (R Z5337 u86 86) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1958,(R Z6654 u44 44),Z1958,Z1958⟩,⟨(R u113 Z2952 113),Z7201,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3858⟩,⟨⟨Z960,Z5606,Z960,Z960⟩,⟨Z2331,(R Z6778 u68 68),Z2331,Z2331⟩,⟨Z3120,Z7422,Z3120,Z3120⟩,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨Z1302,(R Z6068 u70 70),Z1302,Z1302⟩,⟨(R u113 Z2568 113),(R Z6917 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3297 127),Z7768,(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z4504⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6430 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2803 u86 86),Z7116,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3683⟩,⟨⟨(R u94 Z703 94),(R Z5384 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 (R u72 Z2066 72) 104),(R Z6700 u46 46),(R u104 (R u72 Z2066 72) 104),(R u104 (R u72 Z2066 72) 104)⟩,⟨Z3002,Z7249,Z3002,Z3002⟩,Z3886⟩,⟨⟨Z1025,(R (R Z5798 u106 106) u112 112),Z1025,Z1025⟩,⟨(R Z2398 u112 112),(R Z6828 u68 68),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7593 u46 46),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩,Z4324⟩,⟨⟨Z1392,Z6124,Z1392,Z1392⟩,⟨(R u49 Z2610 49),(R (R Z6978 u46 46) u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z7815,Z3378,Z3378⟩,Z4589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4651 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1471 u30 30),Z6184,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2669,(R (R (R Z7027 u44 44) u46 46) u70 70),Z2669,Z2669⟩,Z3505⟩,⟨⟨(R u65 Z450 65),(R Z5266 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1817,Z6540,Z1817,Z1817⟩,⟨(R Z2880 u40 40),(R Z7158 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3758⟩,⟨⟨(R u15 Z768 15),(R Z5510 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2145,(R Z6736 u68 68),Z2145,Z2145⟩,⟨Z3068,(R Z7285 u44 44),Z3068,Z3068⟩,(R Z4194 u84 84)⟩,⟨⟨(R Z1154 u24 24),(R Z5980 u68 68),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2518 49),(R Z6881 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),Z7665,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4390 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4710 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6244,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2733 113),Z7047,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5314 u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1922,Z6592,Z1922,Z1922⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7183 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3823⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5563 u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2238,(R Z6756 u68 68),Z2238,Z2238⟩,⟨Z3108,Z7356,Z3108,Z3108⟩,(R Z4254 u86 86)⟩,⟨⟨Z1274,(R Z6028 u68 68),Z1274,Z1274⟩,⟨(R u113 Z2540 113),(R Z6902 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),Z7747,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5111 u90 90) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6310,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2775,Z7097,Z2775,Z2775⟩,Z3637⟩,⟨⟨(R u79 Z647 79),(R Z5341 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1967,Z6668,Z1967,Z1967⟩,⟨(R u113 Z2958 113),Z7219,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3866⟩,⟨⟨(R Z967 u84 84),Z5723,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2342,(R Z6790 u68 68),Z2342,Z2342⟩,⟨Z3124,Z7450,Z3124,Z3124⟩,(R (R Z4298 u86 86) u112 112)⟩,⟨⟨Z1341,(R (R Z6084 u44 44) u70 70),Z1341,Z1341⟩,⟨(R u113 Z2572 113),(R Z6934 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,(R Z7789 u44 44),Z3319,Z3319⟩,Z4520⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5208 u84 84) u90 90),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1757,Z6444,Z1757,Z1757⟩,⟨(R u63 Z2814 63),(R Z7132 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z5393 u86 86) u112 112),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z2084,(R (R Z6713 u68 68) u70 70),Z2084,Z2084⟩,⟨(R (R Z3015 u90 90) u106 106),Z7255,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4130⟩,⟨⟨Z1064,(R Z5838 u106 106),Z1064,Z1064⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6844 u46 46) u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3210 94),Z7611,(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4340⟩,⟨⟨Z1396,Z6137,Z1396,Z1396⟩,⟨(R u113 Z2624 113),(R Z6992 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,(R Z7835 u44 44),Z3418,Z3418⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4664 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1481 94),Z6196,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7032 u46 46) u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3525⟩,⟨⟨(R Z480 u12 12),(R Z5283 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u36 Z1834 36),(R Z6556 u46 46),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7164 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5533 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6742 u68 68),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3086,(R Z7289 u46 46),Z3086,Z3086⟩,(R Z4210 u84 84)⟩,⟨⟨(R Z1181 u71 71),(R Z5994 u68 68),(R Z1181 u71 71),(R Z1181 u71 71)⟩,⟨(R u113 Z2527 113),(R Z6885 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z7680 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6256,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2744 113),Z7051,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3589⟩,⟨⟨(R u76 Z601 76),(R (R Z5323 u86 86) u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1931,Z6600,Z1931,Z1931⟩,⟨(R u49 Z2921 49),Z7189,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩,⟨⟨Z922,(R (R Z5571 u90 90) u106 106),Z922,Z922⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6762 u68 68),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3112,Z7387,Z3112,Z3112⟩,(R Z4266 u86 86)⟩,⟨⟨(R Z1286 u90 90),(R Z6036 u70 70),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2544 49),(R Z6908 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),(R Z7760 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4472⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z5195 u84 84) u86 86),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6336 u46 46),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2779,(R Z7103 u46 46),Z2779,Z2779⟩,Z3661⟩,⟨⟨(R u79 Z660 79),(R Z5350 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2001 u40 40),(R Z6678 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2978,Z7226,Z2978,Z2978⟩,Z3875⟩,⟨⟨Z974,(R Z5735 u106 106),Z974,Z974⟩,⟨Z2347,(R Z6817 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z7460,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4306 u86 86)⟩,⟨⟨Z1364,(R Z6094 u70 70),Z1364,Z1364⟩,⟨(R u113 Z2576 113),(R Z6943 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,Z7795,Z3324,Z3324⟩,Z4530⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6460,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2837 127),Z7136,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3708⟩,⟨⟨(R u15 Z731 15),(R Z5405 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2102,(R (R Z6721 u68 68) u70 70),Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R Z7261 u46 46),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4148⟩,⟨⟨(R Z1072 u86 86),(R (R Z5848 u106 106) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6851 u44 44) u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3218 94),Z7632,(R u94 Z3218 94),(R u94 Z3218 94)⟩,Z4352⟩,⟨⟨Z1403,Z6148,Z1403,Z1403⟩,⟨(R u113 Z2635 113),(R Z6999 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z7839 u46 46),Z3458,Z3458⟩,Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4628,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1420 u12 12),Z6161,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u36 Z2653 36),(R Z7008 u70 70),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3489,(R Z7846 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z434 65),(R Z5238 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u36 Z1774 36),Z6482,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u127 Z2849 127),Z7143,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3722⟩,⟨⟨(R u79 Z749 79),(R Z5415 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2109,(R (R Z6728 u68 68) u70 70),Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z7270,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4172⟩,⟨⟨Z1086,(R (R Z5956 u68 68) u70 70),Z1086,Z1086⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z6870 u46 46) u68 68),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u94 Z3223 94),Z7649,(R u94 Z3223 94),(R u94 Z3223 94)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1492,(R Z6220 u46 46),Z1492,Z1492⟩,⟨(R u49 Z2705 49),Z7037,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3539⟩,⟨⟨(R u76 Z496 76),(R (R Z5307 u84 84) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1894,Z6566,Z1894,Z1894⟩,⟨(R u104 Z2891 104),Z7170,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3773⟩,⟨⟨Z864,(R Z5539 u90 90),Z864,Z864⟩,⟨(R Z2214 u44 44),(R Z6747 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),Z7304,(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4232 u84 84)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z6016 u46 46) u68 68),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u113 Z2532 113),(R Z6895 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z7687,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4426⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z5064 u84 84),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6280 u46 46),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2756,Z7066,Z2756,Z2756⟩,Z3616⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R (R Z5333 u86 86) u90 90) u106 106),(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u104 Z1952 104),Z6624,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u113 Z2943 113),(R Z7197 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩,⟨⟨Z937,(R Z5584 u90 90),Z937,Z937⟩,⟨Z2326,(R (R Z6775 u46 46) u68 68),Z2326,Z2326⟩,⟨Z3117,Z7397,Z3117,Z3117⟩,(R Z4282 u86 86)⟩,⟨⟨Z1296,(R Z6056 u70 70),Z1296,Z1296⟩,⟨(R u49 Z2549 49),(R Z6914 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R Z7765 u46 46),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2800,Z7109,Z2800,Z2800⟩,Z3677⟩,⟨⟨(R Z693 u46 46),(R (R Z5369 u86 86) u112 112),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z2029 u71 71),(R Z6690 u46 46),(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨Z2989,Z7235,Z2989,Z2989⟩,Z3882⟩,⟨⟨Z985,Z5790,Z985,Z985⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6825 u46 46) u68 68),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3175,Z7486,Z3175,Z3175⟩,Z4318⟩,⟨⟨Z1377,Z6108,Z1377,Z1377⟩,⟨(R u49 Z2596 49),(R Z6973 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,(R Z7811 u44 44),Z3357,Z3357⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4640,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6170,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2665,(R Z7015 u70 70),Z2665,Z2665⟩,⟨Z3496,(R Z7851 u46 46),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5261 u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1813 u100 100),Z6534,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2859,Z7149,Z2859,Z2859⟩,Z3738⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u80 80),(R Z5429 u90 90),(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R u79 (R Z757 u71 71) 79) u80 80)⟩,⟨(R Z2134 u106 106),(R Z6732 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),Z7281,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4188⟩,⟨⟨Z1129,(R Z5966 u68 68),Z1129,Z1129⟩,⟨(R u49 Z2510 49),(R (R Z6877 u44 44) u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),(R Z7656 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4378 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4700,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1530 94),Z6232,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2727 113),Z7043,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3560⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5311 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1918,(R Z6584 u44 44),Z1918,Z1918⟩,⟨(R u88 Z2898 88),Z7176,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3813⟩,⟨⟨Z888,(R Z5557 u90 90),Z888,Z888⟩,⟨Z2224,(R Z6752 u68 68),Z2224,Z2224⟩,⟨Z3105,Z7340,Z3105,Z3105⟩,(R Z4244 u84 84)⟩,⟨⟨Z1247,(R Z6025 u68 68),Z1247,Z1247⟩,⟨(R u113 Z2536 113),(R Z6899 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3264,Z7740,Z3264,Z3264⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5079 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6290,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2769,Z7079,Z2769,Z2769⟩,Z3620⟩,⟨⟨(R u15 Z634 15),(R (R Z5338 u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z1961 104),(R Z6656 u44 44),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2953 113),Z7215,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3860⟩,⟨⟨(R Z964 u84 84),Z5623,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2339,(R Z6781 u68 68),Z2339,Z2339⟩,⟨Z3121,Z7426,Z3121,Z3121⟩,(R Z4292 u86 86)⟩,⟨⟨Z1303,(R Z6078 u70 70),Z1303,Z1303⟩,⟨(R u113 Z2569 113),(R Z6920 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R Z3316 u112 112),Z7775,(R Z3316 u112 112),(R Z3316 u112 112)⟩,Z4508⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z5205 u84 84) u86 86),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1712,(R Z6432 u44 44),Z1712,Z1712⟩,⟨(R Z2804 u86 86),Z7117,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3684⟩,⟨⟨Z704,(R (R Z5386 u86 86) u112 112),Z704,Z704⟩,⟨(R u104 (R u72 Z2072 72) 104),Z6704,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨(R Z3012 u106 106),(R Z7252 u44 44),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4124 u84 84)⟩,⟨⟨Z1046,(R Z5803 u112 112),Z1046,Z1046⟩,⟨(R Z2399 u106 106),(R Z6840 u68 68),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R (R Z3201 u30 30) u46 46),Z7596,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩,Z4326⟩,⟨⟨Z1393,Z6130,Z1393,Z1393⟩,⟨(R u113 Z2621 113),(R Z6979 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,Z7816,Z3380,Z3380⟩,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4652 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 Z1478 94),Z6186,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2678,(R (R Z7028 u44 44) u70 70),Z2678,Z2678⟩,Z3506⟩,⟨⟨(R u65 Z452 65),(R Z5267 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 Z1821 36),Z6546,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2881 u24 24),(R Z7159 u46 46),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5514 u90 90) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2146,(R Z6738 u68 68),Z2146,Z2146⟩,⟨Z3071,(R Z7286 u44 44),Z3071,Z3071⟩,(R Z4196 u84 84)⟩,⟨⟨(R u88 Z1156 88),(R Z5984 u68 68),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u49 Z2524 49),(R Z6882 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),Z7666,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4392 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4712 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6246,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2738 113),(R Z7048 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3578⟩,⟨⟨(R u79 Z557 79),(R Z5315 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1923,Z6596,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7185,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3826⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5564 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2240,(R (R Z6759 u44 44) u68 68),Z2240,Z2240⟩,⟨Z3109,Z7361,Z3109,Z3109⟩,(R (R Z4258 u86 86) u90 90)⟩,⟨⟨(R Z1282 u90 90),(R Z6030 u70 70),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2541,(R Z6904 u70 70),Z2541,Z2541⟩,⟨(R u63 Z3268 63),(R Z7754 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5113 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1629 u30 30),Z6312,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2776,Z7098,Z2776,Z2776⟩,Z3639⟩,⟨⟨(R u79 Z648 79),(R (R Z5345 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1975 u70 70),Z6672,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2961,(R Z7222 u44 44),Z2961,Z2961⟩,Z3868⟩,⟨⟨Z969,(R Z5725 u106 106),Z969,Z969⟩,⟨Z2343,(R Z6791 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z7451,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4300 u86 86) u112 112)⟩,⟨⟨Z1343,(R (R Z6088 u46 46) u70 70),Z1343,Z1343⟩,⟨(R u113 Z2573 113),(R Z6936 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R Z7792 u46 46),Z3320,Z3320⟩,Z4522⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5222 u84 84) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6448,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u63 Z2815 63),(R Z7133 u46 46),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2086,(R (R Z6714 u68 68) u70 70),Z2086,Z2086⟩,⟨(R (R Z3016 u90 90) u106 106),Z7256,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4132⟩,⟨⟨Z1065,(R (R Z5839 u106 106) u112 112),Z1065,Z1065⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6845 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3212 94),(R Z7626 u44 44),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4342 u106 106)⟩,⟨⟨Z1398,Z6138,Z1398,Z1398⟩,⟨(R u113 Z2632 113),(R (R Z6996 u44 44) u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R Z7836 u44 44),Z3420,Z3420⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4668 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1482 94),Z6200,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7033 u46 46) u70 70),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3528⟩,⟨⟨(R Z481 u12 12),(R Z5284 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1873,Z6558,Z1873,Z1873⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7166 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5534 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2189,(R (R Z6743 u44 44) u68 68),Z2189,Z2189⟩,⟨(R Z3092 u44 44),Z7290,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4212 u84 84)⟩,⟨⟨(R u88 (R u72 Z1216 72) 88),(R Z5996 u68 68),(R u88 (R u72 Z1216 72) 88),(R u88 (R u72 Z1216 72) 88)⟩,⟨(R u113 Z2528 113),(R Z6886 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),(R Z7682 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4406 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4728,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6260,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2745 113),Z7052,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3591⟩,⟨⟨(R u76 Z607 76),(R (R Z5327 u86 86) u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1934,(R Z6610 u44 44),Z1934,Z1934⟩,⟨(R u49 Z2926 49),Z7190,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3830⟩,⟨⟨Z924,(R Z5574 u90 90),Z924,Z924⟩,⟨Z2295,(R Z6763 u68 68),Z2295,Z2295⟩,⟨Z3113,(R Z7389 u44 44),Z3113,Z3113⟩,(R Z4268 u86 86)⟩,⟨⟨Z1287,(R Z6038 u70 70),Z1287,Z1287⟩,⟨(R u49 Z2545 49),(R Z6909 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),(R Z7761 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4480⟩⟩,⟨⟨⟨Z194,(R (R Z5196 u84 84) u86 86),Z194,Z194⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6340,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2781,Z7104,Z2781,Z2781⟩,Z3665⟩,⟨⟨Z669,(R Z5364 u86 86),Z669,Z669⟩,⟨(R Z2002 u40 40),(R Z6680 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2981,Z7228,Z2981,Z2981⟩,Z3876⟩,⟨⟨Z978,(R Z5736 u106 106),Z978,Z978⟩,⟨Z2382,(R Z6819 u68 68),Z2382,Z2382⟩,⟨(R u127 Z3152 127),(R Z7475 u46 46),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4308 u86 86)⟩,⟨⟨Z1366,(R Z6098 u70 70),Z1366,Z1366⟩,⟨(R u113 Z2577 113),(R Z6945 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,Z7796,Z3325,Z3325⟩,Z4532⟩⟩,⟨⟨⟨Z406,(R (R Z5229 u84 84) u90 90),Z406,Z406⟩,⟨(R Z1763 u106 106),Z6464,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2840 127),Z7137,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3710⟩,⟨⟨(R u15 Z732 15),(R Z5406 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2104,(R (R Z6722 u68 68) u70 70),Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z7262,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4153⟩,⟨⟨(R Z1074 u86 86),(R (R Z5849 u106 106) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6854 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3219 94),Z7643,(R u94 Z3219 94),(R u94 Z3219 94)⟩,(R Z4354 u112 112)⟩,⟨⟨Z1405,(R Z6150 u44 44),Z1405,Z1405⟩,⟨(R u113 Z2636 113),(R Z7000 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7841,Z3460,Z3460⟩,Z4613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z1426 76),Z6163,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u36 Z2655 36),(R Z7010 u70 70),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3491,(R Z7848 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z437 65),(R Z5241 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1791,Z6484,Z1791,Z1791⟩,⟨(R u127 Z2850 127),Z7144,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3724⟩,⟨⟨(R u79 Z750 79),(R Z5418 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2130 u106 106),(R (R Z6729 u68 68) u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),Z7271,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4176 u112 112)⟩,⟨⟨Z1095,(R Z5958 u68 68),Z1095,Z1095⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6873 u68 68),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3224,Z7650,Z3224,Z3224⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1493,Z6222,Z1493,Z1493⟩,⟨(R u49 Z2706 49),Z7038,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3542⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5308 u84 84) u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1896,Z6568,Z1896,Z1896⟩,⟨(R u88 Z2892 88),Z7171,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3774⟩,⟨⟨Z875,(R Z5540 u90 90),Z875,Z875⟩,⟨Z2217,(R Z6748 u68 68),Z2217,Z2217⟩,⟨Z3099,Z7320,Z3099,Z3099⟩,(R Z4236 u84 84)⟩,⟨⟨Z1235,(R Z6018 u68 68),Z1235,Z1235⟩,⟨(R u113 Z2533 113),(R (R Z6896 u44 44) u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R Z7736 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4428⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5069 u84 84) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6282,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2762,Z7067,Z2762,Z2762⟩,Z3617⟩,⟨⟨Z618,(R (R Z5334 u86 86) u90 90),Z618,Z618⟩,⟨(R u104 Z1953 104),Z6626,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2946 113),(R Z7198 u46 46),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3848⟩,⟨⟨Z940,(R Z5586 u90 90),Z940,Z940⟩,⟨Z2329,(R Z6776 u68 68),Z2329,Z2329⟩,⟨Z3118,Z7411,Z3118,Z3118⟩,(R Z4284 u86 86)⟩,⟨⟨Z1297,(R Z6062 u70 70),Z1297,Z1297⟩,⟨(R u49 Z2550 49),(R Z6915 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),Z7766,(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R Z4498 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5202 u84 84) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2801 u86 86),Z7112,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3680⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z5371 u86 86),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u104 Z2059 104),(R Z6692 u46 46),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2990,Z7236,Z2990,Z2990⟩,Z3884⟩,⟨⟨Z986,(R Z5796 u106 106),Z986,Z986⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6826 u68 68),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3177,Z7487,Z3177,Z3177⟩,Z4320⟩,⟨⟨Z1388,Z6112,Z1388,Z1388⟩,⟨(R u49 Z2597 49),(R Z6974 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R Z7813 u46 46),Z3372,Z3372⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1447,Z6172,Z1447,Z1447⟩,⟨(R u36 Z2666 36),(R (R Z7023 u46 46) u70 70),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3498,Z7852,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5264 u84 84) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1814 u100 100),Z6536,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2860,Z7150,Z2860,Z2860⟩,Z3739⟩,⟨⟨(R u15 Z761 15),Z5475,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,(R Z6733 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R Z7283 u44 44) u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R Z1151 u24 24),(R Z5968 u68 68),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u49 Z2514 49),(R (R Z6878 u46 46) u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),Z7657,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4380 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4704,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1536 94),Z6234,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2731 113),Z7044,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3561⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5312 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1919,(R Z6588 u46 46),Z1919,Z1919⟩,⟨(R u88 Z2900 88),Z7178,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3816⟩,⟨⟨Z889,(R Z5558 u90 90),Z889,Z889⟩,⟨Z2235,(R Z6754 u68 68),Z2235,Z2235⟩,⟨Z3106,Z7341,Z3106,Z3106⟩,(R Z4248 u84 84)⟩,⟨⟨Z1259,(R Z6026 u68 68),Z1259,Z1259⟩,⟨(R u113 Z2537 113),(R Z6900 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),Z7742,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5081 u86 86) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1606,Z6292,Z1606,Z1606⟩,⟨Z2773,Z7080,Z2773,Z2773⟩,Z3632⟩,⟨⟨(R u79 Z645 79),(R (R Z5339 u86 86) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 Z1962 104),(R Z6660 u46 46),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2955 113),Z7217,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3861⟩,⟨⟨(R Z965 u84 84),(R Z5718 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2340,(R Z6783 u68 68),Z2340,Z2340⟩,⟨Z3122,Z7432,Z3122,Z3122⟩,(R Z4294 u86 86)⟩,⟨⟨Z1304,(R Z6080 u70 70),Z1304,Z1304⟩,⟨(R u113 Z2570 113),(R Z6929 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,Z7786,Z3317,Z3317⟩,Z4512⟩⟩,⟨⟨⟨Z267,(R (R Z5206 u84 84) u86 86),Z267,Z267⟩,⟨(R u36 Z1723 36),(R Z6436 u46 46),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2805 u86 86),Z7128,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3686⟩,⟨⟨(R u94 Z707 94),(R Z5387 u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z6708,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R Z3013 u90 90),(R Z7253 u46 46),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4126 u86 86)⟩,⟨⟨Z1048,Z5814,Z1048,Z1048⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6842 u68 68),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z7601 u46 46),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩,Z4328⟩,⟨⟨Z1394,Z6132,Z1394,Z1394⟩,⟨(R u113 Z2622 113),(R Z6980 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,Z7817,Z3412,Z3412⟩,(R Z4593 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4656 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1479 94),Z6188,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2684,(R (R Z7029 u44 44) u70 70),Z2684,Z2684⟩,Z3517⟩,⟨⟨Z459,(R (R Z5281 u84 84) u112 112),Z459,Z459⟩,⟨(R u36 Z1822 36),Z6548,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7160,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5518 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2156,(R Z6739 u68 68),Z2156,Z2156⟩,⟨Z3073,(R Z7287 u46 46),Z3073,Z3073⟩,(R (R Z4200 u84 84) u90 90)⟩,⟨⟨(R u88 Z1159 88),(R Z5990 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u113 Z2525 113),(R Z6883 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),Z7677,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4394 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4716 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6248,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2739 113),(R Z7049 u46 46),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3579⟩,⟨⟨(R u76 Z594 76),(R Z5316 u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1924,Z6597,Z1924,Z1924⟩,⟨Z2912,Z7186,Z2912,Z2912⟩,Z3827⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5568 u90 90) u106 106) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2241,(R (R Z6760 u46 46) u68 68),Z2241,Z2241⟩,⟨Z3110,Z7369,Z3110,Z3110⟩,(R (R Z4259 u86 86) u90 90)⟩,⟨⟨(R Z1283 u90 90),(R Z6032 u70 70),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2542 49),(R Z6905 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R Z7755 u46 46),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5193 u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6316,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2777,Z7099,Z2777,Z2777⟩,Z3641⟩,⟨⟨(R u79 Z656 79),(R Z5346 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1977,(R (R Z6674 u44 44) u46 46),Z1977,Z1977⟩,⟨Z2965,Z7224,Z2965,Z2965⟩,Z3873⟩,⟨⟨Z972,(R Z5732 u106 106),Z972,Z972⟩,⟨Z2344,(R Z6792 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z7458,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4302 u86 86)⟩,⟨⟨Z1344,(R Z6090 u70 70),Z1344,Z1344⟩,⟨(R u113 Z2574 113),(R Z6937 u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3321,(R Z7793 u46 46),Z3321,Z3321⟩,Z4524⟩⟩,⟨⟨⟨Z272,(R (R Z5224 u84 84) u90 90),Z272,Z272⟩,⟨(R (R Z1760 u100 100) u106 106),Z6454,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u63 Z2826 63),Z7134,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3704⟩,⟨⟨(R u15 Z727 15),(R (R Z5400 u86 86) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2089,(R (R Z6716 u68 68) u70 70),Z2089,Z2089⟩,⟨(R (R Z3017 u90 90) u106 106),Z7257,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4140⟩,⟨⟨(R Z1070 u86 86),(R Z5840 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6846 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3213 94),(R Z7628 u46 46),(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R Z4344 u106 106)⟩,⟨⟨Z1399,Z6139,Z1399,Z1399⟩,⟨(R u113 Z2633 113),(R (R Z6997 u46 46) u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R Z7837 u46 46),Z3452,Z3452⟩,(R Z4605 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4672 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1483 94),Z6212,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7034 u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3534⟩,⟨⟨(R Z483 u12 12),(R (R Z5288 u84 84) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1879,Z6560,Z1879,Z1879⟩,⟨Z2886,(R Z7167 u46 46),Z2886,Z2886⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5535 u90 90) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2203,(R (R Z6744 u46 46) u68 68),Z2203,Z2203⟩,⟨(R Z3094 u44 44),Z7291,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4220 u84 84)⟩,⟨⟨(R u88 Z1217 88),(R Z6000 u68 68),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u113 Z2529 113),(R Z6888 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),(R Z7683 u46 46),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4408 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6272,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2750,Z7058,Z2750,Z2750⟩,Z3595⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R Z5329 u86 86) u90 90),(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1943,(R Z6612 u44 44),Z1943,Z1943⟩,⟨(R u49 Z2929 49),Z7192,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3831⟩,⟨⟨Z934,(R (R Z5577 u90 90) u112 112),Z934,Z934⟩,⟨Z2312,(R Z6764 u68 68),Z2312,Z2312⟩,⟨Z3114,(R Z7392 u46 46),Z3114,Z3114⟩,(R Z4270 u86 86)⟩,⟨⟨Z1290,(R Z6040 u70 70),Z1290,Z1290⟩,⟨(R u49 Z2546 49),(R Z6911 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z7762 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4484⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5197 u84 84) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6344,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2787,Z7105,Z2787,Z2787⟩,Z3666⟩,⟨⟨Z671,(R Z5365 u86 86),Z671,Z671⟩,⟨(R u104 Z2004 104),(R Z6682 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2984,Z7229,Z2984,Z2984⟩,Z3879⟩,⟨⟨Z979,(R Z5737 u106 106),Z979,Z979⟩,⟨Z2383,(R Z6820 u68 68),Z2383,Z2383⟩,⟨(R u127 Z3153 127),Z7476,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4312 u86 86)⟩,⟨⟨Z1369,(R Z6100 u70 70),Z1369,Z1369⟩,⟨Z2593,(R (R Z6967 u46 46) u70 70),Z2593,Z2593⟩,⟨Z3326,(R Z7804 u46 46),Z3326,Z3326⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1765,Z6472,Z1765,Z1765⟩,⟨(R u127 Z2841 127),(R Z7140 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3716⟩,⟨⟨(R u15 Z735 15),(R (R Z5408 u86 86) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2105,(R (R Z6723 u68 68) u70 70),Z2105,Z2105⟩,⟨(R u63 Z3037 63),Z7263,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4156⟩,⟨⟨Z1075,(R Z5851 u106 106),Z1075,Z1075⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6855 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,Z7644,Z3220,Z3220⟩,(R Z4356 u112 112)⟩,⟨⟨Z1407,(R Z6152 u44 44),Z1407,Z1407⟩,⟨Z2645,(R (R Z7004 u44 44) u70 70),Z2645,Z2645⟩,⟨Z3465,(R (R Z7843 u44 44) u46 46),Z3465,Z3465⟩,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4634 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z1430 76),Z6164,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2656,(R (R Z7012 u46 46) u70 70),Z2656,Z2656⟩,⟨Z3493,(R Z7849 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z440 65),(R Z5245 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1809,Z6488,Z1809,Z1809⟩,⟨(R u127 Z2852 127),(R Z7147 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3733⟩,⟨⟨(R u79 Z752 79),(R (R Z5427 u90 90) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2131 u106 106),(R (R Z6730 u68 68) u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7279 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4180⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R Z5960 u68 68),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6875 u44 44) u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),Z7651,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4372 u90 90)⟩⟩,⟨⟨⟨Z35,Z4692,Z35,Z35⟩,⟨Z1499,Z6224,Z1499,Z1499⟩,⟨(R u49 Z2707 49),Z7040,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩,⟨⟨Z512,(R (R Z5309 u84 84) u112 112),Z512,Z512⟩,⟨Z1897,Z6572,Z1897,Z1897⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7172,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3794⟩,⟨⟨Z885,(R (R Z5552 u90 90) u106 106),Z885,Z885⟩,⟨Z2219,(R Z6749 u68 68),Z2219,Z2219⟩,⟨Z3100,Z7333,Z3100,Z3100⟩,(R (R Z4238 u84 84) u112 112)⟩,⟨⟨Z1236,(R Z6020 u68 68),Z1236,Z1236⟩,⟨(R u113 Z2534 113),(R (R Z6897 u46 46) u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),(R Z7737 u46 46),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4436⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5071 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6286,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2767,Z7069,Z2767,Z2767⟩,Z3618⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5336 u86 86) u90 90) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1955,Z6628,Z1955,Z1955⟩,⟨(R u113 Z2947 113),Z7199,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3854⟩,⟨⟨Z941,Z5599,Z941,Z941⟩,⟨Z2330,(R Z6777 u68 68),Z2330,Z2330⟩,⟨Z3119,(R Z7419 u46 46),Z3119,Z3119⟩,(R (R Z4286 u86 86) u106 106)⟩,⟨⟨Z1298,(R Z6064 u70 70),Z1298,Z1298⟩,⟨(R u49 Z2551 49),(R Z6916 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),Z7767,(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R Z4500 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5203 u84 84) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6416,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2802 u86 86),Z7115,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3682⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z5383 u86 86) u106 106),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u104 (R u72 Z2060 72) 104),(R Z6696 u46 46),(R u104 (R u72 Z2060 72) 104),(R u104 (R u72 Z2060 72) 104)⟩,⟨Z2992,Z7248,Z2992,Z2992⟩,Z3885⟩,⟨⟨Z990,(R Z5797 u106 106),Z990,Z990⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6827 u68 68),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3198 u46 46),Z7488,(R Z3198 u46 46),(R Z3198 u46 46)⟩,Z4322⟩,⟨⟨Z1390,Z6120,Z1390,Z1390⟩,⟨(R u49 Z2598 49),(R (R Z6977 u44 44) u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R Z7814 u46 46),Z3375,Z3375⟩,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4648,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1470 u30 30),Z6176,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u36 Z2667 36),(R Z7024 u70 70),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3500⟩,⟨⟨(R u65 Z449 65),(R Z5265 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1815 u100 100),Z6538,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2870,Z7151,Z2870,Z2870⟩,Z3756⟩,⟨⟨(R u15 Z762 15),(R Z5509 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2144,(R Z6735 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R Z7284 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4192 u84 84) u86 86)⟩,⟨⟨(R Z1153 u24 24),(R Z5972 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2515 49),(R (R Z6880 u46 46) u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),Z7659,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4388 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1542 94),Z6242,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2732 113),Z7045,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3572⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5313 u86 86) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1920,Z6590,Z1920,Z1920⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7179,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3817⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5562 u90 90) u112 112),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2236,(R Z6755 u68 68),Z2236,Z2236⟩,⟨Z3107,Z7342,Z3107,Z3107⟩,(R Z4252 u84 84)⟩,⟨⟨Z1260,(R Z6027 u68 68),Z1260,Z1260⟩,⟨(R u113 Z2538 113),(R Z6901 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R Z7744 u46 46),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5084 u86 86) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6304,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2774,Z7081,Z2774,Z2774⟩,Z3635⟩,⟨⟨(R u79 Z646 79),(R Z5340 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z1964 104),Z6664,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2956 113),Z7218,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3864⟩,⟨⟨(R Z966 u84 84),Z5719,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2341,(R Z6784 u68 68),Z2341,Z2341⟩,⟨Z3123,Z7444,Z3123,Z3123⟩,(R Z4296 u86 86)⟩,⟨⟨Z1308,(R (R Z6082 u44 44) u70 70),Z1308,Z1308⟩,⟨(R u113 Z2571 113),(R Z6931 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3318,(R Z7788 u44 44),Z3318,Z3318⟩,Z4518⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5207 u84 84) u86 86),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1737,Z6440,Z1737,Z1737⟩,⟨Z2806,Z7129,Z2806,Z2806⟩,Z3697⟩,⟨⟨(R u94 Z716 94),(R Z5391 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2083,Z6712,Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u106 106),Z7254,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4128 u86 86)⟩,⟨⟨Z1063,(R Z5817 u106 106),Z1063,Z1063⟩,⟨Z2401,(R (R Z6843 u44 44) u68 68),Z2401,Z2401⟩,⟨Z3209,Z7604,Z3209,Z3209⟩,Z4336⟩,⟨⟨Z1395,Z6136,Z1395,Z1395⟩,⟨(R u113 Z2623 113),(R Z6981 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R (R Z7833 u44 44) u46 46),Z3417,Z3417⟩,(R Z4596 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4660 u106 106) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1480 94),Z6194,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2694 u100 100),(R (R Z7030 u44 44) u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3524⟩,⟨⟨Z478,(R Z5282 u84 84),Z478,Z478⟩,⟨(R u36 Z1828 36),(R Z6552 u44 44),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7161,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5530 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6740 u68 68),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3082,(R Z7288 u46 46),Z3082,Z3082⟩,(R Z4204 u84 84)⟩,⟨⟨(R u88 Z1162 88),(R Z5992 u68 68),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2526 113),(R Z6884 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R Z7679 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4396 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4720 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6254,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2743 113),Z7050,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3585⟩,⟨⟨(R u76 Z595 76),(R Z5321 u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1930,Z6599,Z1930,Z1930⟩,⟨(R u49 Z2920 49),Z7187,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3828⟩,⟨⟨Z917,(R (R Z5570 u90 90) u106 106),Z917,Z917⟩,⟨(R u76 Z2278 76),(R Z6761 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3111,Z7376,Z3111,Z3111⟩,(R Z4262 u86 86)⟩,⟨⟨(R Z1285 u90 90),(R Z6034 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2543 49),(R Z6907 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),Z7756,(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6330 u44 44),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2778,(R Z7102 u44 44),Z2778,Z2778⟩,Z3642⟩,⟨⟨(R u79 Z658 79),(R (R Z5348 u86 86) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1989,(R (R Z6676 u44 44) u46 46),Z1989,Z1989⟩,⟨Z2977,Z7225,Z2977,Z2977⟩,Z3874⟩,⟨⟨Z973,(R (R Z5734 u106 106) u112 112),Z973,Z973⟩,⟨Z2345,(R Z6815 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z7459,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4304 u86 86)⟩,⟨⟨Z1345,(R Z6092 u70 70),Z1345,Z1345⟩,⟨(R u113 Z2575 113),(R (R Z6941 u44 44) u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3323,Z7794,Z3323,Z3323⟩,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R Z273 u8 8),(R (R Z5227 u84 84) u90 90),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1761 u100 100),Z6456,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2834 127),Z7135,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3706⟩,⟨⟨(R u15 Z728 15),(R (R Z5404 u86 86) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2090,(R (R Z6719 u68 68) u70 70),Z2090,Z2090⟩,⟨Z3018,(R Z7260 u44 44),Z3018,Z3018⟩,Z4144⟩,⟨⟨(R Z1071 u86 86),(R (R Z5847 u106 106) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6847 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3216 94),Z7631,(R u94 Z3216 94),(R u94 Z3216 94)⟩,Z4348⟩,⟨⟨Z1401,Z6140,Z1401,Z1401⟩,⟨(R u113 Z2634 113),(R Z6998 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7838 u46 46),Z3456,Z3456⟩,(R Z4608 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4676,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1490,(R Z6214 u44 44),Z1490,Z1490⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7035 u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3536⟩,⟨⟨Z484,(R Z5290 u84 84),Z484,Z484⟩,⟨Z1886,Z6562,Z1886,Z1886⟩,⟨(R u104 Z2888 104),(R Z7168 u46 46),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5536 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2204,(R Z6745 u68 68),Z2204,Z2204⟩,⟨(R Z3095 u44 44),Z7292,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4224 u84 84)⟩,⟨⟨(R u88 (R u72 Z1218 72) 88),(R Z6008 u68 68),(R u88 (R u72 Z1218 72) 88),(R u88 (R u72 Z1218 72) 88)⟩,⟨(R u113 Z2530 113),(R Z6892 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z7685,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5057 u84 84) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6274 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2753,Z7062,Z2753,Z2753⟩,Z3613⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R Z5331 u86 86) u90 90),(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6616 u46 46),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u49 Z2932 49),Z7193,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3832⟩,⟨⟨Z935,(R (R Z5581 u90 90) u112 112),Z935,Z935⟩,⟨(R Z2318 u46 46),(R Z6767 u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3115,Z7395,Z3115,Z3115⟩,(R Z4272 u86 86)⟩,⟨⟨Z1291,(R Z6042 u70 70),Z1291,Z1291⟩,⟨(R u49 Z2547 49),(R (R Z6912 u44 44) u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),(R Z7763 u46 46),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5199 u84 84) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6348,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2790,Z7106,Z2790,Z2790⟩,Z3668⟩,⟨⟨Z676,(R (R Z5366 u86 86) u106 106),Z676,Z676⟩,⟨(R u104 Z2006 104),(R Z6686 u44 44),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2986,(R Z7233 u44 44),Z2986,Z2986⟩,Z3880⟩,⟨⟨Z980,(R Z5747 u112 112),Z980,Z980⟩,⟨Z2384,(R Z6823 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3154 127),(R Z7481 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4314 u90 90)⟩,⟨⟨Z1375,Z6104,Z1375,Z1375⟩,⟨Z2594,(R Z6970 u70 70),Z2594,Z2594⟩,⟨Z3328,Z7806,Z3328,Z3328⟩,(R Z4538 u112 112)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z5233 u84 84) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u36 Z1770 36),(R Z6474 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2846 127),(R Z7141 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3718⟩,⟨⟨(R u15 Z741 15),(R (R Z5412 u86 86) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2107,(R (R (R Z6726 u44 44) u68 68) u70 70),Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z7264,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4164 u106 106)⟩,⟨⟨Z1082,(R Z5869 u112 112),Z1082,Z1082⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6861 u68 68),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u94 Z3221 94),Z7646,(R u94 Z3221 94),(R u94 Z3221 94)⟩,Z4360⟩,⟨⟨Z1409,(R Z6156 u46 46),Z1409,Z1409⟩,⟨Z2647,(R Z7006 u70 70),Z2647,Z2647⟩,⟨Z3467,(R (R Z7844 u44 44) u46 46),Z3467,Z3467⟩,Z4620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21660 ok21660)
