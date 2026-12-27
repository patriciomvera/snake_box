import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 7674728341350577111096) (lf 57349)) (node (lf 127005875364007) (lf 9298167937122211463254) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858267791) (lf 945860937456959544) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 7674692292762348781588) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269899) (lf 117658213859356) (lf 9002947967751213940810) (lf 1269899)) (node (lf 59927477723173) (lf 765693306889125908) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995510293) (lf 108858631249990) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 6936804524210208047140) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 102266124582956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852236837) (lf 105014367191076) (lf 7852236837) (lf 7852236837)) (node (lf 1810525) (lf 6936642379230459625480) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 909818391442309158) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 1736788) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332482716) (lf 1098983323848310826) (lf 103916332482716) (lf 103916332482716)) (node (lf 1594336947366314084) (lf 990866691792273416) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3506479) (lf 1098981670956531760) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 990893080071340088) (lf 4630585349)) (node (lf 57728185999399) (lf 860277697908342792) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 1004411581171810364) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541456) (lf 909808495837659156) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 85771571773572) (lf 8265105201110486532124) (lf 85771571773572) (lf 85771571773572)) (node (lf 1071961176664260774) (lf 1004413777510744084) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295802005) (lf 111057922941002) (lf 14295802005) (lf 14295802005)) (node (lf 1153058410315284664) (lf 7674728330355460833316) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1499287) (lf 9150539918246993887276) (lf 1499287) (lf 1499287)) (node (lf 135801968418983) (lf 860290894061338662) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 738665112927502344) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 93465468076074) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 123159932829786) (lf 221199) (lf 221199)) (node (lf 125358554259588) (lf 114362027737136) (lf 125358554259588) (lf 125358554259588)) (node (lf 7852564549) (lf 738671709997269012) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 945870276460675120) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 7822194185559232315408) (lf 909830485801779260) (lf 1543577607)) (node (lf 828755251310133384) (lf 1004406080123928584) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131956429430928) (lf 891820484734795844) (lf 131956429430928) (lf 131956429430928)) (node (lf 16846315731) (lf 747687701318516772) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 113260972589096) (lf 13892706439) (lf 13892706439)) (node (lf 11216124826914660876304) (lf 860278799299035172) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116164759) (lf 115461539561554) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 9002947946860493013028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416360585) (lf 116559910174766) (lf 12416360585) (lf 12416360585)) (node (lf 33539064487979) (lf 990896932522786854) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 882780298319101960) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293449) (lf 9002893906963499352106) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627507527822) (lf 131955623329876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865442438) (lf 860288695843356722) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781927) (lf 882786895388868628) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 9002839868166017318962) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188959098322862084) (lf 131951059927056) (lf 909834883848290372) (lf 1188959098322862084)) (node (lf 129204361715851) (lf 1004423672310235144) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953375891) (lf 107759388057668) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205973) (lf 909817289648767012) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 936836693155233928) (lf 8265069178910537269288) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825623077) (lf 891817740586237988) (lf 3825623077) (lf 3825623077)) (node (lf 104576584825608357357895706) (lf 1098999263142862940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 1098969576328527910) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550643867) (lf 123157516910646) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 882810541734133802) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695248) (lf 9002839845076273135624) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3195173) (lf 882806686598234160) (lf 3195173) (lf 3195173))) (node (node (lf 94569275629700) (lf 8855392031758801862734) (lf 94569275629700) (lf 94569275629700)) (node (lf 6241738821) (lf 105015306715186) (lf 6241738821) (lf 6241738821)) (node (lf 16040943787) (lf 801722104512135188) (lf 16040943787) (lf 16040943787)) (node (lf 3244381) (lf 9002947954557074407474) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 882806689282687032) (lf 155659)) (node (lf 1035923583082487942) (lf 9298240000213807661152) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131405532717199) (lf 105015709335608) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 9002857866071852417044) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 136349911810076) (lf 1098989367538319434) (lf 13624270987)) (node (lf 12684992677) (lf 801722103908155412) (lf 12684992677) (lf 12684992677)) (node (lf 14295916741) (lf 1098987173548294214) (lf 14295916741) (lf 14295916741)) (node (lf 9150697582724241866934) (lf 828752498369429540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704491029) (lf 131952938975276) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 1098968476817285156) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 666607518889443336) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 990883184466690086) (lf 1958079) (lf 1958079))) (node (node (lf 10805813397) (lf 1966192) (lf 10805813397) (lf 10805813397)) (node (lf 138551150084252) (lf 105015708942384) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925351) (lf 1098953083654602760) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 945863679390810160) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122437) (lf 3383707) (lf 1098979471933636664) (lf 1122437)) (node (lf 57727649128485) (lf 1004393985495842824) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965201) (lf 1004418178241675324) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541456) (lf 936830093333495828) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 94568470151300) (lf 94569274638376) (lf 94568470151300) (lf 94568470151300)) (node (lf 26941189365801) (lf 945837291984273428) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206549) (lf 1099000918181838922) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255135803) (lf 882795694166409252) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 8855446056262632734764) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 882796792805621798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 6936723444023752441864) (lf 8389369885) (lf 8389369885)) (node (lf 1157563659344281824) (lf 6936804527508742930474) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1319055) (lf 136354475212896) (lf 1319055) (lf 1319055)) (node (lf 1468229559387799623) (lf 115455096930352) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16443547813) (lf 7231871355800711905300) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 1098992666072973360) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 100065222246416) (lf 936852083566051388) (lf 9597689991)) (node (lf 101166412513416) (lf 891817738707189768) (lf 101166412513416) (lf 101166412513416)) (node (lf 63228026216531) (lf 936856487451033668) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 747687705076613156) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 123156577386536) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959840787) (lf 105014366699556) (lf 3959840787) (lf 3959840787)) (node (lf 1761493) (lf 115455969452114) (lf 1761493) (lf 1761493)) (node (lf 114852675792889672658288700) (lf 9003001990056021557284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319049) (lf 136351119769646) (lf 1319049) (lf 1319049)) (node (lf 103916399648939) (lf 122606687420454) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 74774038839304) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3457297) (lf 936842188229836842) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 123159664394326) (lf 1319069) (lf 1319069)) (node (lf 50033081278475) (lf 1004406082942500914) (lf 50033081278475) (lf 50033081278475)) (node (lf 66527500754985) (lf 945837291111579668) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162451) (lf 846774593460338738) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188972292932182020) (lf 92369446043676) (lf 8117513256112264724548) (lf 1188972292932182020)) (node (lf 1053944578930204810) (lf 74774039224328) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 981902380739747986) (lf 1099000917779185732) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1135043461982863572) (lf 90166933192740) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3422724115) (lf 8265123222106065813544) (lf 3422724115) (lf 3422724115)) (node (lf 4094058517) (lf 909817291058266148) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139083) (lf 14966161512) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 9002812839971183280166) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 116560447045686) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 891806191083634730) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450596896) (lf 7674692286165279014920) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162407) (lf 945857082320945200) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 8265105231896812109908) (lf 1368103) (lf 1368103)) (node (lf 7315529797) (lf 860290895269298232) (lf 7315529797) (lf 7315529797)) (node (lf 1126030764498567338) (lf 7231952420594004721684) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440993) (lf 9003001997752602951730) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 8117477220718175928376) (lf 1204357)) (node (lf 26940786663461) (lf 122606687084582) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297806) (lf 122607895412792) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 8117450179329202356244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537279627) (lf 119857237147676) (lf 9003002014245277368400) (lf 10537279627)) (node (lf 91277957943850287122169870) (lf 860290892853379092) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206611) (lf 1004417079669555274) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515448) (lf 7305757420083579682852) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108525670547) (lf 116559775957036) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 1004396186532397094) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 738665108900970504) (lf 8389369947) (lf 8389369947)) (node (lf 8658067577) (lf 1098969576328986662) (lf 8658067577) (lf 8658067577))) (node (node (lf 12684861589) (lf 117661971955796) (lf 12684861589) (lf 12684861589)) (node (lf 1564859) (lf 107764957872176) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 6936714443421567451156) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 1098986069003108400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 85771570872336) (lf 8117450201319434911804) (lf 1220741)) (node (lf 31339370061833) (lf 74773166424072) (lf 31339370061833) (lf 31339370061833)) (node (lf 123709085573265) (lf 105015977771068) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 945837292588253204) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 8855211866882985787432) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688745) (lf 1004423673115541524) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426781003847) (lf 1004423677142073424) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980598971) (lf 7674755351953225105444) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416376981) (lf 9298276000423524368428) (lf 12416376981) (lf 12416376981)) (node (lf 66524279136297) (lf 909832139229970470) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977949) (lf 747672312182259720) (lf 123709890977949) (lf 123709890977949)) (node (lf 3219847) (lf 7674692304856976687146) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 138555109113976) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511622) (lf 12818645040) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7986815079) (lf 6789167512429386874900) (lf 7986815079) (lf 7986815079)) (node (lf 3227975) (lf 120953259130928) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 990895279094595644) (lf 11208351879)) (node (lf 10994736874783114616842) (lf 909801897895477256) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12470512451469814947858) (lf 1004418178778546244) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8121131093) (lf 7674611236765148987428) (lf 8121131093) (lf 8121131093))) (node (node (lf 10035389090458612408334) (lf 113260972589096) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 133602945163411) (lf 860288694903832612) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843413) (lf 1099000918718709842) (lf 1843413) (lf 1843413)) (node (lf 139105067245757) (lf 6936741474914936373286) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269787) (lf 8855446057362144362542) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 1098983323579875366) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 9002812823478508863496) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 846774590507466800) (lf 3326229) (lf 3326229))) (node (node (lf 1843361) (lf 131956025983066) (lf 1843361) (lf 1843361)) (node (lf 128657491869899) (lf 891817741525762098) (lf 128657491869899) (lf 128657491869899)) (node (lf 13282196222757368004648) (lf 1098959680723877908) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293523) (lf 882803390479368242) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9731907717) (lf 94568469331996) (lf 9003002007648207601732) (lf 9731907717)) (node (lf 33538393350187) (lf 1099000913752653832) (lf 33538393350187) (lf 33538393350187)) (node (lf 1744981) (lf 936857580520210502) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 6936777502612443775012) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 9298167911833444024360) (lf 10403094675) (lf 10403094675)) (node (lf 7852154901) (lf 945860936114782244) (lf 7852154901) (lf 7852154901)) (node (lf 120410684874907) (lf 134153237332076) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 7231970444888118886438) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 123157785346106) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 936842187357421610) (lf 4094009373) (lf 4094009373)) (node (lf 17248821457) (lf 7674728314962298044424) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 1098979471933243440) (lf 3326247) (lf 3326247))) (node (node (lf 10847144912192706764806) (lf 9150566961834990714964) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1695823) (lf 1004410481391730744) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 7748461254658811691028) (lf 8389501029) (lf 8389501029)) (node (lf 3539297) (lf 7231970454783723536440) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 80273610948740) (lf 3187075) (lf 936849884542795832) (lf 80273610948740)) (node (lf 31339370061863) (lf 12818677855) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223439) (lf 882808887433527356) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695729) (lf 9002902902068126203924) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11611021445) (lf 138548935098396) (lf 9003002015344788996178) (lf 11611021445)) (node (lf 131403384971431) (lf 1004410478975811604) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804037) (lf 111063493050442) (lf 14832804037) (lf 14832804037)) (node (lf 17249018101) (lf 846766896878944292) (lf 17249018101) (lf 17249018101))) (node (node (lf 954848892909928580) (lf 8265069181109560524844) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669491) (lf 801731999512805414) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 7231862342004387381256) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 882798990016774186) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 136353669906516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221260487139332) (lf 108858027065392) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7047258149) (lf 7674584206371291693076) (lf 7047258149) (lf 7047258149)) (node (lf 3440955) (lf 936859778536783920) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 8264898028930557345808) (lf 7674737350748855124028) (lf 13221666949)) (node (lf 101716168335525) (lf 860288693024784392) (lf 101716168335525) (lf 101716168335525)) (node (lf 123159329751184) (lf 1098983325056270396) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662547) (lf 9003001981259928535060) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 8264925063722461151272) (lf 13892722831) (lf 13892722831)) (node (lf 62125695672337) (lf 81371108990996) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577650899) (lf 122609506025552) (lf 16577650899) (lf 16577650899)) (node (lf 16846250171) (lf 9002920925262728740900) (lf 16846250171) (lf 16846250171))) (node (node (lf 1515671) (lf 8043618181331607306286) (lf 1515671) (lf 1515671)) (node (lf 16711622839) (lf 936839988334166054) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 765686710691774472) (lf 139103322218709) (lf 139103322218709)) (node (lf 3350935) (lf 9002857878166480322602) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 131955220676686) (lf 1564823) (lf 1564823)) (node (lf 126458200178887) (lf 14966161456) (lf 126458200178887) (lf 126458200178887)) (node (lf 6912794663) (lf 9002776801278559600660) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 134148204068912) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 1098981670956892220) (lf 13356032135)) (node (lf 129204361732267) (lf 945830694914506760) (lf 129204361732267) (lf 129204361732267)) (node (lf 118211795902611) (lf 107764958167108) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 828752495148138532) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10805715081) (lf 123156577386536) (lf 10805715081) (lf 10805715081)) (node (lf 133053122240658) (lf 1004406082002976804) (lf 133053122240658) (lf 133053122240658)) (node (lf 1794139) (lf 120959097733212) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 882796790993518630) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107144219) (lf 113261912113206) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 860285396771553322) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 7674674271766769500168) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 97863514603568) (lf 3522845) (lf 3522845))) (node (node (lf 10773348923201055662084) (lf 136355548954736) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1053962173398212746) (lf 990896933328093234) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742795) (lf 7305712375291212873748) (lf 7315742795) (lf 7315742795)) (node (lf 3359067) (lf 9002920932959310135346) (lf 3359067) (lf 3359067)))) (node (node (node (lf 756683911430455428) (lf 102265050841116) (lf 9003002008747719229510) (lf 756683911430455428)) (node (lf 59927477723179) (lf 860278798225293332) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 990900782491205702) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 8117369123332002562084) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 95669054717996) (lf 14161207443) (lf 14161207443)) (node (lf 3825508373) (lf 990882084351082532) (lf 3825508373) (lf 3825508373)) (node (lf 8191345281055680184474) (lf 6124985639985762959368) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 7748515307749944885286) (lf 2056439) (lf 2056439))) (node (node (lf 10478164998020239958042) (lf 113262180548666) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399599773) (lf 93465468461098) (lf 103916399599773) (lf 103916399599773)) (node (lf 942181) (lf 7674755336560062316552) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 936852081955274800) (lf 3309867) (lf 3309867))) (node (node (lf 100616656707719) (lf 8265123247394833252438) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300615) (lf 909832140437930040) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 9002839851673342902292) (lf 7584211023) (lf 7584211023)) (node (lf 3342691) (lf 846777891995222072) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 7748515317645549535288) (lf 155653)) (node (lf 127005338427527) (lf 9298167939321234718810) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405666967695) (lf 1004418177973239864) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 8117414150532183326740) (lf 16175194319) (lf 16175194319))) (node (node (lf 1400971) (lf 119857237147676) (lf 945866979402203210) (lf 1400971)) (node (lf 103915460059301) (lf 105013292957716) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327672045589) (lf 108864469827654) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 7453313358275015016484) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 7822257251347178405932) (lf 1220629) (lf 1220629)) (node (lf 7852236821) (lf 90167202013220) (lf 7852236821) (lf 7852236821)) (node (lf 53332555817045) (lf 7231790284410349322248) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 936839988938145830) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 1753174) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551150198956) (lf 1099000916034355242) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892581) (lf 9003001974662858768392) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 891820483057057840) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 990893080339775544) (lf 2483200005)) (node (lf 57727112241161) (lf 738665112055087112) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 909830485197799484) (lf 62127843434513) (lf 62127843434513)) (node (lf 17181843694) (lf 9002920916466635718676) (lf 17181843694) (lf 17181843694))) (node (node (lf 94567664795780) (lf 8265123215508996046876) (lf 94567664795780) (lf 94567664795780)) (node (lf 1071961176664260750) (lf 936830092729516052) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416725) (lf 122609103372362) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 7748515306650433257508) (lf 2056315) (lf 2056315))) (node (node (lf 1761431) (lf 9298113870836938735660) (lf 1761431) (lf 1761431)) (node (lf 7010591510958326464662) (lf 846767995786592294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 9002749773083725561864) (lf 8389369941) (lf 8389369941)) (node (lf 17249018097) (lf 93465736511530) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 136354072559706) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125358554259588) (lf 114355585286192) (lf 125358554259588) (lf 125358554259588)) (node (lf 7852564517) (lf 9002749779680795328532) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 990906273405468720) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 8264916043329066860560) (lf 909830486070214716) (lf 2617319431)) (node (lf 101166412513444) (lf 882810539452432392) (lf 101166412513444) (lf 101166412513444)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 6789149506826970382372) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 116559507521576) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 1004393987374891044) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 115455701016658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 9002956954059747770404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220745) (lf 117659421818926) (lf 1220745) (lf 1220745)) (node (lf 94902964506261946789871642) (lf 1004423674323501094) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1008927827197329564) (lf 936823494652854280) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326217) (lf 891806191956049962) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 136353669906516) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1004403883919212594) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 891794094777827348) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 7231970451485188653106) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9740061023700435124228) (lf 7822347307946563190800) (lf 8117504248913009967172) (lf 9740061023700435124228)) (node (lf 837765199746654346) (lf 105012488110088) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 133605092909203) (lf 122608700719172) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 936838887815643172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1204243) (lf 8855364989270316662824) (lf 1204243) (lf 1204243)) (node (lf 3825623061) (lf 891802892548751396) (lf 3825623061) (lf 3825623061)) (node (lf 121510733439179) (lf 1099000919389798492) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 6936777503711955402790) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698127515) (lf 131953610063926) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 882798991828877354) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600452128) (lf 7231970428395444469768) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227941) (lf 891813885987192880) (lf 3227941) (lf 3227941))) (node (node (lf 1026915284316102788) (lf 8043744299713359953998) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7315480645) (lf 122607492759602) (lf 7315480645) (lf 7315480645)) (node (lf 16846250187) (lf 801722104780570644) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 9002956961756329164850) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1161938600137375748) (lf 3482023) (lf 9002893914660080746552) (lf 1161938600137375748)) (node (lf 1035927981128999046) (lf 9298276029010826690656) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405532684431) (lf 101162049855544) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 7453367392674450538516) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 138548935098396) (lf 8117513262709334491216) (lf 11476885643)) (node (lf 103365704237220) (lf 1004400583371014164) (lf 103365704237220) (lf 103365704237220)) (node (lf 16443416787) (lf 1098987168514957382) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 828752498637864996) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 136350985551916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 1099000915631702052) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869909) (lf 9002677715489687502856) (lf 6241869909) (lf 6241869909)) (node (lf 1827007) (lf 990883184735125542) (lf 1827007) (lf 1827007))) (node (node (lf 121506840682645) (lf 2031736) (lf 121506840682645) (lf 121506840682645)) (node (lf 516155) (lf 122607894986800) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 738671705970737172) (lf 1990887) (lf 1990887)) (node (lf 3522869) (lf 990899676335603760) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 1098979471933669432) (lf 10000343173)) (node (lf 31338833158153) (lf 860280996443275272) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192721) (lf 990896933999181884) (lf 62128917192721) (lf 62128917192721)) (node (lf 17181843664) (lf 936830093601931284) (lf 17181843664) (lf 17181843664))) (node (node (lf 1171471) (lf 94569274638376) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 1004418175557320724) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470204565) (lf 945870277333106768) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 9002893903664964468772) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 9298167914032467279916) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 1004410480183771174) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983196) (lf 7231871349203642138632) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3162371) (lf 828755797172748330) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 138553498501216) (lf 1564833) (lf 1564833)) (node (lf 1468220762757849094) (lf 122609640030256) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15369543845) (lf 7748380189865518874644) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 990907372917112880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 102264245534736) (lf 936852083834486844) (lf 10134560903)) (node (lf 101166412497032) (lf 891787499385962504) (lf 101166412497032) (lf 101166412497032)) (node (lf 50033618214931) (lf 936856481008582724) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306159701) (lf 747687705345048612) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 26940249612297) (lf 131952670539816) (lf 26940249612297) (lf 26940249612297)) (node (lf 63225878437907) (lf 122606552743972) (lf 63225878437907) (lf 63225878437907)) (node (lf 16711950551) (lf 122609640243282) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792889672121417788) (lf 90167202086948) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1515681) (lf 138550143057966) (lf 1515681) (lf 1515681)) (node (lf 103916399648923) (lf 105014501408806) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232471708) (lf 1098953083654111240) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3490065) (lf 93465736970282) (lf 3490065) (lf 3490065))) (node (node (lf 10805813393) (lf 131955757547606) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519692063694858) (lf 882810542271004722) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 66528037642281) (lf 990873288056373268) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195219) (lf 846774593728774194) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9731907719) (lf 92369446043676) (lf 945863680867319876) (lf 9731907719)) (node (lf 1053944579064422538) (lf 122604674187272) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1089988771796639890) (lf 909835989198389318) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1117027414004498644) (lf 90167201628196) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5570207763) (lf 8855419032465845207080) (lf 5570207763) (lf 5570207763)) (node (lf 7852236851) (lf 1004413778584485924) (lf 7852236851) (lf 7852236851)) (node (lf 121510733373595) (lf 134153237332072) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 6936804525309719674918) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 131953610063926) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 1004411579963850794) (lf 8389107771) (lf 8389107771)) (node (lf 15101305041) (lf 8117414143935113560072) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 990893079265738800) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 8855401042256591503444) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315628113) (lf 1004406083345154104) (lf 7315628113) (lf 7315628113)) (node (lf 8389533805) (lf 7305739396888977145876) (lf 8389533805) (lf 8389533805)) (node (lf 3473761) (lf 97863783481394) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 909828287046959160) (lf 1138823)) (node (lf 31338833174565) (lf 107764958093380) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 1098983324787834936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 882786897804951572) (lf 1974385) (lf 1974385))) (node (node (lf 11611021451) (lf 123155772080156) (lf 1098992666073170000) (lf 11611021451)) (node (lf 91277957943850287122137102) (lf 1004406080929234964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 945866978798223434) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130805) (lf 7453331372673524531236) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537312389) (lf 119858310889516) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 105014500917286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241869853) (lf 6567779555349635563528) (lf 6241869853) (lf 6241869853)) (node (lf 8658067569) (lf 1098969576329019430) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832345237) (lf 119860995244116) (lf 14832345237) (lf 14832345237)) (node (lf 1564855) (lf 107758515421232) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 7231862348601457147924) (lf 7315726437) (lf 7315726437)) (node (lf 3506487) (lf 936857579513495600) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1351813) (lf 92368640737296) (lf 882808888037507132) (lf 1351813)) (node (lf 57728186064937) (lf 122604673695752) (lf 57728186064937) (lf 57728186064937)) (node (lf 132505178595473) (lf 105015977803836) (lf 132505178595473) (lf 132505178595473)) (node (lf 7718199347) (lf 9002956945263654748180) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 9297933724652820332584) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688721) (lf 105013293416468) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104422856248672278) (lf 114362027933776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 8117477209723059650596) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237141) (lf 100067235512366) (lf 1237141) (lf 1237141)) (node (lf 8120639529) (lf 909818390569893926) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766869) (lf 9002758780282980319240) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 8117414162626811232298) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 116562057658446) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 6980100144) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 6936741465019331723284) (lf 7047274567) (lf 7047274567)) (node (lf 3260743) (lf 120953527566384) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 990895279363031100) (lf 13355835527)) (node (lf 10994736881380184383498) (lf 936823495659749384) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12470512453668838203410) (lf 990899676537126980) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8389566549) (lf 765702103586127908) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956873) (lf 116559507521576) (lf 9731956873) (lf 9731956873)) (node (lf 133603213598867) (lf 828752497765449764) (lf 133603213598867) (lf 133603213598867)) (node (lf 2040021) (lf 120959097700444) (lf 2040021) (lf 2040021)) (node (lf 139105067049149) (lf 765703203366191142) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946378259) (lf 9298239972726016966702) (lf 1946378259) (lf 1946378259)) (node (lf 102816351084699) (lf 1098969576328912934) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 6936804508817045258248) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 882803388063301680) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 131956428636256) (lf 15100813457) (lf 15100813457)) (node (lf 119860593516682) (lf 1004411580500721714) (lf 119860593516682) (lf 119860593516682)) (node (lf 13282196226605860044840) (lf 6789203541226405904404) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342675) (lf 9002893911361545863218) (lf 3342675) (lf 3342675)))) (node (node (node (lf 92918464454789) (lf 95667980976156) (lf 107759388131396) (lf 92918464454789)) (node (lf 59926672416811) (lf 860277698713649172) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995625029) (lf 1004417079401119814) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 7231925407792333471780) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 9150666016837537234984) (lf 12013707411) (lf 12013707411)) (node (lf 4094107685) (lf 945846088077295652) (lf 4094107685) (lf 4094107685)) (node (lf 138003407855771) (lf 134148204101727) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 8117414160427787976742) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 131953878499386) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107757) (lf 945849386612178986) (lf 8389107757) (lf 8389107757)) (node (lf 15101206689) (lf 8117450172732132589576) (lf 15101206689) (lf 15101206689)) (node (lf 3162411) (lf 882808885621522480) (lf 3162411) (lf 3162411))) (node (node (lf 100617059377319) (lf 9298140914424935563348) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 891817741928415288) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389500973) (lf 8117396136133673811988) (lf 8389500973) (lf 8389500973)) (node (lf 3162467) (lf 7453331383668640809016) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 936849884811231288) (lf 1089541)) (node (lf 26940786663433) (lf 860268901815189512) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 1004410481660166204) (lf 7583965263) (lf 7583965263)) (node (lf 62129722499121) (lf 7674755343157132083220) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11611119761) (lf 8043735265026314502172) (lf 1098993765584797778) (lf 11611119761)) (node (lf 131403384971407) (lf 891794096455729172) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482325) (lf 111057654505546) (lf 16443482325) (lf 16443482325)) (node (lf 141303956283577) (lf 846766897147379748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838921751) (lf 8855364991469339918380) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 1004400584578973734) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 7674584199774221926408) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969249) (lf 909820588183650346) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 138552693194836) (lf 270363) (lf 270363)) (node (lf 15302557893) (lf 122608834625584) (lf 15302557893) (lf 15302557893)) (node (lf 7852630117) (lf 7748371182666264117268) (lf 7852630117) (lf 7852630117)) (node (lf 3506491) (lf 990902974870536240) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 8855193839290336739344) (lf 891816087560699964) (lf 13221798021)) (node (lf 92919941079177) (lf 828737104602660872) (lf 92919941079177) (lf 92919941079177)) (node (lf 131955422773392) (lf 1098981670956818492) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662515) (lf 81371109064724) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 100066832859176) (lf 11745222795) (lf 11745222795)) (node (lf 62125695639569) (lf 122605479493652) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134423) (lf 1098992666073096272) (lf 14430134423) (lf 14430134423)) (node (lf 16846119099) (lf 8117504231320823922724) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805747849) (lf 8264979110216524578862) (lf 10805747849) (lf 10805747849)) (node (lf 16711622825) (lf 1004417077253636134) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 801715503818473480) (lf 123709890928797) (lf 123709890928797)) (node (lf 3482023) (lf 7453367404769078444074) (lf 3482023) (lf 3482023))) (node (node (lf 1826967) (lf 117661971955796) (lf 1826967) (lf 1826967)) (node (lf 117661570228358) (lf 134153237332016) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040911047) (lf 801722100888240148) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 134148204101680) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 1098981670956924988) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 1004418174752014344) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410819158163) (lf 107759119622212) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 846766893926055972) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14026940553) (lf 131952670539816) (lf 14026940553) (lf 14026940553)) (node (lf 133053390676114) (lf 882810541331480612) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398278219) (lf 120953527591004) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 936839987327270950) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107389979) (lf 116560447045686) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 860288695306485802) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 8117396129536604045320) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 97863783039024) (lf 3440927) (lf 3440927))) (node (node (lf 95119098552453) (lf 138554572243056) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436432453) (lf 990889780932476978) (lf 5436432453) (lf 5436432453)) (node (lf 7315742763) (lf 7674647256766074994708) (lf 7315742763) (lf 7315742763)) (node (lf 3391835) (lf 8117504239017405317170) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 102265050841116) (lf 8117504252211544850506) (lf 1138699)) (node (lf 33538393350181) (lf 747678908379611156) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734814781461) (lf 990900776048754758) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 801730900605157412) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 9297942734051098345516) (lf 12013756563) (lf 12013756563)) (node (lf 7852204069) (lf 1004423674189283364) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029675162) (lf 666607514862911496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 882796793409601574) (lf 2056431) (lf 2056431))) (node (node (lf 10478164998020038606868) (lf 116560715481146) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139100906021037) (lf 105014769844266) (lf 139100906021037) (lf 139100906021037)) (node (lf 876647) (lf 9002920909869565952008) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 990895278289027120) (lf 3326251) (lf 3326251))) (node (node (lf 127005875314855) (lf 8855419057754612645974) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967755) (lf 1004413779926663224) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 7231970434992514236436) (lf 7584210991) (lf 7584210991)) (node (lf 3178857) (lf 846777892263657528) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 8117450199120411656248) (lf 90119)) (node (lf 819750800968704134) (lf 9298239996915272777818) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405532717255) (lf 990893079467360312) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 846758100785922068) (lf 16175194287) (lf 16175194287))) (node (node (lf 1663115) (lf 123155772080156) (lf 990902975675990090) (lf 1663115)) (node (lf 11611234469) (lf 81370236190740) (lf 11611234469) (lf 11611234469)) (node (lf 64327135043605) (lf 108858899685446) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 7674674287159932289060) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946329107) (lf 1409068) (lf 1946329107) (lf 1946329107)) (node (lf 7852040213) (lf 122606553235492) (lf 7852040213) (lf 7852040213)) (node (lf 6510321755) (lf 7453151213295266594824) (lf 6510321755) (lf 6510321755)) (node (lf 2023615) (lf 936839989206581286) (lf 2023615) (lf 2023615))) (node (node (lf 12684861595) (lf 1785946) (lf 12684861595) (lf 12684861595)) (node (lf 138551150198940) (lf 105015306240048) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 74774039298056) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 909834881834975280) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 9003002001051137835064) (lf 4630683653)) (node (lf 31339370061861) (lf 1004392885984198664) (lf 31339370061861) (lf 31339370061861)) (node (lf 7584096337) (lf 1004413780195098684) (lf 7584096337) (lf 7584096337)) (node (lf 16175186128) (lf 7748569341049868779540) (lf 16175186128) (lf 16175186128))) (node (node (lf 94568470151306) (lf 9298140883638609985564) (lf 94568470151306) (lf 94568470151306)) (node (lf 1071961176664227982) (lf 1004417076045676564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 1098989372571549770) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 8117450188125295378468) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 8265123224305089069100) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1004406082137194534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 747672308155727880) (lf 6241820701) (lf 6241820701)) (node (lf 17249018081) (lf 801734199408476202) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 138553095848026) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 122609505796144) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 747678905225494548) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 114356189265968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 8855211853688846254096) (lf 9002920938456868274236) (lf 4764803079)) (node (lf 92919873962120) (lf 882780300131205128) (lf 92919873962120) (lf 92919873962120)) (node (lf 50033618231379) (lf 909834883244310596) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 6936723459416915230756) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 117659019165736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 860280998322323492) (lf 3959873587) (lf 3959873587)) (node (lf 15101255893) (lf 122609640210514) (lf 15101255893) (lf 15101255893)) (node (lf 68727329235005) (lf 990882084955062308) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1515669) (lf 123156980039726) (lf 1515669) (lf 1515669)) (node (lf 94905178124558541550665754) (lf 105014501376038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 990866690986606600) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3375377) (lf 909820590197129258) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 138552693194836) (lf 6509830173) (lf 6509830173)) (node (lf 6107553867) (lf 860290894866645042) (lf 6107553867) (lf 6107553867)) (node (lf 1108016365720617126) (lf 909808493555744788) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211601) (lf 7674692309255023198258) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188972292462395396) (lf 8265096187314162008080) (lf 936856481612562500) (lf 1188972292462395396)) (node (lf 1053944579064430763) (lf 74773770788872) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 133605361344659) (lf 1098986074036666436) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513108) (lf 945846087204601892) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1543675923) (lf 9150539916047970631720) (lf 1543675923) (lf 1543675923)) (node (lf 7852204083) (lf 1004411579561197604) (lf 7852204083) (lf 7852204083)) (node (lf 138003542139091) (lf 12818677864) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054572732) (lf 801732000116785190) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550627475) (lf 136351656640566) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1004410480452206634) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 7305757404690416893960) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309861) (lf 909828284765110320) (lf 3309861) (lf 3309861))) (node (node (lf 125355601207428) (lf 8265105228598277226574) (lf 125355601207428) (lf 125355601207428)) (node (lf 7315628107) (lf 1098983324385181746) (lf 7315628107) (lf 7315628107)) (node (lf 16846250155) (lf 9002812830075578630164) (lf 16846250155) (lf 16846250155)) (node (lf 3375457) (lf 990889781536456754) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 9002902921859335503928) (lf 1106053)) (node (lf 1035927981531652230) (lf 9298276037806919712880) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125297862) (lf 105015709368376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 7674728321559367811092) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 113260167282716) (lf 9002956978249003581520) (lf 13624369291)) (node (lf 1433647) (lf 860288693830090772) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 1099000917913403462) (lf 14295916693) (lf 14295916693)) (node (lf 66528306077753) (lf 9002839860469435924516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 138550008840236) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855654) (lf 860280998456541222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 6125057697579801018376) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 9003001991155533185062) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12684894365) (lf 2064508) (lf 12684894365) (lf 12684894365)) (node (lf 516151) (lf 105015977410608) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 6567779561946705330196) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 107759119401008) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 7453367414664683094076) (lf 11074084997)) (node (lf 57728185999397) (lf 765686709819359240) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396716473473078771728) (lf 990895278490615868) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1990771) (lf 9002947938064399990804) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 8043555127638289121320) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688749) (lf 990896931314827284) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002017000365523092) (lf 1004418179583852624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 891802893421166628) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 9150666019036560490540) (lf 14429905047) (lf 14429905047)) (node (lf 3825655849) (lf 891803992060379174) (lf 3825655849) (lf 3825655849)) (node (lf 123709890978005) (lf 8117315064743311228936) (lf 123709890978005) (lf 123709890978005)) (node (lf 3187075) (lf 7231970447087142141994) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 136355548954736) (lf 1826977) (lf 1826977)) (node (lf 1468229558850871302) (lf 120959097602096) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 134155788124324) (lf 747678909252026388) (lf 134155788124324) (lf 134155788124324)) (node (lf 3162439) (lf 115455700910128) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 1179664) (lf 9002947960054632546364) (lf 11208302727)) (node (lf 1400875) (lf 1004411577682149384) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972429395) (lf 1004417079266902084) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867093) (lf 765702099828031524) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44533509398537) (lf 136350717116456) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619585683) (lf 860285396368900132) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843415) (lf 1098993770618060882) (lf 1843415) (lf 1843415)) (node (lf 114852675792886373586534460) (lf 1098968476817358884) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1515657) (lf 8855419035764380090414) (lf 1515657) (lf 1515657)) (node (lf 138001394393267) (lf 91266713640998) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 6936777487219280986120) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 1098971775352274986) (lf 3178773) (lf 3178773))) (node (node (lf 15100813469) (lf 136353804124246) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 882803389875388466) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 81370840170516) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227987) (lf 9002857882564526833714) (lf 3227987) (lf 3227987)))) (node (node (node (lf 92918464454791) (lf 8043537106642709839900) (lf 9002956971651933814852) (lf 92918464454791)) (node (lf 1417261) (lf 1098983321566609416) (lf 1417261) (lf 1417261)) (node (lf 1089990970819895442) (lf 909835982755938374) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1135041812513980628) (lf 1098968476816900132) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570453523) (lf 9298140890235679752232) (lf 5570453523) (lf 5570453523)) (node (lf 3422855189) (lf 936838888822538276) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139035) (lf 134148204068959) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138689183988937637950) (lf 7674674288259443916838) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 1523770) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 909832139498405930) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821469) (lf 846751503716155400) (lf 17248821469) (lf 17248821469)) (node (lf 3227943) (lf 101162049536048) (lf 3227943) (lf 3227943))) (node (node (lf 10846928735012546469894) (lf 9150548947436481200212) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 7315628101) (lf 882810542673657912) (lf 7315628101) (lf 7315628101)) (node (lf 68727060930605) (lf 7453313349478921994260) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490145) (lf 1098976173398753330) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 9002920936257845018680) (lf 1204359)) (node (lf 22542605918217) (lf 122608834625599) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 1099000916973879352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 882786898073387028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11611119755) (lf 131951865233436) (lf 1098992666073202768) (lf 11611119755)) (node (lf 91277957943849737030778894) (lf 882810540257738772) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 117112149942421) (lf 990902975072010314) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554745) (lf 7674692301558441803812) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295474325) (lf 123156845821996) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 122606686961702) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 6789140484234552836104) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 828755793683021866) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730837) (lf 123159530176596) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 122608700391472) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 7305649324896429572116) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 108858899480624) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 92368640737296) (lf 882808888305942588) (lf 1613957)) (node (lf 57727649128457) (lf 860285394489851912) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353681) (lf 103361341546556) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577896691) (lf 990873288862040084) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 95668786282536) (lf 9731956871) (lf 9731956871)) (node (lf 26941055115281) (lf 81370840555540) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104422856248573974) (lf 114356189388880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 909817291662245924) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416376969) (lf 8855256906177794457646) (lf 12416376969) (lf 12416376969)) (node (lf 12416639145) (lf 1004413778718703654) (lf 12416639145) (lf 12416639145)) (node (lf 121510733455517) (lf 765686706665242632) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293443) (lf 846770195413827626) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 117661569302606) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 12818677808) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 7231889370199221420052) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 1098999263142838320) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 9003002003250161090620) (lf 11208417415)) (node (lf 102816082665643) (lf 1004417075240370184) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470512453668972421138) (lf 1004423676336767044) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 112434676557187077582389332) (lf 765702103854563364) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14026940559) (lf 117659019165736) (lf 14026940559) (lf 14026940559)) (node (lf 102266796662930) (lf 1004403882979688484) (lf 102266796662930) (lf 102266796662930)) (node (lf 2040033) (lf 120953259155548) (lf 2040033) (lf 2040033)) (node (lf 141304224719069) (lf 828753594659766310) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378251) (lf 102266795671606) (lf 1946378251) (lf 1946378251)) (node (lf 138001260109995) (lf 1099000915765919782) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 7231952413996934955016) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 936846584397054000) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (node (lf 128656686538890) (lf 936846585403932722) (lf 128656686538890) (lf 128656686538890)) (node (lf 13282196226605860028456) (lf 6936777493816350752788) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424599) (lf 9002902918560800620594) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342520453) (lf 100066027552796) (lf 1098986069003403332) (lf 11342520453)) (node (lf 33538124898341) (lf 738671709124853780) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045651) (lf 945864779774967878) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 7305712384087305895972) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 9298239969427482083368) (lf 14161191059) (lf 14161191059)) (node (lf 4094107669) (lf 1004418176631062564) (lf 4094107669) (lf 4094107669)) (node (lf 138003407790235) (lf 134155384815724) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105567) (lf 846767996390572070) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875818004) (lf 136351925076026) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8389107741) (lf 1004423674591936554) (lf 8389107741) (lf 8389107741)) (node (lf 9445746397716005126304) (lf 882780300735184904) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195179) (lf 891816085010481200) (lf 3195179) (lf 3195179))) (node (node (lf 96218610196615) (lf 8855446078252865290324) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 891813887665029176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 828743702276407316) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195235) (lf 7674692312553558081592) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 9002947957855609290808) (lf 1409359877)) (node (lf 57727649128487) (lf 666607518017028104) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465169) (lf 891817742196850748) (lf 5436465169) (lf 5436465169)) (node (lf 70926084153393) (lf 8117477200926966628372) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11611119749) (lf 8265096193911231774748) (lf 1098999263142936668) (lf 11611119749)) (node (lf 131403384938639) (lf 1004411578487455764) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832803989) (lf 122609103339594) (lf 14832803989) (lf 14832803989)) (node (lf 16712114361) (lf 9002857874867945439268) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237139) (lf 8265096202707324796972) (lf 1237139) (lf 1237139)) (node (lf 135802102669479) (lf 860288695038050342) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 8117306057544056471560) (lf 8389402717) (lf 8389402717)) (node (lf 17249050873) (lf 936842186350526506) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 131955757547606) (lf 270359) (lf 270359)) (node (lf 14228693124) (lf 111063492804656) (lf 14228693124) (lf 14228693124)) (node (lf 7315693637) (lf 8117306064141126238228) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 111057922768944) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 94567664025616) (lf 7674755365147364638780) (lf 1105927)) (node (lf 101716168335497) (lf 1004403881100640264) (lf 101716168335497) (lf 101716168335497)) (node (lf 1080987069898670224) (lf 1099000917242314812) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880275) (lf 1098959680724336660) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 102265856147496) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914795126824) (lf 1098983322371915796) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16577650887) (lf 990907373118521426) (lf 16577650887) (lf 16577650887)) (node (lf 9298289549712696230074) (lf 936838889426518052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416458901) (lf 8855274920576303972398) (lf 12416458901) (lf 12416458901)) (node (lf 136351858475176) (lf 945847187588923430) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 828737101985349640) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178761) (lf 882798992432857130) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 119860995244116) (lf 1564815) (lf 1564815)) (node (lf 126457663250566) (lf 134148203995184) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040911015) (lf 828743699055116308) (lf 16040911015) (lf 16040911015)) (node (lf 3457357) (lf 6936804531906789441586) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 113259361976336) (lf 8117459212916736180292) (lf 1122313)) (node (lf 129205167038635) (lf 990896930509520904) (lf 129205167038635) (lf 129205167038635)) (node (lf 133604958691475) (lf 122608700686404) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028069) (lf 882795691481890852) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14027071633) (lf 138549740404776) (lf 14027071633) (lf 14027071633)) (node (lf 1089973376620322962) (lf 882795693293994020) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398278171) (lf 122610311331932) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606975708) (lf 91266444820518) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361555) (lf 117659958689846) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 860290894329774122) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 828737105206640648) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 1098976173398310960) (lf 3490079) (lf 3490079))) (node (node (lf 125905692598437) (lf 138555109113976) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241787979) (lf 1004423675128807474) (lf 6241787979) (lf 6241787979)) (node (lf 7181262891) (lf 7748434233061047418900) (lf 7181262891) (lf 7181262891)) (node (lf 3490139) (lf 936846586007912498) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033517067) (lf 1277980) (lf 936859780147445834) (lf 5033517067)) (node (lf 59926672416805) (lf 1004393986301149204) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135158293) (lf 1004423676470984774) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 801730900873592868) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 100067101294636) (lf 14161240211) (lf 14161240211)) (node (lf 7852204053) (lf 105014367158308) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029609626) (lf 6567707497755597504520) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 882796793678037030) (lf 2056415) (lf 2056415))) (node (node (lf 10478164998020239958036) (lf 131953878499386) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139100906021021) (lf 93465736896554) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 936823496263729160) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 103361072824368) (lf 3359023) (lf 3359023))) (node (node (lf 127004935774343) (lf 8855446079352376918102) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912858300559) (lf 936853738202202168) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 7305757411287486660628) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 9002857885863061717048) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 882806689014251576) (lf 155655)) (node (lf 1035927981531660455) (lf 9298276025712291807322) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113813078204559) (lf 1004423675531460664) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 846758101054357524) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 131951865233436) (lf 1098989367538286666) (lf 11476787339)) (node (lf 12684992683) (lf 860285395295158292) (lf 12684992683) (lf 12684992683)) (node (lf 14832804051) (lf 122608834936902) (lf 14832804051) (lf 14832804051)) (node (lf 16577650871) (lf 8117396144929766834212) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946329093) (lf 116559775957036) (lf 1946329093) (lf 1946329093)) (node (lf 11363716799950966112292) (lf 1098983323445657636) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725987057755) (lf 666607518621007880) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 9002956955159259398182) (lf 1958111) (lf 1958111))) (node (node (lf 14832345243) (lf 1835104) (lf 14832345243) (lf 14832345243)) (node (lf 1135011022429847708) (lf 122607492284464) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990885) (lf 1098953083654569992) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 936856480001851440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 101162318364728) (lf 4630814725)) (node (lf 26940786647049) (lf 747672311309844488) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223377) (lf 936852082962071612) (lf 6510223377) (lf 6510223377)) (node (lf 140753663541456) (lf 8117504222524730900500) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 94568470102148) (lf 9298167905236374257692) (lf 94568470102148) (lf 94568470102148)) (node (lf 8781505959233624260750) (lf 945860935041040404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 1098989367538212938) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 882795693897973796) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 9298140892434703007788) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 882810541465698342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 6789149491433807593480) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 9002812842170206535722) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 131956428636256) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 115461539381296) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 6936723450620822208532) (lf 16443547845) (lf 16443547845)) (node (lf 3260741) (lf 114356457701424) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 95667175669776) (lf 8117504244514963456060) (lf 4765048839)) (node (lf 828755251310133384) (lf 1004410478170505224) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 63227757764691) (lf 1004413780731969604) (lf 63227757764691) (lf 63227757764691)) (node (lf 9224480056519836713138) (lf 7231871364596804927524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 119858042454056) (lf 1187857) (lf 1187857)) (node (lf 7717969971) (lf 1004396186398179364) (lf 7717969971) (lf 7717969971)) (node (lf 16711868629) (lf 115461539594322) (lf 16711868629) (lf 16711868629)) (node (lf 68726792364093) (lf 990882085223497764) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416458889) (lf 131953073193006) (lf 12416458889) (lf 12416458889)) (node (lf 94905178124558541550600218) (lf 91266445205542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 74773770403848) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3408145) (lf 909820590465564714) (lf 3408145) (lf 3408145))) (node (node (lf 6509830161) (lf 119861129461846) (lf 6509830161) (lf 6509830161)) (node (lf 7181295691) (lf 846774592856358962) (lf 7181295691) (lf 7181295691)) (node (lf 62129454243881) (lf 936830091722620948) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244369) (lf 8117414167024857743410) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188972292932182022) (lf 8855391997673941401616) (lf 936856481880997956) (lf 1188972292932182022)) (node (lf 1053937981860438154) (lf 105012488142856) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1089990970954121427) (lf 1098986069003329604) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1135043461982863588) (lf 990882084149395492) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1812111379) (lf 9298113868637915480104) (lf 1812111379) (lf 1812111379)) (node (lf 4094058533) (lf 909832139095752740) (lf 4094058533) (lf 4094058533)) (node (lf 121510733439131) (lf 7248609375) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609204125884) (lf 801732000385220646) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698111123) (lf 138550679928886) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 891817740988891178) (lf 4094124077) (lf 4094124077)) (node (lf 106390194929471084095471648) (lf 7453331357280361742344) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326245) (lf 936849882931986480) (lf 3326245) (lf 3326245))) (node (node (lf 125355869642884) (lf 9298167932724164952142) (lf 125355869642884) (lf 125355869642884)) (node (lf 6241787973) (lf 1099000916571226162) (lf 6241787973) (lf 6241787973)) (node (lf 15772246187) (lf 6936804515414115024916) (lf 15772246187) (lf 15772246187)) (node (lf 3408225) (lf 990889781804892210) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 7674755362948341383224) (lf 1138821)) (node (lf 1384489) (lf 122606552866852) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 101162318291000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 7748515297854340235284) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 116558702215196) (lf 990906274479308880) (lf 13624500363)) (node (lf 26941189349415) (lf 1004403881905946644) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785989) (lf 936859779543466058) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259515496) (lf 7231970443788607258660) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14295408787) (lf 113261241024556) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 765703202493775910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 6272631650169745866760) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 91266713714726) (lf 2105473) (lf 2105473))) (node (node (lf 14832378013) (lf 123159127523406) (lf 14832378013) (lf 14832378013)) (node (lf 516143) (lf 122608163455024) (lf 516143) (lf 516143)) (node (lf 133056612319460) (lf 6789140490831622602772) (lf 133056612319460) (lf 133056612319460)) (node (lf 3408183) (lf 107759387836464) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 7674728343549600366652) (lf 13221568645)) (node (lf 57727112224777) (lf 105012487651336) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353743) (lf 1004423675799896124) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679251) (lf 8117513229723985657876) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 8264916056523206393896) (lf 5301739535) (lf 5301739535)) (node (lf 26941189333009) (lf 990873288258060308) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761367) (lf 990906273606893648) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 9002902910864219226148) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659209) (lf 9298239971626505338924) (lf 10134659209) (lf 10134659209)) (node (lf 8120639543) (lf 1004411579695415334) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218715) (lf 747672311913824264) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195139) (lf 7453331375972059414570) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 138554572243056) (lf 1269911) (lf 1269911)) (node (lf 1468229559387742214) (lf 122610311200816) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1892455) (lf 9002758786880050085908) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 1098993765584617520) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 113259361976336) (lf 9002956967253887303740) (lf 13355786375)) (node (lf 32438747504683) (lf 909832137216704520) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470404365078758055954) (lf 945863680263340100) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8389599349) (lf 6936741473815424745508) (lf 8389599349) (lf 8389599349))) (node (node (lf 10035389081661512728584) (lf 138549740404776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133603213631667) (lf 1004400584444756004) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040023) (lf 1098993765584724050) (lf 2040023) (lf 2040023)) (node (lf 139105067245789) (lf 1098968476817391652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 828750302433935496) (lf 9298140893534214635566) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103916399583387) (lf 122606687453222) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 801715507710803976) (lf 794719) (lf 794719)) (node (lf 3227925) (lf 828760191729549360) (lf 3227925) (lf 3227925))) (node (node (lf 1319057) (lf 123159932829786) (lf 1319057) (lf 1319057)) (node (lf 120410416439435) (lf 1004410480989077554) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040680) (lf 81371108605972) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277139) (lf 7674728338052042227762) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11342520455) (lf 8264898035527627112476) (lf 990899677141106756) (lf 11342520455)) (node (lf 26941055131685) (lf 1098953083654496264) (lf 26941055131685) (lf 26941055131685)) (node (lf 1089990970954113170) (lf 1004413780866187334) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1135043461982748884) (lf 6789203550022498926628) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10134659219) (lf 8855446054063609479208) (lf 10134659219) (lf 10134659219)) (node (lf 7852154917) (lf 1004417077119418404) (lf 7852154917) (lf 7852154917)) (node (lf 138003407855819) (lf 134155384815720) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 828753597881057318) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 116560715481146) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 909820589593149482) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 846751503984590856) (lf 15101304993) (lf 15101304993)) (node (lf 3309863) (lf 101162317971504) (lf 3309863) (lf 3309863))) (node (node (lf 10847144907794660253702) (lf 8265123246295321624660) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1495254456089575492) (lf 882806688410271800) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 7584194605) (lf 7674674278363839266836) (lf 7584194605) (lf 7584194605)) (node (lf 3514795) (lf 1098976173398786098) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 8117504242315940200504) (lf 1204363)) (node (lf 57727112241189) (lf 111063492976714) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 882810542942093372) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 9002893894868871446548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279621) (lf 136349911810076) (lf 990907373722501202) (lf 10537279621)) (node (lf 96218744414351) (lf 882786897200971796) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 1004423676739420234) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130745) (lf 8117414159328276348964) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295408773) (lf 131952938975276) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 860285396503117862) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 6936714436824497684488) (lf 6510321749) (lf 6510321749)) (node (lf 8658034801) (lf 846770192460939306) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832607389) (lf 131955623329876) (lf 14832607389) (lf 14832607389)) (node (lf 1613893) (lf 108864469516336) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 7453223277486374420500) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 1098987168514752560) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 7600815242275805528080) (lf 9002893916859104002108) (lf 11074183301)) (node (lf 57728185999369) (lf 1004400582565707784) (lf 57728185999369) (lf 57728185999369)) (node (lf 131956429430990) (lf 122608163848252) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846332147) (lf 990873289130475540) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 95668786282536) (lf 11745239183) (lf 11745239183)) (node (lf 62125695672361) (lf 105013293449236) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134471) (lf 114356457824336) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 909817291930681380) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237129) (lf 102266258800686) (lf 1237129) (lf 1237129)) (node (lf 136901614297257) (lf 936853736994242598) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766813) (lf 6936741458422261956616) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326211) (lf 846770195682263082) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 123159127523406) (lf 1237135) (lf 1237135)) (node (lf 127007486173319) (lf 7248535600) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986798631) (lf 765693307761541140) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 7248609328) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 103361341620284) (lf 13355901063)) (node (lf 96218878664843) (lf 945860934235734024) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953392339) (lf 107759119401023) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 801730896981262372) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114908697059465) (lf 119858042454056) (lf 114908697059465) (lf 114908697059465)) (node (lf 133053390700723) (lf 860290893927120932) (lf 133053390700723) (lf 133053390700723)) (node (lf 136354475983060) (lf 122610311299164) (lf 136354475983060) (lf 136354475983060)) (node (lf 141304224719037) (lf 846767993437683750) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959660571) (lf 1490998) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 105014769352746) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 7453313342881852227592) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 990889780730806320) (lf 3490077) (lf 3490077))) (node (node (lf 3020234789) (lf 138553498501216) (lf 3020234789) (lf 3020234789)) (node (lf 128657491845258) (lf 1004418177570586674) (lf 128657491845258) (lf 128657491845258)) (node (lf 1925227) (lf 7231925398996240449556) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 909824988512075826) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11342585993) (lf 100066027552796) (lf 1098986069003436100) (lf 11342585993)) (node (lf 59926403964965) (lf 1004392886789505044) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 1004418178912763974) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 7674647265562168016932) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 9298275998224501112872) (lf 12013723795) (lf 12013723795)) (node (lf 7852236857) (lf 990896932388569124) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675210) (lf 6051198663690790535176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 846767996659007526) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 138550948364346) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 105014769811498) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 9002893888271801679880) (lf 843877) (lf 843877)) (node (lf 3244331) (lf 909830483788398640) (lf 3244331) (lf 3244331))) (node (node (lf 127005338443943) (lf 9298167936022699835476) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 1004411580903374904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 828743702544842772) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 8117414170323392626744) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 9002956965054864048184) (lf 2483101701)) (node (lf 31338833174537) (lf 1004384089891045384) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 891816086688284732) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 909808495569223700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774704907479498884) (lf 9298113862040845713436) (lf 134148204101736) (lf 774704907479498884)) (node (lf 855780147877691534) (lf 909808494965243924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416773) (lf 111063493083210) (lf 16443416773) (lf 16443416773)) (node (lf 17249018041) (lf 7453367401470543560740) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237127) (lf 8855392013067104190508) (lf 1237127) (lf 1237127)) (node (lf 100617327796375) (lf 1004403883113906214) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 738665112659066888) (lf 6510321693) (lf 6510321693)) (node (lf 17249050865) (lf 990885382684278826) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 138552827412566) (lf 221207) (lf 221207)) (node (lf 15302434948) (lf 122609103093808) (lf 15302434948) (lf 15302434948)) (node (lf 7315693605) (lf 738671709728833556) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 1098989367538040880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 7600833256674315042832) (lf 8117477222917199183932) (lf 1006706695)) (node (lf 101716168319113) (lf 860290892048072712) (lf 101716168319113) (lf 101716168319113)) (node (lf 1080987069898670224) (lf 891820491177246788) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880243) (lf 1098959680724369428) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 1376296) (lf 11745222791) (lf 11745222791)) (node (lf 91882494582086001678942224) (lf 1099000914557960212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430036119) (lf 1004423677276291154) (lf 14430036119) (lf 14430036119)) (node (lf 2072701) (lf 936838889694953508) (lf 2072701) (lf 2072701))) (node (node (lf 1319061) (lf 1425454) (lf 1319061) (lf 1319061)) (node (lf 1531963) (lf 1004418176765280294) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 846751500763267080) (lf 139103053717661) (lf 139103053717661)) (node (lf 3211529) (lf 882798992701292586) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 123159530176596) (lf 1826959) (lf 1826959)) (node (lf 126458200121478) (lf 134155384815664) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577781959) (lf 846758097833033748) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 7674674294856513683506) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740061023700435124228) (lf 123154966773776) (lf 7674755369545411149892) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 990866691188293640) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 107764958199876) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028053) (lf 891802890870849572) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114909770817673) (lf 7822347321140702724136) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094107699) (lf 1004410480049553444) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825608357357961242) (lf 1098999268176199772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 91266713255974) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361547) (lf 119858981978166) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1004406082405629994) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 828737105475076104) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 846777889042399280) (lf 3178789) (lf 3178789))) (node (node (lf 125905424130181) (lf 8265096221399022469198) (lf 125905424130181) (lf 125905424130181)) (node (lf 7315529803) (lf 105015306682418) (lf 7315529803) (lf 7315529803)) (node (lf 16040943819) (lf 8117369114535909539860) (lf 16040943819) (lf 16040943819)) (node (lf 3178845) (lf 936846586276347954) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1171595) (lf 116558702215196) (lf 936859780415881290) (lf 1171595)) (node (lf 59927477755949) (lf 860280997248581652) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327672045637) (lf 108864469794886) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 9002812838871671652388) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 7822239236948668891180) (lf 14161436819) (lf 14161436819)) (node (lf 4093943829) (lf 90166933577764) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956382669815962) (lf 6789068426640514777096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 9002893904764476096550) (lf 2056383) (lf 2056383))) (node (node (lf 10537361557) (lf 1687630) (lf 10537361557) (lf 10537361557)) (node (lf 139100905906333) (lf 122606955888682) (lf 139100905906333) (lf 139100905906333)) (node (lf 942187) (lf 936823496532164616) (lf 942187) (lf 942187)) (node (lf 3408175) (lf 103361341259824) (lf 3408175) (lf 3408175))) (node (node (lf 100617059360903) (lf 9150593984532266614870) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 936849883938816056) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 7453331363877431509012) (lf 16175194347) (lf 16175194347)) (node (lf 3228009) (lf 7453367412465659838520) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p35997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191489f51eb809e43ea88ec38b223943be1ca90eea3d300d41cf50c98a6e4322870c03721c1436e01c90da85430e5415042a7872a0a9a20ac55d082913de2ac84f6881f1574207440d8aba1032209c55d08250c9e1c9832686530e4c194436387220d8a1aec39106b90d6e1c8835aa18f021c86344c38ab6130a191c39306450c961c9832489ff156427f44fb8ab213ea27cc55909f113f62ac84fc8aeb155c2ba51cd867247328f3c5a9228d43d61c990f4895700e425551e581c2014410451b3803205a48d942a3840a082c2de82a2a3c706040e051e1804a0e628efc4a30cd11f5e3f787d68f2320543c851dd80a207028edc6050c45476612a835aa3af073c0704f07840a081c006858303c936ae6d58f06a3ab01448e78208a3a71c3414e81c0a3a301642e183c0a39f02fc05d8018a39b0e4c33e8121064942ee0b490ba9df30ad415b88569b5747346d584851df1473623e84791b51472e1ca80b721dd4726016919b238f160c0f1506988fa41a2835c48508fa41aa8e2c16b236702cc0e047f18e32146c8d981c50fe205dc3acc79f0eb1470e0e7814ea3831ac41ae45698a9e15a28dfc02f074146f62ad855709ad46ee30085ff0b1d46e61c98121064546de0ae8018a36b1fa4409c815102546ce2a781c50a3615928d8ce3920e211ec84c51af8de21be436e51a78c8a469a8d6c71f0dbd3c1e6d78f0708f63bfa8d5cabf19a211ec634504f9c12413c23d9036a3533e446e8847b1f5d469e07f846a86bf0e441af51a5834a06bc0a7477b8f3a1dea8d1c1ad0376053a1d1c03b074546868c9919f839206bc0cc519d81ea11b28cdc04d041546662ac855b08cd465e2e085bd0e19465612a835ca32707240a75191856625228c7c0f508d54636358835ea2331c7c88c518b8b6601142e88065231320043a0c7e30e81461e090832686c30e441b0518587221ac41b051838bce023c13451818a7a11028bfc7110c9e1b22152c395054945f62d481e6a2f7165c2e85179854245de30686090b1d45d62cb8398a2e708e4192820ca2e30e4431b863b06b945be03e8252a2db0a248b247a98fc61ea28b5c5ab007607928b4c5a90ccd459e01981e0a2cb00cc0f351638db6458624d8668a2bf1eac3a8c79d0ea11af62c4858b0d7945762c285870d791cee2e1873aa2b704240bb51598dfe1bec37c8201065206dc15345fb8bf60e3c15980ad0521455e2a7871b0856159a373c09b012a1b9c0288018a2ab1dcc3af5153a25a1c7438651518aba156c1e0514f83a602a28a6c07d04a1452e12b825907ad45262f785eb1255451e01b81e4a28b0ac442351438b46167c83b51419d52166c755513f81fe11ba187c38d061d44f639f87a2a2770c5439d42d1803243341688324a2730a1489bc03303c544d604283d2a267156c867801902ba07023bec8290ef944c63f3912f903e1d52896c6ad0d56163a054c0b701c10296052800f015144ae04283d49af33e9c1f18f989ae335c46bf83e31af144a60d080d0a24f1abc29b86e2a24b056427044118aba030c2085123810a0f5a890c53706fe1b923f6c7ef0fd9447e01890e700314476354815b0689446e1c886b9223317fc38651178c8a03fc16c51158c6a163c33d866aa22716e402383aea22308540ec910f80c644363b0873f90361cfa885c6050c4d442606d80a0a20f011403251058d621c32881c197014d440611781d8a1ff1cb43d050fd845209bc0ec50fb8b060ef287cc09f02fe06240e050f7869e0702403c80f100d43d6343812d064943ce09d812f038143c63018626a1df181415250ed8d5e13ea315c083013d189631286f30c5543ae2f3808f07a943a67fd82391ded439e07880ef0381438611c81e08ed343843b444118c1e1042872c3950545428e2ae860f08291b9e0bf8189012a070407790a28dcb1b9437786e6a147028400c817f0312428a3dccf8b07ca3e123b8c55d08211ce639c87708f6b1f8c3da47ad90321ee2396c72d0f59438e3d690e190321fea3dec80b0f791dce40c8772a1bf0f947c54f3b824607023e7c5db0bb23cea399c7330f9d1ff62d983ac8e631cc43fe50dd8ba215f432a47af8e621eba86dc4a1073943662d5839e8ed7206c3b544ab8b4e12ac1d0429f872a0a7a86bc76b10361dd286ac8190ed11dde4078776a1a703d42468118a1a31fac3a4c80b0e91433e093812b0031433609481250031432e08f811d00314326357816309f51cee02c820a8cdf1fac39d874901a101ce07982d880db01b403980188cd319bc2c3866892cb43244b2832d1199432619783331175431e14b8262a18b0d9c4b750c381e6430631d82d8a17f057c0b183d6a17b1bdc37a81830316070285bd0b7217a3efc175901ca17b0bdc16f8fe0a16f3f147fa82e5209942d62c582cf04193ef685a90b71f7942a685490bd05be0bcc73b50bd9f8a0b8474a50b7a16e3a741708fcca1771bdc377825b06c142d685a82f705be0bcc73f50b3a1660bdc1798e6ca1731bdc377816106bd42de17282fb1ce13ef67de90b5a16a0bac1808e6ea16b3a341738fc0a16739641808f709f7b3a047de82ef1ff942c6858861b0c2e3df2858cf7f0c3e415a857d0ab215b274c2138860a157109420d89b6a1533efc74282e71fe9429e37b86f5214b0144851c0550381428601881189c9b09e413f82811c99) (ReplayFast.packedGroup 6 0x198c8bb52fda1ca0a9412c81f70b1d17f605885fca5f71bc43808622a5f3141c3528715038a48dc1ba9294a5ef05b435d84faa52f1c5494b52f5816602d400c52f382be0574978c07100d600620aac15502f14bbe1bd9184a5db1a1419450a78de6429c15252eb8cee046c18852e98a4205e23ccc7910f314b9e74d8d6f044e3dfa972c7670eb94b8e7db8d85044e3b2a970c22b1cd14b7e2d28398a5bb45e436652dba5b64b7474482271ed94b7611a822f1cb14b6e69e8d5d0452345296cc0f90031447e041911ea5ab020c0535149a5aa452449452d78066092a8fdc1c502b214248fd91eca5ab45242f98a08a5a719cc96788170fda1f5c2b4819d09654b4609684c2a59f19cc34840f981fa03e40e052cd8a3a147c28288a4a597105421b52c98a3a147c28b889ea58f003400980a6a58b0e440b081c0a58714c42ba52c182c20d82313c6ef0c4d0c7e85a831ea57f183c0618412a523046c94852bda5323ef295dc08304cd495e1be9256a5731064213885ca25305848c647578c7619aa127c6a9049d1d2e0e1874b0eae44a292ec16124b9452e307815301860a948a581f503ee4ade1df8414a56b046c33b81a325671e4c18752b1817e07fc15252af821e045c00c52a1a542059c16a52ad808607c2955c11503310d1e3078346a543445c95082d6a553161c8b652a78bca09a2952c1c5084a48da951c6a50d954a8632184faa53f0c8c34082daa53b0b1488e529b858a0d1294cc0f305a94a5e8f69295a2f21b228c3c46f09591dfe38a91868bf7473c152434781860a92127c24f0bf61dfc1a3529388b60402948c677061d4a3e32981091c714a360b381c0a5171bbc37984fd251306c43b852878de21bcc93e52858eb205e23cbc7570f351dfe3cb877ea50700c404f47558a421d52940c25721c949fe0d884fca4f707cc150829f0e0249ea93ec1f3054a49ee0db8326a3b309540a9c0c323b104160828152a4f31cc43d152778dfe1b8a93ac6b904ba0d82939c02b228a0062938c1b101c149be017839c9af335e47c3526d8b0a1634335526b8b5244da934c1e1226e003c2c28266a4cf096c92f5265815e0342904c7212411442e38f910aa4c71bec41252618246130a92fc2cd0031497612a9184a4b7025c899523182ae48c292cc15d02be0062918c36f24610c7e18f82d8a4af05848c2525582ba04440cc52538de21be43715251821a0662927c7210d621b8a926c71f224d492e33f870ca4930f142fec5fd07e918fe31f870c852317f41485247806e079a922c5d124871cc43b05241a17e105291fc5e504d548f635c8360a4771abc29786e2a47300dc0a752378a4248d638a8566a467095437786f306c206c441252318d4e0d1a917c5a707413cee2ad8f3aa45b044c0868018a45700d41ce5229853e0a943048268a44f055c912c179244744bc3f38562a4431d9c3d547458efa1d1290fc1b7029d138635483c509c1487612c85e8a437433419343f781620fda90cc1d10ae9485e35d84fe82a7054c0bb52158132024c00c52138cee046c25a521182420c92907c0310141483635a816505a60d8a412c25521c91e762f587130a52056435283c50d961e7427047598eb22092905c04d0411461e8c38566a25344a40bc5209839a14f42ba520782c613f2902c5c3077d1e763ce8822a40705b435d84fca40302dc87251ff805a07928fec0b723dd47ee3f3912f02f147e604280a6a3ef05e48988566a3eb1abc27e51f38266070226fd14500f111160ac86a5088a137a8f8c7bf0e8947be30290e4a3b3183c87251d38512459a8e2c7330f4d465640687f6a30f1b2c8bcc80d0fcd45d61118e68a2e71ea43ad514d8ef61d728a2c04900960702892c7350eb5446601681e0a22311e46e050fd8c56027c87cc0bb053d437607f864505b520be006801502311b9e01886e6905b0e548e9482b806243e2414d17304110b461c982d0904f165486e481f8726461a40ec39522f1206e00f91108acb1c642b248198722476240ac5592389203e010917490171ab488c47ef872a46523f1c2bb22891f762ee914c8f3f1544892438f8b3243f2148c38f0521159e2a7856686230e341884293871e0a4a189c38d06250c361c6830c852b0e3c14a44e18aa213821fac55507e91e2e3cf878a83471fbc0d147578fde1d5a3e1c7ef0f851e763f787dc8e971fbc3a5400b8f3a002a3b3c79d0ecd1d0e3ce87428e6b1f8c39a47d18fc61f423e0c80b0f811f5640a87d4901b207c40e47db903e1f6a3cbc81f0f2d1fd641487f48fb320a43ec47bf90521efa3cac8290f291e36414878c9013202440647e1901e1f823e3c80f0f8d1eee40787ba8f0f203c3c347c590361f123c2c81b0f091fce40c87f28e57206439547c990321f22376c82d0dd91fe641786ec8fef20ac37647f5904e1bb22c0c7f50b011fce3f985808ebb1fe42c0475b8fee16020d1c75d03451cde3ad81a280171cdc00547358e6a002a397c72f00151cae395800a8eab07142a785670fce207c3aa815702ee207435386c90fca20a43ca82f106890d0e1c58342868b0e2c1a2434787160d1a26fc55109bd12ce2a984b2896b154c25a43f78aaa0fda8f6c54f0ac915862a785608ac7153c2b151c9847647228e0c391238143b62ac90eca31b0e448c6513b8b8644ea8abc1c722ad45be2ee916ea27f)) (q (ReplayFast.packedGroup 6 0x2c4c5e54a5d97a22c4c6444a4f87220e4c6758b1317bd17a62f48c59149e29745314ac1810609aa52ed34f18fe011457e802719ca0e4c1ca8bb1044e09f40ec875f0eca1cb43a08063018e0fb41f18cd3193202149b78a57041a003405180a1032e0a2a52bc5890b5e44ac1f883ac949f339438486f70c460fb41f48cd31966292606d8a2b8ad611022f4cac116ce17a45219315047a0b845f645e98bd2299c98a823d05c230322f4c3e30bd24dbc52485db14564c5411e82e116b529261f185e9149218b43198a568bd3009c6358a4f0bd24c54107936a94af0e4c1ca8b97041e081410393150026162452b83d709c60fb452e4b97a6de009c1c98395172e28ac52b827703b21d943d4839907da11c49728a5c972f009c6358393072a01341068589172e07643b087310b9e18645d383ed267e2eb2641d369171129261f1802718d60e442c0875d0f5e1d9c524820f03b20b8413682770bd2460c5ad823d145529269a78393072a08141039315007a004c2c48a49149e0f541f887fc98d74d3c1c983950b5e16cc106804d149117a637f83910e120e4c1ca826d172e16242f4820d0026098a5cbc391072a09b413e827704ca2d5a5b3cac1269e0e4c1ca8adb14422b845838b01262a01342d9820f1592083430c858b0b9e1fec5b383e315cd2d9e9b78ac50bb64d943f94ac1a69e0e441c983951582083c1178205040e2b6c5708b07160200f400985890b1616bc1358ac50bb60f8c57383d507e21ff43d793650b012b069a78ca5158230fc5708c8316ce0f8c6354b67804e4d3c9b78b6704ee07643b287610e821cc49b98619172d4dce1c983950b9e16bc106803d00c92b065608adb16020f8c57385b326de2b142ed910d0eb618b49b2c63315e20e4c1ca83ed15ee1244972c4e3010a11b41eb80150b120832886c021198f01149724c4980424432560c5b3008a4d3c38481bd003e331c62f8ac126ca1d7c3b2876116c21cb43a0873126de1ff403185cf082a031c309842308763122560c39103b20bb4173826d152a2b0460b5371808a4d9a663c01f008a331c9b6d367101d331e00f8045072211c4663936d221a076417682e704da09dc53f8ac116b94436022910ca6db007c022910d0722076417682e704da2adc5608c32998f16cc1c88393072a4db458b808304da09ac0ec85d70b1216343af820d0e5a1fcc00a83af0c6612bc2358cc6a6df0e441ca9328a6db0f8c0418391072a09ac13185e704da4dae0ec8761173a1cc49b4c6190b9d32961c8839518ca32245838cf1004e4d945c083e3194a4ca60429328a6cf1eac3a18064a6cb011413b9363a21a0762972c74100c9327e2d98c9e98f329e49a791e90b2216ac2d383950726160c103820f041a01341c885850026161c00a82dd26c600341ce936525ca320c24c935118f20f5c1f28c6aa6cb2bf467584a1060a2aca972c391072a09ac9728ac517020bbc5ac52e5a5ca2c1c56684a105e229ca972c5b3003e4d945f28cf10912176c13b8ccd03b218cc972536585de4d9264fc72d0fe61ff42ee85db07e20f5464f536589420c14543536394da28841778a34a6c3176c3f951478472451a9afc01107414d762c483d4a6b7162c16e53598e661eca886d10d00c9302657e823918114d5e1318b58a6ab09945ac53538ebe1cb43fe52b9a57226dc20e885ea6a31bfc0d98489093213ea9a7c393072a4d362e1805904194d2e2c4801304194d2600980a0a68f00e4253839ca68b0a2c053534387f243aa9a0c5b307514cfe2719122a643013c1df4b518b4e0e6a5a5c619119512962d384a4968b18e433244a5894a0e6a5a0c39107262cde07f864505b92cc640385f4964310cc0704b1d90b20aac4a44b1787220e5499c4b0d807616ac1d04ac183220e0253ccb0d14f22b0458b8b2095834c845608b1d0dfe0e4437b828922da0e042d481970db92c9e0dc81ab029d2c769908ac107220a241c14b1787220e4c18182e916a22c5c589c63b05ad2c365868b5107260e4494c8b1716262c741c8932115820a241c04b1d961a0e4c1c89299162e1bfc37b8b1d164e065436e8382963b0e4c1c89299162e2c3458e9321158207748b68b2796a22c4e1758b20961b2d2c9908ac1006e16a40f3839307224a6458b8b1d09562c9c1f683e307d22d045988b3705120a142548193010a2c845898b0d01420d0499f866b0b1a44ac2198b450c3225f299fc07706760922994c5e704d54c869948b1705da29e41709320a67b11c41cd533b8326428299cc08304c54cde2d99335808a0eba999c5a7237d4cc62d9917aa65f050c120532d896e463a995c5a7093e46fa994c39107260b5c94c863b14f20c145a8532787220e4c16b82d5264b161c991c01103c94c7e98b833ca63b00bc1cf53178dee1c140a286a0963b4c5c58b8393263e2b0417082ef163a4c745a8531fa62e2c5c98f8b5105e20b9453c9321828a2c7298fd317162e0e4c8f38a7905c62c7498ec69d06794c6e01693198b52079298bc39107260b5c16a92990b0e18ec0088a7903ca2d441828ac0a62b0e4c1ca9313809a08123fac38b0d4e1fd2988c36b12d9488691081d8a61f162c1de930d88c6130a985c7230c4518fe321863ea61337bc80e83051d094c1e2b58438a50300648e79280a60b070c0bc53038b4e47a2980c72703a610d42ba52ff8cb6) (q (ReplayFast.packedGroup 6 0x2d9e86a81ee9437286c2d0859b18bd286e1c88393187e16745898cf08b470b0c50d85a50b462d9a50dca1b183a2acc1828c7919d5336600980a29983004400b80a099670e441c1809b0709327e1b7895498f30e441c98b12987f0b0c5b34c1d87220e4c94c4aa78422084c5c442bd851e0af2531c391072a2b0250dc39107264a6460e8b4107220e4c61f8aa7143611e463c4a1b804e0b2c10b8a631436010c9b64a6387220e4c5318c7996262af2531c14d14c530fe60e8027059616d41c88393072a0c1416a82d7002e18b42c6863b04d62e0461f838f177530fe3af87f30bb633c260ec2c307220e4c94c8b67060a2a52604c5b3008a173c0318423075930062d986170b9d2fe62d98bec97e7018c8c485ce97db187c2e74bd18ff6173a5d3c2ab128d2db62d985ce94f318e42354a6385f60c145464a4f95ee0fb45804a43818e02823ffd13d073117a624e8118875f00841cc913d00c50b2e63c8a79269e0e4c1ca85e926aa4d5c5278a4304da1ffc604820f047228e45f98ba70b6601145e08a630e5a0ebc25782cb0bae16242c687f3041a18c431980151826300452ec48b08d50b2e9a78bf31472011439683af095e2fb40108393072a2f4460982cb00f6004c395820d01da162c6008a5d01d22a32165cbf30e5a0eb41f8877307220e541358b6d07aa2d6c3f98bf900fa45bc165872a97a34d3c5f98a39008a1cb41d78bed004218c45e88a8d0fe62db42578a39269e2fcc0228bed00420e4c1ca807b0026005c106858b0e5603b4600848d08d5298e3fd8a6297a318c4074848507321e8439687f30e5601ec5b6c391072a09ac5f98b5b075a17741f883d517f12cc62ee914d22dd1ffe1c983950ffe3c1a52bc23700424d9a3ffd35514862e9c3ff8a3505120b7c51f47ff94862e9c9a787ff17a20a2416f8c1c8fff290c5d3820f149e4d5c2d98a57170a09b41c887090dee0a24142862317c22f145ac86190bb6173c4b987ff06d62cc252bcc3f00424d5c9aa8a4f041e290c659839908e201142d981dd14ae0a241428cc1193e031c031873d0e862db44018cc78cd61a2c8bd4cc1a3161a3416f8c38993f00841078cb3073211c4660868b23152db62d9872d075a0fc41c983950b1618b42c6820d0fe644ac00983c7193e2db2660c32b03721bfc37b81ab07260e543358669029e162c371820d03264d22659c02126e1320e010918a98d71a348c54c65998e200261fca43174e2f2c14482df182d30261c983951e0d295e1c98395001a076c1024a43949e4d5c9aa934f26963024107823914ae30fc521804518d620043a08c6500360192632cb6117222fb438486f70e0a45f463286a10d1a317c311861904e624b2635d34f187e16cc5c8820f26ae173c30c8c5e94af295c604823918d600841078393072a019401e820d0b064592604c393072a08140068c0898d731ac63fc5a922c931ae9aa8a39037206ac5368cb32472320c9aa8c6b1812083c8bd88010f520e642428c7e99074d5400d802518ff286c0f38587263e0b9451a4c0987260e548e3820694af1d0c401935514ae006c010802518d6286c8708a3922fa32cc8bd8233145d295e3a188030f560e64604847126aa4d3c0dc81ab07260e542c185a9040e0834107823903be0054531814f14ae0462531cc0d17e616cc6414a57837206ac0a7819314c60fb452b8bac94c733c423f8cd894af0fb430c8cdf0d1a1752527d35726aa0e4c1ca8c5914c600845278a570e8630243d585830b520e641038ceb08fe121423c823903be334c5598cc126b6434a52bd34f18fe4d54531804500420e4c1ca8a570b064d941034a57a69e31fc9aa8a63008a008452b9365841e0192604d35514ae08e460481e6a6b706e40d58193029d30260dc81ab2471295e1c98395040a00340f14a4f99ca4d5c62c935b16ee4d3c63f935514c601141c983950bb6295c9b2820f040a081c52780130b1216bc5ef83e319320f541eb83f1075a1ebc2c0863307da33042718cd294af31649a78c7f26aa298c02281d507260e5439e872d07c632641448a571862081c6048ba705be2f7a9b2d34f18fe4d545318045004201929add36f19320f8c672534b87220e4c1ca82652696098a9abd35718b2167467253578b26165c62f535584764c522f4cc790bd24d542cc859715b54d5662c85a515f917a663c85e914f14c7e1c8839301e60b72972c2b3128144362718466996729b43468a38994b162c1034c898b1a199a570c63914bb03d424b846a93b30e4c98f45e98bd22e9c64489d915fa0bbc5ef49d9974e19249a78393194a2b845808acd0c620b9417889d915a229cc5108a5d041e4c7a652cba7269e0e4c1ca82ef004e2f445f08ca5040a083c65981d904fa2e12644cadb05de2f2a52ec5b307c62b9c9b78ac50bb644343ad49d98c921c2437b8705262a08f43118ac915a21a8430c868d13b1293e1c88393072a0814103801526b517a62f48a4f269e0e441c9839514ba2d9c5d38acd17c2009c6448589194a08141078cb303b209b413b93549967083c2d987610e62173c30c8b84994b32242c4802707220e54009804d04d628d45ac822f189209dc0ec4c89804e0e441c98395040e08341078013009a28d462481d904da09dc9ab4ba787220e4c1ca8b9785ae0b542c58015041929761c8839314b92d9e1c8839318ca) (ReplayFast.packedGroup 6 0x18ec1d0828521ca20a400a90a1013610dc8578c4d14aa31cc2cb8c82940f281467a8ce30d8e254c61e4a05940a1b043628953186d281666e86c3185e254e144894f83220e22493c2d906c512565588c5d0e0e1bd4311892712a6253c24a8cdd0c3226ba4a7c559134912564a9826d0ab615645028619279e0a241429389186e2dfc651894f227e12549bf8be318c618b41a08597166128162ab8a0892a715642ae8bb9175e0f9489a8b9e924f1c1c37a8623006e31742ab87030ab245f449386a112a628145df8b8b0d1a281c5054a05940a186467a8c110d1a26c2502c9530aae15645028a098a0a28224a9ccdd175e338c60386190d1a2832493c03722fa1c1c0df90e1248e078415285910b0a161c2d5820f047e4dfc4938cdd175e338c5a18c5514c232fc30c804308f224bc4a982ab075d249e0df8707054a155c2ac855d07a24f54493894f0a0a45224a7cca309b6332a493c927140a0ab44a753d5973e0f945dc4ab195622aec2ac855d226a0f945504a078a0a281a9e9c48b26f94f46248937c8f0f0a3c3c353cf8ab615742da85b3190d206e021881aa79b06542a153cb8b6a010c11181eea203166488053c98b320762643cc8723a22d3a9ccc1950aae15642549398a78f124c9bd53c58b6a16cc9e1cac323a22b9253ec55b0aba16d42d98a7d23a22a724eac8970a122752225c55b0aba4e0a1d3c44b074e1caa9e0c597045e17429dfc55b0aba16d42d98c439656474462153bd84522e529ddc55b0aba2d548e88c8ca6ff156c2ac937ea773155c2ae83af0b9e031c309843ca753156c2ae85b50b662d0c8e88c7ca6674ccc9d453b78c764ed607982daa7670c5486153b1805a079a9d7c6db0a814eb602385b907594eae24c8cd699d31c1c37a85570aba188c21b4cc588d2466400a858b22a132763ea873698bb4e2464e8ce9198a0f8c62e5393851231fa9afc48d26f533be027915099af1bf437a85570ab215042a181970dbd331666293ab272533169d5935f198a46fc6778ce92712327437e86f50ab2335c36e847509b61b044f953aba7123274674849907ca335a9afc4890ab2156c23491990b0e4d7a8dfc5a7093e46fc25593a9a34646f634e91bca74f156c2ae9378a74b12641cd53a38b160b6224ac49526f54e8624491bea73f1634237539d8ab215749cdc08f0bce0f629ccc6db0a894e5e31d82daa1b300ec86c53938aae15642a0854319d21bf437a939318ba065c25286dea72b15642ae83d307a2003c2c283a0a7274e241f18c9ca723156c2ac913ea71f156c2ac855d07720eec2c4801307b10a460588290a71b00dc8be515fa2be042a9c5c7070dea188a9c4c5590aba44d29c3c37f0dc5067640b881103d21fb43c68311033a15a29c2c0c7087d4e0e1dd83b9001a160c1cf5381851e07ba9bfc0f508dd4dee2ad855926f54df631c9198a6f703d42344ac58b9e2b140315379809e0eea9bbc7150d994dd635d816d06c1481602c92048acb153c28c864d0aca4dce8da8690a20b1c7c882536f866a0c9a52ec0f914b94db611a93689a270c5485a82d899fb011c0f74cf799fa0bbc1788cf699fb33f41828d12a6d71c043105359a6b211329b2c6af09ed4d6e133858904114d5e2f383d6a6ab164c600934fa4860762993c613263f15ac21b52d18c26110291cc14b027207028e3c54102c6152a8a6c5410a96058c27f513d800e0192678c5b3008a0eb2675c315041533962da92ac999b16cc2e84c79862a0b6261fc5eb1381304e046808f06c12d0634392d0960f16142c183f9077a2c0600983d495e3096c0b4835a8f0f07bc15f87870ed92b9e018811915af005c0534ab78422076254aca1b0b462a5455b82e715ad2ade54382ff17892a5650d8a950b462adc5838b40956f2b9c5808af1156e2ab254acc131529307600b80a29827286c2d182ed1795303634e9162956f0fb455b4b5d850e2c5a5a0ca87060a2f92583c2ef05da2af2580cab705da2f82578c2ed07da2f62573c391032e1b6c1c24ad785da2a42566c5a305ce2f2a562c2b303dd2ace021806494e71a743354a4f8d3a19a250dc5a3159a293c50d8a7305d22b5a50dc5a3143605145684a4f8b462b6c5668a1b15a20514539839105e22c1c5598385032e293a559c6db149d29b62c2858d0cc9298e26d845294372b3450d8a7305960c2c1c88393072a0b7c56b819107020a1c5628ac9051e24ca50dc2e315991d6e39c87aa8b47168c50d8a6316822bc456d839107260e5416a929905ae038c00b8a730c5a16341358ac51602176c53682cb0eb616d457e4a6d88f61f4422984d907c6448c5734a6394362d04165839107260e5460e8c7914c60b5416b9327002e18b42c6858704d62acc61f8abd199a2e048b6847b0bb630e417a8c13047e29b46068cea956730741c9839105ae161c55982fd22da0bdc5484ab387220e4c16a82d70b0e16341ca801704d6298c63c8c1d05961bfc38486f716ba29fc8b686df15222a0c55986230d860a3c30c895296bb0e441c982d505ae161c2c68395002e09ac316932714c6286c5ae916d0606305a5aed16d090a0b2c1818be916ba08fc2ed8a3f1862303640785b522e5298e63c8cf1183a317c55b848514c60bf46064a67850a2c5a531c2cb07220e4c16b93270b1a083c11f8a6314ce33945da8b7b0086203c2da828f0f42)))) (q (q (ReplayFast.packedGroup 6 0x1e8c39883a316d700fc1c7936d17350e8e0208b3103c6125c5268b6b277616a41d18b9f001a00ec8a88bd30b16203c3d18731171e19aa5cfc0411662078c5b593bb0b520e8c24b8a4d07422f4c40787a30e622e3c335858b175d2e3e24b8a4d007e1a2c34e917b046e2e3a1d1cb9f18ee11ec1d18bd296d72e7c63b80411662078c23e855d0ab6474424b8a4d16d608d458a4b9f8ab615646624b6b8aae156c5b5868b09ad2dae0208b31092e293401f85d110021ea44078b0d17a52cc62ad855d2785010602093bb060a0bec5988b8e92a30c144a744dd803e16649b6827d10061d9c880438f8ab6157464340418082253c2518145173e2e3a020c04105da1372020c2f9171e18ec2ad855d05fe136c1c791d10081172624f8bd2871f18ec2cc8497149a00fc58a8b4f26da490c2e4404189b6125c526801f165e2e6c02083150b120b5c4a8833f069231bc5b5838f04de31f68aa916e98870df43704bd38ab615746214b9f80620bcc17084db09ba2c960c88abb81e6046253ec3bb001a0e82475c0eb01d229f463b864509b917265978497149a007c880826d04ee2c44041834904d20b6c2c4801522a116c618a833c89b7156c2ae8b24892f4e9c5cf93a7092e308459785c90b8e2b9426d82ff129d136e17382f309ba4ecc5c74497a74e2e6c30f86f5082e1c1c3148b2f0b9216c42c485590b8e2b941148abb129e125c9cc895118ee31f463784db11d607ec11e90c3171e0b8426e4abba74e172459785c715ca01342d8858b0e1606fc17682f909ba2e3c18a823d154b0b5c1a482a294fb156c2ac80e301d611bc63b4a1183224a0a2e4d3a70b9127562ad85590c5e18c463b913f09b917262e48ae527760c1459785b10b16253c17782fb09ba2e3c18a80728b932cbc2d88583047647fa2d8ccef165e16c426e89d5171e172457281e30b8e0bf49dd45c98b6213744ea8b8f19de2cbc2e482fb05e6253c9dd8aa518411e960148083221116c66778b2f009a06ec38182c3029a2e3c192820b04760b84572403f8b5e16d42d9803f149a33bc3d2894f142213742d88145171d28462d785b50b6600fc5268cef0f4a253c4ea8b8f26c22f4c25193ba93ab33bc8a347a58b6a16cc01f8a4d0b5e2cbc2e48abb047647fc2e3858727760bf418182f1171e010426e45c985da0be426e90e1171d171e11d931a8b630b84171914880831c1c0df8b2f18420c5416c82d7002a0d24872820c807f4dec59885b30b6a01049dd91df277e008450885b10aee15f42ab854d0ab2121417883990f421eac3d387c90ea21d0c40484dd272231dc07584510216114c0b88159007e172432a86bf0a2a151c9d444dd8ab6157464140418b6a16cc020848b18ee126c9d4857d08e24dec0a28a7d01d6477c9df80210aee0e643d087c908a6137422887ab0e861d4434e8a110b62155c2a6810b02e200fc2e489d4808316cc2da937b028a29f434e91df277e008450885b10aee15f42bd854d26fa19a463b86bf08f603ac1cc87a10f561e943e487510e86201c22884530216056401f820f045e171c55d85a9226e09b42fa93ce807f01a403281c3008200fc64e84b4a6f716cc2da81bb0ab61c0c2ae8b8f26c24eec9bd81e3129e2aec25182e117a64744193937fa1862c6a9bdc05d18e5477e2d985b50b5e2ebc8ef8b8f26c24eec24f85a717a60be41d18aba97a716cc0f1894f15760b841798bd314c230829b0c2fb05fa45228efcb310b5e2ebc2d985b526c24eec24f869d0b4e19ac31d8bd305da477a9b0c5b30b6a0c148efcabb165e466e11c916a942b121423d93bb26fa31da508c55b0aba28548e88a10a293078c55d5147965e438611e804d19d52c9661091d11649332e0c9854299072f4c8e88b1a98ef156c2ae8b3f23a231da639c10323452fde11d919a97db092c1054baf8ab615741dc4a4d8ab6157452691d114512e7e6748c72971f156c2ae8bf723a22c7a5bfd0d50e792dd610b822f14512cc60a2894e9577156c2ae93c4956309c414787dc954b03cc0c884a321412a8624b84a3028a300c17082f317ae30a4530c0f3141b06448504a0b845208bc5194a0994120b841798bc894132fac1738bc2940f1d0c3db4497892e4dea4a7c94f1575281618a82d692a716641148bec929f15642ae894f07be33a455249518ab215741e8494fa26a2a820f1c82903c6254455d84a5129e2a624a8c829157620a44a989511531254e9d581e292a320a44a7c55d0ab244d41f18aa0929b155c2ac893b893a150a414c1e30326155c2ac88290a8524e61f989b8905312740f144958b264d820f1c6fd0dea078c36e93930dc5078e5588c5d0e0e1bf40df86f50aae06d42ac849503c6254c4a782850c4643941b08a05105216a49db9147129a33745a78bb9186e2dfc5f1828f068224e4283893a929b06d437e8361037e1c1c872894d175e2f746178b75168618641a0828f127925360df870721ca155c2ac86c7171e2c944a68b5e929f00dc8be8a06929b0a3c30c894d0a0e25420f1c7030dea253c50486a10b52050c0f1494f806e45f44a78a0694130a2450291df1051281e502882999ea281c67141e3905200dc1248a0523ce078c67a8ce30512281e3638c3c9053281c8ef87070dea479c311823b041e4e342d4855d0ab6474401b8c5d0e1606fc0dd85570e061a2c251866d0b16) (ReplayFast.packedGroup 6 0x3862597cdd9060a3f52595cb2b1fda0c146f04b2b85de0bb471e4aa7954e0b2a592c2cb042a08445174b1f8c7e0b6a58dc55d0172070258ac50923d92c4658883ed07c640fa588d03107ca40b24ffc54f0aa627fa57dc5e7011e14dc1eb4acb8c520914300820c9587389c75d830521212a96303858e954315d40d281a909fa1bec3b84a73856602b4215866f22ad29ae04b80912195298604684eb07ad296e0418268949b1bcc37d86dc902b073c40a92f1146715649464a29812e024450ad0cb029d05e60e2817893db1c6496743c78e5a1fcc1e38cf093c332a49ce8b8291d70c141788ace8e5718ec63c44dd93da46fc26e8c628e1718ec33344dd93da23ac8df8adf0b324f4c62889e10892010401f84dd01d6008c50a81d90ebe28a45b29389188e01f439580450e16291a514c02327a6314450a81d90ebe4e7462385d90fe618b43198bcf14520bfc60d4a2986920b5c18a82f917e1137601f894f0286291c26e8b94942b09f45ca48eb83c623ac22449e193da11244f08a150b8e291c11a8b94942b083c8b549e193da28544f0810314524ef456f49e1929e05144f04a29893e4cca50ac22d046e2b7c9958a2493db01049e989ed142a125c0128a291756165c1cc87a30e6200fc2ab855d0466173c5fc8613086e32b2514c04113da2854012849727a6300c5148a33029a296a519c59707321e8c39887ab0e861e84396803f008a08d460493b9195928a69e98baa942b078c4a7935f15422bd24f6c9ed145228544a7814509462c1460882e105e62f8c5308c36942b28a44f68a1514662c1250ac041007e165c012849707321e8c39885d10d16112458282f905da4dc46088be3142a29aa519c229177128a64f680410b2e11240f18497004a0e643d58743006616a42e381e5041e441c5354a0b8b5228a24f6c44913da1d345054a2984720792505c9ed028a253c01280410b2e125c1cc87ab0ea203ac519836502161c1c37a8623004a165c1cc87a30e621eac3a18a4d0c322b2c0a68a0b1451293601f85570ab217344e989d1147b1c648fd4a33828a253c0128597092e0e643d187310f561d0c34e8a3d0082165c224803f062a285419e820f0b9e441c30c8a32947b28f456782ff179128f617682e915b127b622489ed13c208b411b8233149927862248b8b046a08a451e85c715a9219e4f089f50842219a526cacb0b8e28ca4f6c0410b2e112401f89ed03c600cc24b802507321eac3d187430e62173c6008619174a441c519804d01b627c611d807893db01042cb803f13e227b44a7802507321e8c39885cf0c322b2c17c8b8a93db128c52683ed13d929362cb802707321eac3a1876703b209f40a18a29a20e28ca4f8c471092e11cc4a7803113da27c460382e105e62f745928c2e93e300c49cc8193157628224f6c03115aa2bec9cc819315b2046416f80f3159d112622481e3129e2b0c4f68b5505f6051458f49ed83761c0c0a28b1f064e0b849bf44498082125c5528b2b0b2e29341cc87ab0e862c5458d8b55162218b4224868b0cd616a456182f9163e05345148b75220d11265528b2b0b2e125c0208b1116362d5458a8a4d07321e8c3988a73167e156c2ac9331165e27b422489f0965f06ec381869d163e0c9c4b4c32d12d12c4624b8aa5165629342cb83990f422c445974b1b954a2cac5398b3f0c5e2c6c597cb3507c62d3a58dc497154a2cac526859707322c443d04b15969e29cc59f8497154a2cac526859707321e8458a8b4309362d543178b1107c62cd2588c03f273a2c4424a8b4e962b2a9459585590aba0f8489a8b34954b33a4552849916862cec1ee938916692a9624b80410aba33a459d9395166a0fcc4d94a738ab6156489f8b1b154a122c5394aa58ab6156489f8b1b26fa29ce1788b54949b009401381e31585285611e85b08e171c2c0df830505fe0be41768a1516aa30f460a8be7009a08f418a8ceb0b162a9250ac2f9265605345f849d584aa4bba24bc041092e275450a82ff05f229cc5f8814d149929ce238937d090211ec65f8c29181a300a526c47126fa008c2cc8c51148e306c23b822f231631543459162942b275424b8a15060a31a250ac9d5092e040c2ad8559090a46ac89f82ed17cd275624b89d5142a293456f84851615293623881030ab615645268b15090a46ac5398b54962b11c42ad855916563144539c23908d24c948cc4a638b0e0792526c471020606ec2ad87030ab2298c5958a4d18a1298e23881030376156c3818559090a46ac5aa8a4da27e46648d183250b162fda50ac9d508e24df457a88eb167d1d362d4874c93ab125c23d847d15be2cac63488eb8b52171c639874d8472172601981e489b716a45394497a67a11c42c391990b4e335c24b8ce308fa32fa24bc48308ee33421d1c7b50ec90e3e00e910680830104598838f0b2e2f4c01d859107420e3c2ca93bb0b2e17221c7c3a3071e122463b8499142a4eec4ea8471092e29340208b3103c60074081916b09b608e48d144db807616ac4758b2f1686136c9c7874d166a1f245314a15871e127c1d144db91d6042c0b981e70512136a1c7c38f0aba156c50a91d117a60e8c2388497149a203c3d18731007e4db458a4a1597a60e8c2388497149a203c3d1873116d50e8e0208b3103c60e8c5868a1517a50e8e0208b31161a2f4c24b8a4d101e)) (q (ReplayFast.packedGroup 6 0x3ce44b1808314b648445b2925e9b5b1c0437986a104fe18647fe8c13935e193c4d648f58c3223d411988ca91eb09cc13f86191e52451c775821d11e925263b68585120a25242d385a91d523a6c7458271046639540418267051a0a6472582431196187c15c8ebf16fe20cc06d8d2092932414379876d0e021a846098e9b1d163b3c13882330d1a395446689ad04860a644a44c138de61bec36f8c131aff0dcc4c64d4f85ee3d32609c7010de61a842c386fb20b63fec3468233119a077c17282fd1f96381c07993b505b22d9400c816906c2097c4d68949855a2522601c2990c212f46480836b121924e648488a90b96242a3b6c5851c8a1db43bb827f04e624e4727808304ce183c14c90eb048a3a4c94183df1d2924e63b68e450eee161437d85ab047208fc0ef89391dfa3b9c04180a3014e099c05b81cb01c124e6139827f0b0a24e41f48d4f1e020f8c52d8f2e9273296c79647778c3224223b6ce450b0a1c243b687770b523a6c1388e550106099c307829921d6091475b928318063afc756861f12711dde3b68e450b0a1bec38386f30dbe1ddc74d85ad04e200d472a8a5b0106304c05180a7048a034c03680d902c24b1407b835e8eef0cac11c823f03be2f4477e85ab041e1bec3bb91bf0c3e0ae415690671afe2dfc782477783be16ac1078585206a43a43bb8d6e97a308fc11c85ab041e0cac2c28dad1a9e2f4413891bf05720ab452d8ed31e7e2dfc69c4bd18b56083c2c28591206a43a46b78a5b0b6a3cdc1478bd1234536b611f85ab041e0cac2c2861f237e40d48748d6f14b6033479b828f16fd353e52d8f308edb39143b68d4f1b5a3c2c12289171d7e00a477e49178c3e245a789c08301453c2e2c385850b061bec882831505b200540b2820d05320d826d6c76d0b0a242430f8ebf1e16091474d928314b6005c72a93971b593c2e74d85870b0a440472a8a051b5b455473e4d4f9c8a1db474d85870df61bcc2d686df1d9e36b4122802f1a9e3c2c30f8efd1d7d3c2e49786530d8a247c24c8ec69b5b1db476785ad0b0e16146098d4f9d360bac1818e7d276a3682609c6fb006a4544773476d841e1bec2d585a9047208fc0ef876d1212187c6098d4f1dfa36b2498c6530ca224c277ec5870b0a1bec3838ee70106099c05380a30536058406e91ea9b5b16146bf90670eef1ddc7734d4f8b0e36b477e8d8905d60c0c6a793b51a113c062c2858307f6460c30890f907a93bf62c3858514b6492477e8f011e9a0bac1818f25276a36da780c28f1562435c9e54efda1120bac1818fd7276a38826d6d09505d60c0c7ef93b51c55304e37d85870b0a1c1c7828f131dfa36b46098f0107c23c2c773808304ce029c14d8161031e47ae1af92c5062e458e07b82d89dcf0d849608169014d36b617583031dce4ed46d6476d8df61bcc2d486df03be08fc2d5820f0656164481a90e920b635bc021876d2096187c066892f0ca60eba3b6c5850eda3cdc3bbc08304ce028c14680c716fd1db614791a316fe1db406387770fba028c04290429c8b459c8b1861911620874484827f04e639148a38e4e9163161437d86f324ba22c436f827f04e6169c7478e4f07c60fa452d8e9318263a528b1d1670b0a1bec3798e9b22c64a3c30f91eb04e24a3472a86df0106169c1338ea90c1e0f6c8758eb6a2c73a6c10e82351c96451c72a827122c54a3e8b38ebf1d3616142c886fb0de622a41388e55228e020c72582670b6a0a3494686df0b4e3aa49418d2127962f465bf90d505722f425bfc02100864f2c5bf8062a51b459c91b8e9aa507036c01480a298271bec1fd8c1307a9497645888f58be623d2924c3fb225548de1b988cea3f7013c1de51eb9d3622c410e823522c6392a8efc5870b0a1bec8a3910506c20c5407d82d8a37f0dcc4d751a3a7962cd46b7804720760ffc8f551478b0a160c8a35199919e0ddc434516f806e07828b1c5850b063484026920b19d60a648828e7d1caa45561a08900a2a30a6495d4ac580861e843d587a321aa1d0c3988ac4a2930acc2e75147853208240098266a20b1bec1ae835f0532022c133510185320992870c5870b060c54675801505b943260ae81009e633cc413f82711e913cc682582731e6129769e98a5ca14f45dc97e503f8aa64ad2313c6fb0c4d159638885649bc3164c9b64dd9802a4c3a18fc055063d33960e292e899c7149c947475586d61d5258ac1c5162929ce0e38a7299af165c8f04cc58722441265fc0bf214d32b6058924889c3056c27044458a1e11125b2c12916c9327600f9100990f12949d54c838446339263bc12126dd31ce33f930c98df12349964c6386f6497262ac1cd258531460e292369053040c4144b498ab24322224c4491691311e1c18c2f871205841b14c09806a47e2603d2db044a08cc68f4c038b0600a402780a701460f0406c80d32265300627183d697f348a41314bf7806e065408c4bdda1ce04625d5c53517550c3e33a830e97a7020c5dcc07f21c92eae22b8b9a8e371c6c2f592dd25492e7e00b801101ba063c0504b9b82c613ea5cac7010df6191c8dd4b8f80ae0eea5c5c015024e4c3a5bac5bb07792dae02981c096cb07e41934b4fa5b62d0e118823725c12cfe0e580b503812cee23f84851c692cd62da81ee96632cc417683051fc12cc671682ef1bb52cbe59782ef05da) (q (ReplayFast.packedGroup 6 0xc1473d47b58f6a33f25d3c077174d3d0e0a686a09e4b44bc0bd4f059d4e089c6ba472f9e0a08d41148d1a80c7018c39f872e9e2313f427b816708d53c1675e82271af9367e5958d9e9b2b0cec1254b2f965e3652698c081012e46da484c10910f924065d38901121117b615b8f0512110b1e946925f00ee17b4946890526e2075492f82c704890f1e7a681c0858f09f413780b70c1e09ec063820f03aa161c2c2859103d207d414c81f31a622dd479b8f4b003e3d0c03485b30e7a1d0c4018b6d264a255c92480dd1e223d1c79282c7078d4df6022937b9dfa2db29b8ce5312094dbe07d81c0876316e41d8536d82da05942365361803e3274022910ea6bf1fec86a8cfca67b4cb41225333825a0c9a996c14d04852d9e5b3875e9a6334e414c8d30a64b091414c8f490c3e3d2a868c37d0dc5033e86880ce99fb16e467e530f832e293267bc0fb236905f60ea8cf71a160bb46a8417b82f6066c0be530d8046076222bc45725ed1fc608487f0a5fb1484628913102f924b66c2892d12111d5638a8754a5d30ef405f829ea5c34a9402c860f16e94b0e27f85448bdb4a342f6807724bf43e4482525d85722142609c2330432392241dc83b106e24be20f88388bdb304c48285ed125e4a325d3cba705720ab4423492f849616a401982490b0e24bc72951a380aa082a892d1251aba08746935125846a086c7775105839e4552757cc0d0b5a39d624c839c9b2b3abc6ca82f11ce943e692e89889fd702048824ef9810a028a6c2cd851df20ae44194c13829a304a75bc23f2231394e4c488b7855a24fa15bd1a3055a0adc45b4d0fa4be2622609d0f9182624142f6928d13120ab449f85831fd6091484485870b0a183c05b81f30532343c72980dd1caa10dc8958eb70bba01f47888e7d1d963ab42d980451fd616442b58dad0b4e436c76791eb0c6200740749124a56b05b41b149db8be6276a6d6cdad1d6e3aa41f08ec6a51b4a344c451a3a346232a952c05904114a3e686821d1a3d0c6e02a831aa51b241492fc2b7117d43e660990f9120947ae6cf86191b4143e692e91eb21f22e9a92ec2b91099394e30c82731ca53c2e05d8f0a8ed316d49e587690b9d343e69082731a1d348e67b8d229ca33afc1398e50a3d73fac4c44eb38df61bcc75951df8c9e4dcc2b451bf8cea15927a6c1b11e9a0a7a3fcc057097e0efa3c5c78b0ff146d61a582da9827304c4c44ba7974e215a8d1c2a9128d36166c28ef91075462630c90669c7738ec8c44c138bda24148b382ad0572213449f81df0472304a8ccce13167638f271dc61f0c3638ea8c4ce2b0c3238a28aac43701c14546388864f0d21451e1a48328a227135421b4f319e62242a3adc75b19ad44160c2809ea203003482447b58ede1ed488950f98c1e10ea18dc31b041543a634e85ac9fd743a430d8feaa1d33b2c30f8ebea1af1264915508987fe01641de5049810206140535027899a0ee27f5c6191d793f5e02283ae9e9b0d3c04592289e630cbc47e4f118e121c1c16c82d7069603dc0e04f0b81060a7a782c8a9056223e2780c0b723ad3bf68c480629d6714e436e492f8df61bcc0f98299125e1b740cb8381014e249e00b8081124d24be14c86fb0e0e1bcc3808383071205840c6892f10593a96491864f12413a7e00b809e9b0f010c1d74c138b0a1c1c47980b714b6020c053818d14d64b12497d16306c5240647c82b310791dde0cb80a48edb03e423745ed8eda1ddc4808d8704fe3a64139827f0de6161437d87010b521b7c35090591e6a020c1338299182609fc30d82b90bda24bc824885b01b609226c3c76d0eee361c4848e990c361bcc48086fb1d123af42f5890d0dbe1b8c32e866312160b7c17a83331cf6367c45480f3049601dc03a91810231392e0f98c769b0f1bcc37d85a90dbe22c64588908920324042d48e9904fe361c4844e4587f643aa6c3c9010b52169c75385850c363af492483e31d69240637d86f30dbe361c4804dad9b5a3a941f28e9e9b5b0f8c1f68eb29b0f09fc484827f116124064808e989b0b0ad4465492f8bda0adc467491b8842246a496c83d057622a2480c5ab22ce077c496827f04e640cc79a890107d24122496c6fb0de61b7c4968909125e1b0c486492f8c3624b48b381df125e424a4a4d1b50ad124be77e8bd0925b41648b388b1125e193c19d892c9203161477e8a5a91eb3c4410d8d86916317ac48647778eda415c4588777213e0bdc81348b18b523b2a3bbc76d20ae1ddc4588eca91e702dc14f48b18df61bcc36f8585047e077c84f88b104e246fc7a582b90106296c133829b06e6216c1b888f3111522c62c388b091e7072c77e80e09163243418182eb0c9e38ec7f5890b066e01ca3bbc6fb0de61b7c3b690570b0a1ddc13891671d9e39540418a5b04ce183c14d91bf04e2395404187090df61c1c15c82b7233205848758833119e23041af8eb7012e072c36283c503823b1c46390cf09fe14d48d347778eda415c76588a90eee3c3c10d91191b091dde8a391df1e96438448083411fd51db62c2876d129218643bb827f04e623cc2d48e811c9e020c11982670532090c45848f392921db43bb827304fe18642c286fb0de61c0436f86a111ea3a747408e4f01061a34119826711e60a6412148f58e021bcc350827304fe186447a81df1b5a16144d68c13065e) (ReplayFast.packedGroup 6 0x4e49e253d38e121bec38386f327a54c0638486fb0e0e1bcc98053db8bbe0f52795c98d1e5621f2898c10922614f4e1258245066a4c029e2d3db27a5267e19a92af029d22064cf91ed110145a631d9168a48f1bec37991ad09361b8a914c7090e0e46ce040807f038120de2138419106d0f1e384870705320a6c1e350f78e121c1c9148f4921ed394607d834b05a9301e02983bc916f178413342c7858a4a4214ac2c7120a0a54687479381720ffc8eb4295858e0a52259c719038a301a188c08b03810b1e163890521f222dc05882c71ca201dc8d9829903d213340e79247120a4f148b28989065613440a283111306262c4ab86730e2e046c97587930f1a1f5c40884b30d2211f44c05301a32e08328dbc1c5236d394645b82c7016e394245bd301058e241445b8946a7b716f41245301858e24141468e52858f241416386050eb10b1e16381d10e0201dc21a930101c213440db93e7058e02c421a80770c0a18040e880e1016a08348d942c7858e02c40e78077248e02c49ed93f122ca18140e786010e121bec38386f327de4fac10680d5023e07040c281870dc54fc605886050bfe24149fa93e98c064f0a9edd3e9058f4f6c1638904a7d302c49e280b10c0a0cd448285ff2576180c37d870727f64fa49e193f327e205841b18077039e03548d9831f25894fc6058916527e14fee0588605066a241403b85ff2576180430187090e0e0e0c9e193f322ca49248f491b327d6083408f8b3f030e36b4137827b04fa3cda9fcc17f014d4fde16d8328a7eb4aec9f95271834a49c29f9d16503bd4fc638486fb0e0e1bcc9f7919727d54fbe06d8244a7db0b5432d8b95090e29329f5c0db048a4b1c10653e9a41a46ea9e1d3c3130d47de328898086871e641a147898f120c1a73dc51f23ed33962908e7b19c948a62f08264a3d7004c05f92289e5725fc3ce89848c5700cc3154f299e5209fc1388f2a9e533ca41398ffa9b6f09cc7274311a3d609f41378db682f307142b387e90fce1e448978311033e05e2844c5bb2111491e0908335248d4f9e19a9211029e4f96079933aa78b01dc9e253e38cea4dca9d8c243276209229eec58b0b1a18429ecc1b701c14ef637d8701059e4ef419453d5993a0e8c99b41778a4e05da8f6c71123d94f4e1068248a48f053c923824aa3db07148f653c5a2ca092a8adc15706d2456a9dec1af06c54dfe32d86dca6ef178495d51ed86ea148432793c523d91fde2a984450d4a1f6c3fb5371a03a15ac812510f803e443c64e4aa58c162a92603c569180e1fa2438c37510e1301e4098c070c924b3a951c1f500b539463078e50a36745941224e51839e01dc8aa4d9f9b3e05f2603c67702361bec38087d50f2212cc94884430586191a573c6db0cd12306603823125b51d6649f82c7855621320efc7591ca102c60ef82c70c4a10d40588986909f10d431241df909a0b1c3028905055624fa058c2c705520b1c3028905277a077c058884f00ee2b9c4c5484f858e0a5630288c0816324140ef82c70c06181437985f70e024dc449f82ab10b2213c19d80b10d4219242d4865d0cc2090c42d885103d21c541b9851905292b9e379870106761a842d4824a942b1c549ea41df858e18140ef820f11834efc48241df858e077c154c4170c49077e163860527b2073c48282a927ba180c38c85830df61bcc38093bf00ee2304195832f0492092c2d481df0dbe1b7428085610fca1efc8d98959041a17f465680130786257c50a93ab0a662b9a8d9c1212422053c5fbc0f317ed230603b81cf0e321bec3799377118215843f287bf2366260433186dd0a664a8a8d9d3730cea255a460c5010a2e2934331895b033b19d438c86490b521a440ce8244855324149ec81cf0b0e1c243838701055201dc460832b065e092c0ef937f12ce04849088b6523654dfe38c851d0ac21f9c406937e918326341b993d285534f7448287190d160b1c30186050bee1c0415488c10c9e0dcc058851d052a4f3c0f4832b27c3207c4b253778df61bcc3808121066a4844125814f0b5203cc36f86dd17ef12745fb477d818a070214ac5610fca1f9c3be880d052a09cc9bb53df838a20c29b9c7190ca2145c9b953dda7b60b1a8d9c14f276a03cc8d953db8c0a24fa9ecc55f058e4e3e301938ea7af1894301855f08714f5628e856091cf194432788e6a7a714749e7c7190c9e15849e2c7e90fce204c40686910dd245fa951c97f195a26127a4c08704cd0aa6486894b0552233a4eec9dd0ca227123acc27d1e9105de364875902ed3d267a4826f1d7d46568ca92a2a78710644bf53bf917e4ef6154893ea77708a41088d2e922b42248fd8244921f245420c890ea6e74dcc2b053b98e02422410680550985479690591e4a76708d410d82271c913ace3318eb2a75714dc90353a98c0610e29c7c4390c494dfe38c83730be6193c28e86cca64b1c642b45223802e00540624847a44605d241ed32526e220f41548846a6e320cc992d325056a0abc47c532591520aac45a52fd825a0ca296ec51b0ac54a3627f84870a9546de1ba92fc98a31c64327852118a20dd496e4f0b9e1648a2898c2c51bc93d3621e8d22907f10ac41f4f4783e6090a41fc41f107d39ee89891ec9b3f08d41138d9e96572cac6cfcd9f1cf63b32691cb311d8236641788e7682fb05f46914e7b85e2))))) (q (q (q (ReplayFast.packedGroup 6 0x67442653ef8df61bcc14486dea7db092c121804d26014fae212885696cb1c045b29211018a4fa685580188c2317fc92486fb0de618429f3c24b048601bc10646118512076c0ee91ad0dc602848dd80810c2147763848707133e477410646118c2218e427f8542819f033c2b353d9818a42aa9e1d22d23254ee607f846ca69314bc36e4963a692258a9c3c121133d4dfe1598872929726bc159894a8763011c1d847b5851e1ed29a4c2b312654b661da805a92874b644c448539286214a4ced34910a9250e4a182b313394d269a489a6a32321648c889aca6930acc4a252d9856624fa969c00d26914b3e66082daa48f1bec379937e833b01dc0ce51f78e2226aa8dac2cd070944c638487070e020ca40e090ab236925d61b48974a20b0da44b650ab8e121c1c07b936e9fcb38d476282ed1fc9428637d86f30a7a4e1a81ec23f04760c9a807c325047a0ca2795c88512e20dbc4d54f118cd61b7251eca3d09fd1dfe2f5877e9cfb36841788e7c9bc702e42074dd992e60da44434ce38e32269a565c2ef1bc528f627e845b0a9526c605a805a934716cc6f0499f80aa4c0248ac5e104d524260e2851f244922062dd83b8825302d4094805a88bb160c22e4793935e221c1b789728e37386c71583e31c19184637d86f30cb61b7a168cb6505a112ce0d393d887ef07742d642c1a15626220cec701039e0a5404d83f709664f1430882c1033a105c07080b927ba02d49e982890df606c4142836105ae136c0a2898b130221f44b691f72262255a259c335024248440a7846381e642820cec98b052a073c04d83f7278a1844160819d08c613342594611829e09244179300896716ec3c983b888c7051414a82c107ee067426693c50126026c0e786f30e121bec38384630362475c218856b27b64f7478884b300b6465c11c86110b0a1784335828b0dba26241b28f2a89671bec0ce81b123ae10c49ee856b028a026c37993d305121b8c26d8981131a338c43e44638e121c1c0e080d5131226044848e3a833b4f1404c809b039e1c0426b846309860674869814e833b261c0ce84638b761e4c6039104833b4f1438084c3222e051419584af018e083c231803d016a016c8eb8239086e28f431c8aa5033a255a231d3c50e020cac04c80930136073c37986fb27a64c04144846325ea02e46ec84db0dbe22021fbc4d1039e0fdc20b80e101724f0a22ec5850c210fde25983f7052a024c04d898b039e1c0422e812116ca267a22ec4d1039e1bcc37d93c5029e040c25186df08b912ce1fb82950512092a22ec881065e12cc4b043f787ee04e426882c1052a026c0e786f30e121bec4d1860701722c6c3c991d724922b2c22e86490916126c37184f71229117614a86fb0de61b7c04d89ad136226a4444845d236e14742f583750e363abe1828e9a95970a541fb832b09a2026c565849b0de61bec371888095970fdc26882950df61bcc36f832b0136220222ec0b9012602640ee8239154a016c9f3845c93470fdc09c8145066a0cac26882c1052a026404d81cf0df64f7421b80e1036202d49e9828525ea0d8416b8101090e122c372845f9102262a1fbc295051204e40a2832b0992134416080930136073c063820f0e121c1c12293d3240a00f400a80b523ae070421b83f107f60fdc1c2834b02da117c3248881122b26c44d489a325f22222440c87d131a47b44c3445f965605f45978acb19e10fde37d837b02de14cc27b848b14990b06160824b0552213c31282c107ee135c2578295012617fc22f828b04d604e40a283350c02180c0e780c7041e1c2438380d5038209149e9891506a605940b693b9007a11b431c8a3c88bf213c09c8145066a0a5416083f70126180c300809b039e031c10787090e0e135c257888123ae070412293d3122a4ee401e911708be19a451ec17d147a2b2e3db874300cd28f6595817d266e2cba22fd3d3002a054426b836506f605bc273845f2376262c52683350656261c0ce88750fe2256a440c6f3016a035456543f787ee13449f443f7852a0b0431284c909a2026404d81cf0e121c1c06a824b048a4f4c19a813903d200540e0832b1316261c38c83f7248e220443e81c50ad21fa43c892eb12ad0fde38c815106560d941fb8eaf201e0e140b6887d038a28f467289a4a01f198c52643f7a3760fdc1bd93ec85830b043124b15a09640bc1f1903c886b0f8c80742c1852a077404980990e020b0419a8b6505a246ea160c43501aa105c14a81dd0512180404c809b039e1c2438382c1020605148698bdd04924ee492391bb1316261c1fb84b3865e259c8db887487ef220443e84b323da259a160c1cf278a0a540ee8289041e053c11c82c107ee262a231c7090e0e1c0402d92d909850fde21a84d7065647a44c3843501aa105c04d83f70cd2152c58a91bb096e118c02d921487ef1c6430186fb0de617dc38091ad0dc6192433586390a02130c2b083a50fd21f9440987bf0d2219d449983f712b12c5658a91ed0c9e21fc28e91b0962b266c9f189668583073c0a7832b0e121c1c06a81c1086a105c14a82890c02180c04980990136031c26492470772016c9f3898b052a09b4238861305821e0c3e491bb003218b422e80e30c92261c38c8881259e4b4c40b84530fda2c542b086478a3a222a22ec6fb0e02191c22e8018a7cf03ec90a53c5823e) (ReplayFast.packedGroup 6 0x154c075844ea88f03d400c5445808a0eaa3b1c42d0f8e1d8aa21c3e919e5510600a81f905a92ade2d28ab694af010c52b403b807616ac0f35357a3fe160c90549f1805a01344f853058cae197455252a7811e4d5a852c433016e43bc739c0591ce530760088c1c9baf42941064d939b260c141778dd69ce7170c1de435186a24a9a6c9cd9305e239ca918c63f05ad1e5e0ab92310f2e4c124eec9dd0ca6193c4e14e219c6e38541f08e20a87f0a1c052463d8c8218f4386543d8c6e18d4386543b8b5219b2a1cc6b106c54a5689186b90bce0d8228cc7150a32194c35392950ac119e633d86790b1d50de302930aa85b0ce440f46298cfa392a1e7c42f0c061c9c3144069879e1052033c71d0db90006034800100cd501ea1688caa2a345444284edda80e3b7411682211c8150d61dc8881286716fc3864f118b0a163478848e591ce2392a18c32f060d50be988898ca85b22d41598832a8574814152860f1101057e089810d072a473c0e0815f24593c463568f10a85300648e7804d054923de761906b23312396472865311ed3bbe10882251ddd4a8e03792a2a84f04840a754258c72119aa11cf871f4612046e350c5a18a241a92ec90724ba265a761cec320e950866bf8904a83f162c603497992f23e2c7da84851b953e262408f88a83b0c54080541b80f201240278412a80f3db4a038e58a833013c03c4fad9f5a3e3423d8dcca82f3e2c7d5847b1b95505601c839ca827178c1e854118a7e1b923e1c6fb0dde188a3c0cac1051517f6090832885230a442fe87c30f01137626e8c5ca81f1c8c314537b808a18642c9823526f5503643488cf06de22f2281c51b0a06220a4a2c94511914f4e10c82331de94eae10c82331e050c7e07b831e980717846014ce38b4a4f4a5c5c71719c519fe33f8b8aa6671abc9d552a58d0e4cca924c5c3254931ce2ef9248824f049c639512986fa44a276ecedd042639a2a05c98b0662255a970c5bd25c150261ff8b74a80f085c76a540587be3ffaa01c1d30ae94ff606d8624a7f70f9c1ee8f84a7eb00bc73a53f18bbe0f429f6c8db084a23629ecc04f16e914264ca887f0a12264a913c8bf13120ac449f51a98a12261284dc08d09e205ba761d09b08f638f26cdcd9b1d86368a6cdc479090a366a5b2d22716ca46a24bcc9791ba211fc6e04979890612047c8489592f2106c4be488d911a106c44a4e498b7a081a692ce491a49300e2de8c02a77734f47b682231da94ece6a4822f1cd54a3e1478b7e9d9b432c8e14e49a7664eec9474d5d8b423b32697c4990dc1347e6f48df908f237c2686ce491a4e347c68682211a29349e693822d042634ba693cd271ab939269ec8237043e08ac72453d9a7ae390c1118e88a7af08bc10a8eeea7a716742cb8ecaa78b16642cf85a520e54ee62de8208a2eb3afc1f18eb0a03f3eec2428dce9a4f085c6934b7f84462dfa801d003090a11ec80f5003a01611f48014ec388f63b0a692d1751a8e34946885175a77245d472053b9845e085476e52619a8e08b46885227a44e46a2923cdc51b960f846e0522788fa12147c44ad780222b5a692c22f042e3492751cea31b2611f47554d359a92344413b8d34a44b3e9c13b8f1c934f07149124945934e0ac44a251f7896649c40708b1b180d477e93084d69bc7181c8918de2a2ff0a6445b4f178c8a4ee2726ce4d1e2d3c867348f2104ee3eda8bcc3df07d23e12791c87d120a0db44b64e4d9c9a3c8c13a8e6a9e2f3c5c7bf82771cb544464c48425130d42ae0e292269cf71c243838e2f81f211a25e3ce2f08f23842186c67506192d968888dc8908f07144234a3d84aa05841bc8360942b09541bd828a93db161c16d49a98df60594855836292c74fbc125496182ce28f24afc14d048925760ed80750495256624c8b0c909314948ad47f586fe449a3e0c675065e1c648ef478b8fca28523c4c719129227b2376c4270dd90d16187819f068914ce29986dc8ddb071c73d46118c9a146494b438ba2f245fa0f8c04703e10c1e4b18848833b067414a93f10c06184404e809503920c1c19a8b64860f184414a93f1033a0c1c144878927d90c1e9f88625082e180c30881c9248e133437d85ff052a44ac9ff90a1012a06742fb87f503aa0a14960878b131626341c5832f060d0e2e388895912aa257c4ae87c107161a9c2a886730dd90c1e3278711071a19d44b682c50d4e0dac183478b85aa00549ec4307978e1e2c18347f583924fb414593fb02c224523c4c1c9012a0a240c293fa8c2306743088121248e07449fe4611833a0a549fa8295033a4f140e893f127ae26a42ff86030bee258433a832f0c2247dc442898f135615541ba864f27a62b044b8828b058a1fd40ea8788a7a706749e281a50df60d8404193d28c23184431253c5833a4f12a00c36906d6222a9fac28927e9184630893f5a7ea4fb29ffc531240d3fce7f88ffb07c63fca923c19d271e4fc2759c029014127ce29485130a4a27ca29cc5391d66491c8dd4943928621329fed22927a54f169e99229024204dc9e253d3a5a60284019807527a54b9617f8e2ca2a34b944cb481190224542992c1c726494fee19a86030c021c2438391dd048a01bc09a877ca7eb4b4c9e98029028e04d49fa495992662564656895ea7eb48a405053d7a7e206749eb53f38c76126c33553f19286)) (q (ReplayFast.packedGroup 6 0x1a64392863709de153420b87b10daa471c3328bb709c6135c37986f1081610b23d8c9fb16a20f0a392c4ef080a0f0c39287210ada27ec24f85a70cc918de61f85510aa613344e344ef880a18dc3908725078613bc3d884c50cd118de2a784ef0aa2273a277c4050dde0f0c31c84ef25ee2e6c31b8b5113f5193639287210cd118de26883c30cb6154c2a784c9140222842948375070a30b2277c3c30936154c2a784ef139215b420244ef880a0f0c31c86f30dde1bc42a68417085a124c3b884eb08171b5437b856d0816152a216c42d0825102e0e4864c880b153c4e6840b0786101424d89be880b273420285510816153c4f784c90f8d10163e38417080a285c25b8aa0880b1f1c20281b1081213bc37c84b909f510161e687c70786105c8ce84050df21bec31b83c30b1e169c50944058a9a0f0c3e38405082e46741e6858f0b4e27ea202c63909f606bc0d9840528791f1e4e687c694334a1436449cd8786273424d84cd0816154c4dd49cd882e4862205c417143248644e68a19081615442a9852f138d27364e6868b242d30062a592f688c7118c8e64a4382da1aec1af49cd939a286620587c693a7332423d8c60939b102c2a984d51399102e2a78551081613344e7440b943206a423883c3082e102c26585750a5e19a2205c40b143202e42a784170c42217c21489d289df06f40db854d082e1c3427783b3080e2edc4fe44ef898613bc206440b8e0228640db840b09860f0c31c8409176e2a924fdd28913f528661e1847116a2290c26691c50a9e048c50c8603080a274c2718c00943347145218417082612f4509d28924fe284c1f48a18a5130f9ca33527f8a9a1c3427489faa42f11c433483c2a38b133461f519d8c160ecc2094c3f8aa2153c4d04c019802517c6304c0187d2185c62d4bb78786169c521ca4319420f6c6304a4387be0fa462249c5987e2712296c1670031124e0d8840709fd10b60db84c28787124c21684710786290c1cd852c9543103420786fb24fd285e27b84f90df64a22325c16d242d10b650b842d0c95285e2a9854f085a2722296cc9b07b6316a216c4cd1486285c3d8852d073610b250bc4cd0aa2154c4e38493082e285c9458aa0942f13344f549ff89fe27f635986b70b1d10b61e1842d19cd124e24983c319aa2edc1f38c5a93f751a462949eb8aaa154c4da49e98172104a3e2c5a12389124e24985510aa61f1c3e289c68f8f154c2a789c88f8b124c271852d14860e6c1e194430aa6330c62d847913751ec62a88553138d1d8e04683d6880b1c0420284c28c9b12fc20381c089270f0ca308493099a192e264856f8a9e26fa249c3c3148611c41cd8c5a885b0fa462d43c3a88615442a6854f082e0f0c30b83e90c961ec42498a1307be311404287b3189e10b42b784bd0c9a178c2ef870d0ada4ae41e689ce8c9b12fc0428a130a9a44ac891840709d607040c780a5014251641368033148a2b743b18b928adf311404287b3189e154c2a787c52256448c202856f0a5a18944fe456f8aa6153c2b789e913fa27fc310864d0e3e28022b7c5530ade15b42988a170c422a5c23e89ea8f8b15542a9854f0b12177c3e283cd0782279429892d28f8b15442a9854f13f251c44fd47b3896e121c2718c010b1a119a216c3e90c2e031c2aa854f0f661f2c3e2842c8f6718bc2a8855328b61154238847d01c64cec54b449389261ec652191e907860fa4a37464b87860fa43258bb728dd192e1e183e91486192c9d28c408c970f0c30b83df28860fa42ca8a430aaa153c2d993410f661ec439687af0e661f1c3fd842d0b9a031c32593a5189e3114042946c8c971654243839b188a138c99f919d0bae192c2c05457806a021405054558066027a8f9c30515f10f0e1e18bb7948647a2249ca4327490f0e63094430b2a105c1e18479238a009455c8bb70c4a0f9c30f8cdb093a27021e1c3c307b632821e1c3e70786332466d945d09c616342499465157117762aa855100fa17741e54a43948651548f949ff8aaa154c2a789e513fe503e301940ea8ab5154a2b546b896e324aa2ac4170c4a185ca2a47638aaa153c06687631939515e20b8bb70c4a187ca2ac5530a9e272c4e984c52455301e2038c06a3e7290c2d58aff19ce510c1828ab507d64d1c66a4a43a3e6316ca2191f328d631842c283df188a4cfc62780852256448c275945528ae1f2c3e285550a9e185c2d6842d0066290aa36d45728b6028423e946ca8e315b4310546f87d6314aa36c031152d51ae8f98c5328cf0fac63051f3a3e6519aa34c3e919b5519e1f4945f87ce336a8f9d461288616142c8854d23e611e48e2945b0036008401287cb0f5e4d041f483db1572321450c8a691942064ca2f8085225600640779458a3e714042c283e907b6517250bc0310a9a0284042807f0102285c8f95465890a121c8ce546382862ad28cec5511379124e249919ca8c30fa4673545f8aaa154c01e804f075632128e2c47907324714a2d545d99b6328499f8cc8a8b715442a9862f089951660149123080e021427581c101b20282a2bc193032e2a5c1818c18a8ab18bc50985510aa6115407180eb152e00c40c980190142047c09f8b1aa8a7050c54b5451810a0062a27c083003151360a18a9aa8875134a218c66a89b33cc1f590d719c14d062aa85532681512e8e294498aa2) (q (ReplayFast.packedGroup 6 0x2e8e1e18ba298970f0c6254a538786294a65ac3c3196932be1e18cae96730f0c59c4bd587862f525ffc3c317fd2dc61e18b7095db0f0c5764cb7878632da647c3c3191d32ae1e18caa99770f0c65d4c71878631c26f1cde313d143de2f090f685a31a04168510f845e443a52ec63914b940fe1c6903ea3bb08ac9eb45bd8b7a4772588d2251cc5093e5888f7e82b7056c12754a381721dc2a50c42f24110a461e28290a4771c8491d549f87ce40d2613c3c3184d159e213866f0acd4aae0b181c9255505de0ab8176a93b50e41c0549b9cee3a141718d98a9330ca419e4db79b6e3a6a7e3d0551d2e0bbc7e35497a92e01ac90a5497a3ae02d490a5495a8ca047408f9214a92701dc7665491896e4812590c0b91641523e34986990e1952360c9948b810a483a3c3c2730f0d52264eb88930a2a273a2dfd2050b7e207aa43c37d033152162da8599042e1742a41c5a50b2e39a28afc02522bd52067d4947f9b8e501e1828e628cf719ec2e253fb804a03ac8afd15f07313e6ea0393fb1f360f6c7c554079f323e8c1f08f868a37180c985450f8a1e149c28d8a0290ab07140e18854819f071428f8427019d1f8e3f19406a6b313fc27c86af0a9519864cb935910a1196632c8661214d51f62d0839886a30a1c1a8547b89aa1102a3cc51b22b551de39186a0a8eb1bec37054738d620dec8d654719f662d747cd546f9622410c81a83e120a52b6e21381c7264a1fac3a48ada999b438c66651738b2e335c2d99172a8db4a2431154698a7e12b2a33cf151cb209dc7b7546580ee470a29dc53b014151860da870ca8bf05841ad5109832e4422a2ec5530aa21152672c71519c931f663e81d89dbb16940ec41f18b7207c268fc6f90dbd304e6098edc99bb347c66e5459863a082aa28cec905da3fa283dc3e320f505de084865302ed425e84b847b1c69513e38f94478dc61bec31154438c061032851c0c321454dbe2c1858b11f14886320846696eb1cec1a3460d83924b12141c727087104b69b7812d244218348f7873b0b7e0a0c0278b75278b013c9e252e1a03a3b04179904ca4434dbc096804f23964f12141d205068e4de2096d36f050604b445f4eab9d56402c17c8e16a3c7381c74d830520b5390e721830119b9390e7218da305d63632721c2e9060639fa5bac395039e01c479d814d011648849084283872a4e9c027802d283202dc0e7942b1e7605ac1418b751ce64b8439d91e30b7e44648ff882522ba133ca214b75868e2dd41524283809e00b41ca9419016e50ac0e78f3b02d64bcc88c91ff0b0616a48fd834702a6478c1418e430dc9510e394870c825b4dbc6c98e7302a6481439d812d0b7e18341ca93a7029a052490881c101f6022c978942d93120aec42654018c7a11b29b7c04f26de4f160148078a74b10cc31245bf8b7e1a1c990536fa7fa489a9b5c41f11a13bbe282851f0a2e226a721c4c90a85364e0a68c139dde304c72149cd9b2627323bed1b30ef9488607d8018935b16944d6491b908a246c4944c89868e4f6c91048ef8b0a3222471c8e3084223ba910d0eb05413aa631c846c99c74f146718ea90b263a9a8c4c6570cba163a4d6c0271359186e30d861f231126b691083988c37419430d907290b323344d682bb10b14d861a390eaa6b30aec461529184e64a4297ec04f0052513a948c28f0bb62cd40028250a1bf08fc98d47db87d20f7c830478f8fb61e3a723c9410562265a4a3c9471c8e087475349478452084477d48578b1a437a3f1c7e3128e0abc42b528b883a2382744c0b901660f52721ceef1c8608747444eef84523bba776c21d1dd94a26302819ca50b020c145527f850a4aea925c6f126d5486605b82a4a42f1c7c8ed51e38862133490292bea34704848d151c58d0e4bf28cecf5d05da37424e6c9cd1d551ae635c8362a1bf096440e479986d60b1494e87992521400e9ac933689d3178c27483d69f9b0fe47394ddda54e054c1e94dd581120ff41e94b07960e0fe41cf800d001e4d741de4d5d87e233c268fc2ef06020c146ea4cdd99ba0bb417f8fcc99bb38241738de4996319f4a164c9789a619b2366c3750c9e1b3262fc5850b1a19b262cc22f26c130fe46782bb10b521e6a008878982f0a3c9e54bcb94ce2a525dbc55b24952e4687381190266478a5b3c1cb033100ae015944696c30b2c510821b15912d761f190de95b70aac05680d0959b0bc47364aa18b2e0eba50bc5830b1619b21a2c36b06890c4613180870621284e272846693f7400c68f49eb8df20d7a4e6c1d51b263f4c1768e16938f16742cb85a1213d263e2cb8d5c927b160c1df4935872604949b7867d064923e68dd86229023168c5e58b9111f2204462f83910e121bdc1c9839518b2188c30c893d058a24d247cc8f9050a2b6c5ae8acd182d23e658b8c5f17222d844088273072a23e2450c5b50b9d2046165828f16c11f1e9c59389192e155c2ae8cdd07be10dc65847b181064a0a3cac0eb08fa18bc229478d8f1a379423c8ddc8f1b121423d8fe28e4b059c080463796ce07621a2c32f058a19d435388110f1a1e541a2460da492030c739452d82c60734298819889df198432c858e88170e54306870c8787102c26683c313d505ae0b5852c885b00a4a28440b8a9e15541e1898e880b1c8c38f866487870f0c202849f093627ea202c3c3080a) (ReplayFast.packedGroup 6 0x78c8d5880f158a2efa37ec1bb15560f743e3855b0aba2c2c3188ae514ee4e9c23e8c5d144a324437e87a1101e2b7c5d784990b0629f237ec03f0fe62b1c58245d383762a741828c8c89bb06ec5388305143d078e0dd8c69060a2a620ddc8eb0017002c1ee87c70936002c8de80408017002c0dd8b0b187a0bfc0f142c3844e2efa0f1c1e3157d06ee0dd800b15b20c1449d41e3828a01020ddc00b06020c0c4a641b587ba1f1c22193d1278e2aaa005c2c307ba1f1c00581b527a24e445f341b58016010416183dd0f8e06d45f38bd721be28dc62e84dd037612945e741bb844600fc41482c3151600742cb847b101e2b145c341b5801601042ae81b5047e437c8b591ff0b0a33d489589de836b1bf40da81bb06c2002c0f183dd190e1f1a0f1cc5d007e010441481e3170629c463491ab0066203c2e98cf50f422d5486a849504464ab4316830905ad078e02083dd0f8e18ec2d481e2864f2b1440741e3a72e0b5c00881e5066e4fca005c1e3060606ec0058b5e837700cc0208707037e0a140f391670b0a08e4152927e801715642ad8829037644fc0f18303185203ac3178c5d0b2a00fc193875d13c2290400e8cd9001601f49c48c2493c315642ad8041105206ec89f81e3060630a423e862f18ba08fc8b591ff1836160c8b98cef18410c9e2ed8c3683770b0c5e483031515010602081bb182a0c9c5f5830106062a4a193c041037630541618bc307ba1f1c1938ad5060a2a3c079849d26750c9e8b681bb008230541618bc307ba1f1c1938ad50b5a0c1401a8a8f01e606549cf4327982216142d58bf10ab215741e88ace837701041618bc307ba1f1c0dd87030ab2157431d84dd03d20c9c86182d9002e27849ce86db141216142d383d917e23044567c3e317f5282631d83dd0f8e126c33649e180820b0c5e1863b0e0606ec26e81e9064e0b6400882d70b52079c47586fd036a0a141b042c385860ba417382eb13c22822549c1e315a9282655f8829161527861ee87c70aae15644a784a919950b0e0208a0905e20b0c5f58c3d07ba1f1c24d91bc85872824161804105e23054475c3dd19a21f1a161ca0902060b0c1ee87c711d6278411f91d293c328241ee87c7181a317417882c314e2474c107823916aa2efc8b685910b562f8c63486190ed20a3c1f189e0941324ec504894e91d730344754a0987ba1f1c9cc80411052051487d8c14929b01049c5493b952601040a28bea892f00341044041927631740f182fd05ea253426e8449092e30f414481bb0e0600ec6348cd70f561d0c02091c9207a4462020c04114e1253649d81e305fa253417a8c3d05121c0c19586f50d4206ec0f4832710521c1c0df8bbf054a2594a3286231201253649d81e305c60bd42d481e906560f743e385570ab2126c4a68a09275e2f22504c3dd0f8e126c2d4870303760c9c38386fd036a18eca1d82d905ae1b6c008836103ce079412e918904924e9c33d494d87ba1f1c573866b0c762f2249dc3dd0f8e155c2ac8a09159e253458582f715b2065449d494d94122b3c17d82f3187a0f743e381951299282626e8a0906564e741ee87c7159e334636d85570ab2126c0cb8544959f2b3c58582fd14ed2b3e17c82fb157d28261958703037607a419383dd0f8e155c2ac8a09093a2b3c17d82f3279a30f2567ca0919a20f743e393e5159d4e7e253811894130cac1ee87c721864e645048acf05be2b62020c237003a01941c78040948f291c0128021143d291e54c801d148d4e769ce939f151e0bcc549539f85f20bfc5f5539d95aa29dc17a8ad899a30b941708b0a974b155c2ae843f17492bd69cf83d8955715642ad88eb227e334455546318c5e18c4a5a8af4958f17642ed8aeb273a2b1aa5ad391159d277e4ef8c6894ab06fc2ab81ad0aba03848578a549953134c19e4ba5a15e2e924efc3e31951108621089dea9671fac3a48b6aa9630b0c8e6538ba71629da020c043008152be2ab855d257210e457754ad8052028ca55c01300f14e2e0a28ad4a1f70bbc56a4be397c60bc467a4cd199a20c1457a48eb91d62afc53b82ef151523ae4758be705da2c2a1eed3892716155c2ae843707b9336602180450081328e0068cd8992316542cc8b0a87bb0f741f583e519210f7665183dd197139f6380930a95fb0e741cd800d21f51b2632985270d912b2e2979402954f2a9c57e478ba2ee17ea20cc4e108321f643c549f59cfa0c1456544218842108c4fa4ccda66e08dc66654a9a22e192a6e9c3051ba5529e7aa8fa905de398a5b5c1c701a129ce28f8a728d6737446dd82ef1b15119635984651735015e02b8b6aa94b023c2f38266a90f0584a43547987ae178c3714e719d3a0bc4738546181820062308c1c70c2105de3538176a55714d495554338db618e49b6918c925f108c49753f981d6114a9f8c98727af242443e535781024fe2870d12b0c95175638086f30d41174e11c90e103c915de2ea85770ba516ee2dd9432977343ac6ee93f117712b365668e56a547053460950eda1da0e1257ec2cb15fa088456851dd83665182672c1c519c944260e29478a1ef00a48844e4386ca390a299c6af0a652ade0138ab69dbb02fc9514d27a3ba349a5a7c05d169d0f1e1e390f696c3009c76e4a138c82284a592cb2516c1263e2d2898ea44b08ec9ab435181060d42551c3c31545)))) (q (q (ReplayFast.packedGroup 6 0x2b7c041826f072a09b46148d171d363a6411a861911b607d430a87b1003a4dec7488fcd240a3a4c92d80a7006a2eba614cbc715be09b46878c29012e09f2614c08307e6029a5d2cadf010609b45d28029014618945d280771a1d2e966148ba50c4a09146c24c298c4a43e456f8c29178d30be0d881a90331309625e845097af1be437786a0974b3c045e34b7f831e061c0e04adf84de2f5c6db48c181ba23023d8c26f1b4209fc6c8455b95ca366213ec37110f909ee8d4887c84df09f413d8bc7051a09b482b82290ab60d1c77b826f016e0a9414a868b0f6243543fd94848f634f2c67e8d6f27b240ea137c27d04f6156c77b8bc720ae09bc79b828d04da2fac81a87b11ade0ae615582b916fd1ec613e827b04da09bc79b8bc7051a156c77b87b104f609f482b8599045209bc79b826d2096187c3b48ba51add156e2ad827d04f609bc79b8bc704da0a5c1ca8c2501ba2b7c460c03111812b7e70391e305f20bb47fd8fcb062a18ec16b82d906a62b7a460c8c126ae287a612cc2518530a5c8eb4c25852e0e5402680d90c2a381c0a682f91ff5156e13e827b04da09bc79b8bc7052e0e540528c1d0ab6381c61291e28ab7020c2ad818900aa1852612c2f905da3fec3958fca856b22fc15a884c9843072479d4c1b9ffa0c146f34ad995b2413260ac67909b93046865860c97f7009c2cc8c6516d92fc601a80a297d700d47894be38e0e163a5e3cbc704da2f8c138827f1caa4ddc729862317cf1c7c6bf4be3978e09b474d82731c9e4aec2c294a51d2647a45d74bdd841a1bf40b092c697af09c413f8e54979f08f490544bf897e0eea0a3c147026a1c325e4c147026a0702155c0430b6a08d4010859705552f1e13d827d20ae2f1c3ac80db1ade007c2cc92e7018e394c9df861308660914739937d20752f1e3128e5297870cd49a64bbf8636082431092c685571da42e782ab1df92ebe1f18e8e974b00a47894b9185fa3a725c3c55704192e0e09b8b5f8e1a028a5aac149026e07025a1c621014d2cfe38f8622959b49640e04a1981e60062363c6c10d8e3e02352c1590d4a28622bfc57f15992c7e38e8b11a25a1b72585c2f905fa39b2582c2f91cc52bbe4fe84f695d704740804ae585f20bf4760457f860a4672229ce671e3e09dc7d943d98afe175c22984d907b12b7e07b81c083bf077c5884ad9860a380256ac63105b113ce27991dc959f27f427e4ac785fe0c046e84ac588a21b741c88384957f18fc1c44aab95560be41708dda955737bc1768fbe953b0bcc1708f50946f05a409dc165003104be018812f02761c3451b80a102fe173254ccd7922f23e741ed8f8e952710cc8784a8f870a3d7a545c1a9243d29f61c98121038129de617835c94e34dd478b4a5583961882523c1cf016e0702520ccdd1ce236424f4c9e9283520d646d883511b227a49b54a378e1a00c491680a0944b473c1534a1f80aa01440e04a0f81fe191463c4a09850a31fa4f0c045046e0074032452f8a5e50924efd2a5234d276e2d091e092a308d42da8ac4929f1bd40bf81c0895312a499d494d83ae39a249dc93b129a38cc23f8e0e929b11cc23a8e1692772f1c71c48b1811607022f7c8b10bde276a49ace6d1f7208bc6a548eb87aa0f4c2f184fa9183037430a405785322452005c00b00ad16ee00585ba905b002ca47482b801648c23bec00b0ef920a600594008c1b002c306480b80162e423e3c00b24710c4600583108817002c205476d801624d23aec00b1c5d1d6e0058b1e82bf002c0af470d801646ca31ec00b0c791c1e005943c8e07002ca1a46fd8016375a26fc00b09bd1bd60058bdc8dcf002c879465580162cfa31fc00b198918c6005863e8c43002c96246158016447a07cc00b01f1174e00592728b9b002c8a2455d801620b22adc00b10551566005880a8aaf002c8cb454d80161b9a26ec00b22a512c6005911a892b002c873445180161c320e0c00b038111261958b43118249821f9c00b012e0244865809b03920e5405b81c10c1a49640fa8f0a87bb002c31e876c864f002c02b83bc8587128458641e3885623820dfc7610e622db20ddc28522cd06d63178494835b162c335403f8c321e1a005c00b07ba1f1c0cb83dd0f8e155c2ac803f08e2150a020c21d064d00fe62e870719d21bd4310803f008206d4414894f037e155c0d6855d03c63adc01d80e1215e2e9452a8cb9037631320f1c00b051206d20ddcde124f2335a0dac041028a06ec005836507ba1f1c555844903c62c2c53b847d036a1a2c62e8c9105862bbc1f990d715bd0fce01f83dd0f8e157466b87a30e624c9c2e642c3807e03ac23e8a0f0c620fcc56f8cd70f421e9c3d187c910121cc49fc84510caa173425882c287e70f743e3855d09324e544d983f315d50b0e38986a507ba153430a8617232907c63ad81f0836b06ec55581e314ee2c2c23e8449074a06d402083dd0f8e155c38191df093205345238adf144a168402283990f561d0c03080c7295d078e4a88449074a06d40dd804107ba1f1c2ab8703157e008c0f1849918ba32448ef868b029a1374117918a83c706ec22481b5001601041ee87c703c646ac2d2814d09ba011416189ad075e09b40638776858706ec161444b845e441a224c1b50376156c2ae86fd0ba647449d3844918ba253c26e8215007e324418280230896) (ReplayFast.packedGroup 6 0x324406a82ad14fa432c04883892552334253bc1cf00ee2b94136824b048a0cd431291fd01aa1f0c79486f30e3e2afc1c18621063e29da794c1e905962e1c8808d0e9e174b34a444f018162519a77ec0251b152b961368ae50c0a0fcc55f4ae584da01dc0e78b1725764ce42c48585069e2b9419a91651da71bf41224ae5a6720d2495d8589162e073c03b92fb049248445ee40d98ab20e0a036c0d900d9156e2ad8ae505f638b2768c70d142109060a182409d970d2416b858d14b53ab634083288bab1c1c2ea4241828a090232ac1cb030a025c32a8c289d3b4bd48eb406d81a612540364e91810a1052747c4b30eb139c60408c68965f04cc3ac417d965e27347eb817c974f261c15bc9a710f909be018935682f34aec0ef40b184da05e4137883d04de02c40bc93fd056d27f606980d900524bcc04889fc84df02c4137826d174e39c464880291fd62d5403f80a29ce301dc0584ba7816205e45d34e6f8122496a72ac6bb25691d6638680a6816305e405887589ca7263c4e64e4f830a1c343be800d014538be31e846a9a9f2634190c64f131502c66a780b10122025c13781850c4a324486582ac852b0c8456a40b1816205e49df40b184da09bc6a792c7157e02c48b6829507012afe311871f07110a566a7817904de09b4122824b157e0c7419b8389052a18fa55fc20d2602170455f4e0f8dfa160c8f44de780160efa6ebc7070cd6160c3444db7943e08126c2c2ad0e1a05ba6a7c1791ca50c8619083190491343e2ab86fc99a30e0456b82d928711b662448b0c856b1b4c36c4271a69606a413842ad81ba03540e042719e92162437e417982f209c415691fd056930f67468e6f05e2363a387c00b0775148604b8c28870f152c2a384870c9505e615691db0e3e1bc41ca826f04da0e1c0bc8121148e50fc0e48a7d07060a5c8a3417984da09bc04182ad23b61c7c1c3817904e20ad20bcd1db0e3e1c9c391870f0c4a105c138839504de0d9405b91cb01ba30440f48f3b12ca260c4c38957131621f44c686730a4205e2608c185012e3342156c2711a1d082e0f09137001a082a138c2ad23b609c4393862523fa054c21c4bb7890224ea5d7c93b090a46c2308c4610a8109c6156921704e109fe5db86830b1d09c613f82ad0c2208ec1a382708c2309fc137826d07120e0c03a8baf26590aae2c6826884ff0ab490b82ab04de09b41c4838304fe353c124427f84de09b41c482ad23b60fcc3938625047209fa2b2c1c70c221ba42b24615930e261428393ce85570ab490b826d04de091414b824b072a0aac1c144198a3a10622eac63d09590ab61368c11187a36dc156861504de375c12481f703ea379c70790e50df602c42ea91771b0a18ec6234e0f951602ec9164de784da0a5487280bb04da00cc05146158c2a48026ebc26d182230f411c88f324bd36de016823b054202c40f342ad84da304461e826f07120ab412481f71b0a480487280bb28a9361614a86091af346242ea42ad84da304461e823911e60ab2666c68d199921962c48c4c883f218c20f88649a9f00cc5d74c3d987a09b46088d3980663c4a66ec48b09b530f6608826f04da02dc69c8c3d0702073c0198cdc987b0df461e916c9a7309b413783f3071133d607c846a8db31b642284387869e06141c34cef99de1204241900a99df4014242902499d311fc6f946818d0a1a042c74cdd872a097c1a789fda196070227ec9fd02d613f266cc2690b1a0b72205c71d0d2a102c8c44c658bc6114262ec4d10881304687c8077182131362c68688987b161452d4c119822092c136833b05291a6e34a869b08a130461379201049602dc1ca826d07e60aac1c04baf852e097c6084ba58d12114258ec45106c618c434442b9869e0e02155c34f0f8d0a0e34b869f08a109c631291db23960a0a137c26f04da09c48b3427f868e10e2139c957065e262a138c26f04da459463f85850162336495d82ab1e520ae45d2827118ca2c74346905b04e63ce2138c27104fe353a5d2d30b12010ae6155826d04de45942c28cd9257600ec10780c71ca6184c9d293fd175e44ac1248d7f174a39cc63282b9189a321c81d42ab84da09bc8b2858519b24aec01d8239047e317463282b9187a0aac6264cd984da09bc8b280b100662f4c051826d04de45940588bd30b0a00cc90c920103ea296c00c816519a30e548658a46999706ac0de80e0998b03840de91f69973021c0624c918dee1c243114c8da19e2e3a643c0210b2e4df2634c133027e0702632cf3504e6415a62ec27104fe3b4c7a58d3905563cfa626cd6f04e634da15ccf2d04e640d2156c03321f90aae15c82ad055530f676882731ded30de28f90aa97cf1754985420b8b06082a5e3c5c128b12ebe38f862301620a548dd86570ba92e961398f2d07c63cba56fd3590a8523060f482cb0382433437e47b18e3a1b7a30ac0b122c917ce941824484df18545e3826f0f623a6c8ed871f0be626323d8cbc70c2a2f9c8ed461584da497c5d28bc70c2a472c06d82451a1d18561368bc7072a2e9405b8adf0c2a23043d890a501b6031c1378baf1a2e3a6c748801d26f63a625d7c26d178e0e545d280b715be185446087b1214a184c06d80c704de09fc6908ead003a2eba614c20b24b243340e04baf9d9608d49be859123d2338a30acba501ba036c5e380b7018e)) (q (ReplayFast.packedGroup 6 0x24c04d8391040e1c8c31292fb26de037406a86a1096213bc37a8ecc901721ec9fe80d90132024c04d82070c4a0a24224880b06ca25941c890cb134e2362405c87b27fa189406a80d901ba1c8c311860125f6081c25886a10722026404984ef10163b32810c63b28753fe62a38f0b1e0f356c7b58235204121ee10380d910f64ff44b28ff9050a47f47834ff9889222ea43ac889066221d279acff91ebe08d46a94f079e0e3bb245dc8cd117622f41a288ce8f0f010c2da87869ddb22fc775d12527752d3e9e98ed704423df24aaceeb1ebe08747fc4897a0323bb47b3487b840e036439192fb0c46476c35085ff01360264560838526320a2a103c84f040d21de292852913ed204e639946e840f081c4c3470b90ee225a15bc2d50cfe0b5a103c32b040e0adc0e7833b02720364049809b0e3e2a4c2af86250f8632448ed8623082e03540e0819d0e1646b437186490a02126c2a1816d122a0a2c43d8b4f038a158c3f4881312ea1c64348867506d225525a7c87f11124f8c43a487b8c263cd47be470b81b2189420b80d5192207040a8809b06ca4f5a20cca4d0a66139c8ef42b7840e157c19580d910f6026c19d81450c4a105c06a8419050a077486c87c319221f1c0a882b726ea0d742a392cd222e1c2c85242b781360adc834851f10f10ade04d8b21056d1066103862502720cec06c809b0656324420c89a716432d3c43e4419840e21ec31280d501b2051464887c727fa0a2c20b833b0656073c590824501b2026485581f502d61062855cac10b1a23bc16b8e4320d1429653b84ad133221fc8f6899a99670a148b8943a90f721ec06c809b06ca0cac09c8cb3070a18944d3c417055a05440b692cd1117269c44593cf111141a64c6851d19cb4f3c4c5487b8676081e103887b01b20534103828723a647f438f86231c92226669288be90f71c7c31187c3067a17fc3008abe83d722fc49f81eb12ad21de43d8899068a21da5d7c08b04d529de8d88baf20d224ea4d4c9a710d1081e19e8723039e03643128433029a29dc09c84cf26de188c64891db040e0ee44d880d501360a14156921502a226a4672904990f22d3e1ba898c8833157c20c4a77829a18942198723039e03649b786231922476c10381390d3a134c53b89b101aa024c04c922b21d22d3a672c98d19ca21f281dd28d0a8d3fae07c88289f7f089c76240df8e3e324497d936f17ce15648c440d781be035c0e0427f84fe1142486c1e9059601349388a1e8aff040c2bf487190e224327bbc3031f213d2e2e7924316c113ae0f482cb039e49c42754f3f8c720402137c26f18d1036606c890492170ccc4854f3b811a0f4a79cca1f04113cde0488097003129561c48a550705139627285409d331bec3714ad195a23cdc74c822b1ad93cde11682371a2d2b467fc8e81045e354a510d49d0711084e1658ad1043e084c5104c878722321a568c2cb147208545684f29a5ee469c72a4d3d83d2081c2abc2cb0aad32365c78c8c9a6b16248914cd18b76379a646d24925da0ee2643ca3716a92fe60b584f88a07140c284486d8a0a147c4364bf386ae03ec16e4bbf8726433400c81c101f60ca23b1c16b0ec521be474851310dd112622492da8ccb1c1c3324b958d0617125abcf611eca0f847b54b4fa7d2006407c8b9496870e440e040d981b2189255fd1890dbd29de2678880916f00c437a4497a26e07842c184968cab160c2c5866489d7291c8f2431b810a13ac1e942658bca0992140c5e508a10366140826d01b21c8c53b88b723fa188c300916701aa037406d8393016209b45ab8e4d117e34945a78bbf27720c6c1c080130ca922de06c872304da020c8ed88b70c4529de06c87230d160a04058826d0c26031c06d916723b6188c9bb8e4916ae3c84692857710021d0400045218b4e0e7a25fc00b097e07021b6d05b1c0e0bc47e540d9850209b48b380d8869f3df469f82231dad036606c91fd0162393406a80dd050209b41a78a7d024241240c2800d07022afc9dc93bd22610d3e19e89651e01036664892fb01aa037406d8281016209b430980c7010629dc5f98a7d01b22d0c1a78c871afd0d3e041828104da4ce452d8bf9040207fc2ac852106da21e206cc34f01b1321e97d871f0c7e476c45b40d981b2296a5f9c33d12ca39647b78d3d1ec63db496d859f19a12d5e0588d3494ef020c06a80dd0866429453b8267001a16241de4b439cb63df469f822f1e510dde0588b57176a09dc564436d86ee0db44bb4a7781064ce46468b4285030a045f98a770f8609b463f91ad1afd2fce1408a7701622fcc86c8f7297e729dc0588bf31ef20fa47bf4bf3850229dc0638613041e02c421990d91ee63df42cb8c871eea39cc76b85b500ee2fca79ad0d91ee6165c063820f1e6a3dd47398ed70b6a036c5f9cd3f0042010c5f94f35a1b23dcc643c0c7041e321c03b8d3e9e5f36fc1828f80850301dc1228a77018e184c10780b104da18949d28e4d01aa0374739808322fe188c794828123d200d42c280a72576296c0fa8621217203dc00c428181620a047348d111cbe321c72e428181620a047c78d491f6e2fec7ca4f299cb63df469f8f750b32334600f937c95cb3dfc7bb83e31ee509d60588b5704ea2b221b8c37106e6222a20cc97f131a261c4b68419130929de1368ae514ee00cc82481cf0c4a) (q (ReplayFast.packedGroup 6 0xbc45c2511b831a06140e050899b7e3e041788f5094ef371c1818fa8945f42246c5499f9276391a07bc0f7145d24ee53b893b0906267a100c2010cf544062cc924503b13fae058822913590f4663283d09f2f37042398dc891e70a8c47944f389e63faa72fcdcd1f720bc47ac4dc39b86397c7cb50fda18218ec5a1c0fb01ee2d0c16b4b0b961639646de83051ee143ee63283d6a1f336f47b882f11e9d43ce17f82ed1ea134e672d89ad1ee51a8638e86a09677466459d8d38a1e339646de82ed1e9d439e9ee870698cb177c63250ab86063ee22f1c5df0bc60a0a852c4e308d12c2e5858d8b05f6374272fc3051cbd42261818e6c844b08cc1128ebca0db16649a74b05960a371a80dcb65234e15fa359c6b31cd140469bc93210c16528a797cf2f1cb53cfe32e84dc92c7258c7424f219b8e0c147d4491d8bca178434d4841923a2102359cdcd060a3ee22bfc57f0d65393672694a49677466459d848121393c1e1fc935d23f53b76644892e8d6f4f6c1ea83d30d6e1a6a5bacb75257d0ac615888869cf339e47dc82fd1b993b2e273846c9cfb054c8c190a29cf308846d282fd1dc1393695f90ea9c8f391c4614835882e20d26c2c161175d247e0279408923b2474215891e982310dc20a892fa54e290c99448e39f0236fc2428f72907730447c641e39076238c41d892f03c521ce9589280856321a415888729a7341d4241906e98233b6410b8e5c85474c540269313016e0a8a5f9c68124352ede6e68e6905da3d62229c0b108a52bbe09093f682ef0dac0bb46c986ea1b22565c47b27f5057e0e4815e90e302c479042bd81620af21b8c37110e12ade1438eca952702446084271852e09c242bc58510ad1e5e294879693db02c472642bf81620afa43dc03713d9202e43d880a8c570a143154a47850a34e251cc28524d126a61ca8a4691ef1c8456548d9804e4b7a445c0b1156d213e08f8edc908f190c5f9455783d2155a366c7110d9914661b585188f2f0dbc3cb476984461da23f8c48b16891c2e05889048c8f0bfc1808df8886b191c1f484348c8f404c1ed901a8ab71c2c51c44f79b8239741768f5288c7256c198899888673e4472e83051b8110662ad9308855f2134157893e840f003ca5541698c763cfa06bc84f01ad036618082eb1cf1035e10380d7239a03640b4871f0832081c1c981210c4a0ab404c80d725f61f0c8ed862324220ca42ac91ad0dc64224505849b0516477ca198bae82d310641038393024218941568151082e036404d80d725f61f0c908832b08660a141ae942f02d2261a219c62508661f0c20c841701b2026c14590eb08c619a424d848b09ee23644c344b185fe36b2231c0d90c4a081c09080d725f648440a2832b07260ab40a8809b082e261c72181688833081c1c981210c4a0ab40e780d90136035c231828723fa12c438f837b25f61f0c3119211065231cc9dc9089002a36141b281510832303427b848b130e262c4c087f110f912c606c8365040e0e4c0908625055a105c04d80d725f64844195838502da12c22f4c3ed1f4505a6445851f0c8d04a6866832481af081c1c980d901ae189404c809301aa036c06e90cd0672470c269894e81af118c103839301b204843128417086617a486c89a9059a035c04d8099055a0a2490a81e502da160c2d4913528e605a418a81290772051442348d99a9e261443e92f91319211e2a384b709922364423888990f251ba423cdab11ee2d920b4c54702a204848e1810328de05a42a38f0b1e0e22fa0b4c1691192211c434416982d2211c1ba89aa908f4b3442341698666222206bc0d702d24bc24d4c121072602644d482ac93db298c9da49a981f627b40f245e98c4a081c090839301b22a4c3128433082e081c09084630726036404d80990126036c156815101f605bc86e82db0b1616342c3912b15de14042f4831523963494135828b06ca26a446445e98bd2470a549c2ad06960d4c145499f88ee2edc83645ff8bfe3d9a385c70b07ce0fac8044975902a475a46cc5471186236453b49638452406247bc21d11ed21e64cd837510fd1856322936d21b913be4ba88788963262c30a898c88c701dc0e78207066a04840a780d9013612c426984628963024c19a8077039e04840a784b103f2485495784d701e643d2258c33500ee0922103c0d9040e12c403b9495039e13bc04c80932196189464880d901321c7c06a894f0946258c311489da1b2092a385d01b20020fb480b45ff9ede0fa47b044ef89de12c410380d9274a189464884170136024c04c93fd01aa0374125828921b25254865894f093a0ab40a885ff02da3cec590946e8bff2c844c389090e1513be103872301be476c258820701b239f4a3b872301364ff4124824b03d20a2414281dd05964c2c31287c326de23e42ff8c732602267c06e84ef0c7245c400a8d850a9613da43bc877114e148c44e44b189621c7c103862523b6188c6488e4927fa035406e80d90132024c38f8a9321963b3424a894f242a132444089b09ff30f8c8084a39a04640141f49016945f03ec0e0487b8596087c10c8a2e90170b2c5c4821b147112c610380d910f6026c9fe880b09624e94852828521b24dd489a89650a8e3fe446492cd204640441f19004a14b4ff41039069889222fa4d3c16505592366966886e896321ec9fe80d90132) (ReplayFast.packedGroup 6 0x33aa32cc6591301263e795898f22814be68778412a5d3024c03652e787220b524ffc16b13fd4b964e085cb13854b7e660842c8e1f2c6c38749a78722269a96dc7212805409e21890269297486c9a6485b9296216a90dc15324354b66a1580bf01860eea906c81d241a4a32784cd8104363c2290dd21b1ce6160c974449189222d128c3c4c5230d48869108e66a59b126c0a28ad8a59752a416b52c581aa4b2a95acf791f520c0473152ada6c24ca28a3d2a70829376e8a382ff05ce376a954cd25062a367e6cf857ea54312147c3528f940a049c16a528da39e0a7a90ccedb1f4a088c6a14fc5a432380482682f11f8942b60fa80189a67087411a8d329f9307142b44d1d846a08a468e485fa15a10a4212885e9dc7486c9244d4da96615824a8c2f128fa16847718fc912a23532945d0dd0959224638c8690911f22444de8513111d22462858525112149e60ff833ca4e715ac49d52698d6248c2930c4cd2295346611a82291a31496ea1688be9f13054c95390a29127224ca0b486390c62702449c4771f11145e29285171125492e72e8f8d045e3502922c095013a00625cbc315172d3bbe17490f31cad377e873866a91470b9c17f8dde8a133bbc4518508a487396c7be8d3f1eea3274022935297872f0c12252399b6637ec7028d01251e369a82ec96f06d221fa6b9c9ad20ba31646b95231848a0cd45c34e539ca605f2910c9ad1f15487e25b91a6a437054c739881d283e0a7a89dc2392275486690c8ddb06063f8290cc2e905d638b243cc8792092190449d52019e1621ba53bca771ef140c60f482ca9e67091419b86fc9de73bcc6b590311e664a3c82851fd8e5e398c7d2822f1a8547de8e790e4991b399c7d8822f1a890d5e1c983b9191a1c0c5c783bb0b16014c1ab51ad85d236628a1d249040a392402884149c1b38344d68d98a1df02f4a30509b80a2104a0b2d1c125de0594860486fa0c626b475d486d8de651d22fec86d10dd139e2fe833c87670ecc5ca418b94263b5466884e70eb9060e0c5818303810dbe9ba836e8c874a64039864325810d5e0e0835722fd41ae35792209e57263c8a148a7802a33aa452c5230a4a142c452427f8de209fa320d3751e2e0d741ad864126d9228e28585251145143e0b184f88a1b3cac9ba850f114e1434451427f8df21c0413f4fc781b23f1a81dd37525413a8e07e909a96870b5c9ee882a81b3036476482e71fd12cde5a182d88a8b27743348b211e16151482a4a7194e22cda56ccad91d463b041818d989217242c454502d83122d7a805c18f030e1df210fc21f1d871c8c26a91ca9c633b0c8358e3108f2384a10fc2492076087a4ccc7c32359087e10f89991dd606440c981150492513c33488e52056402c1f69024933326648f6821e9333266412491669333343412388be865f256c1978998a0032c547fbc3e907be40b2776c10d0226060c8e78c6888c7118c4614ed5836206f4668421f9dda087a340c07f0829087e124903b043e1c7c34086250c4631cc7fc421fa34a46a4124868101ae3b5431582890f864bec1b0881f1fee087c45f4ff79dd650348008ff69dab092476a903ba5f64f8276aca8b0492035c76a90ef055d3b5668691a904da184c76a46818d023bb606b920f00fe02046488c68993f01fc634468184923bb464f903b01ae021405080330c4a31cc59f91530a8e16b44b29307103e0f343404c9f84923bb48d28c9f20770744a138964993f035c64f924b27c13bb61248eec993f4c1c4b3c6030f86188c38f903a9293330408c468f8e32252438c868e90eb10041934331804a0084680421f8662087c11882191a5113be340881e866313bc1988875193e259a8f6c09d012a22c68659192810f021c4584e9f80223a7a8f0ce55294a192a580c3b90776162458051d18e46472e06b91c9a71e188a8dec6d110593d2e52185408bcb179493f4cef9f023dfc3608f7a843f3b5c10f8d3e98cb3194891412b825633ba2eac4c70baa461a748c07f1d213b567b08ed51eda3964a4185b51e953b760478edca3670a3c3b4502387c6355a6fcc193241d33be06092d899d333bc6f48ce91bf10a0658b828114b5404e37c921aa0134b049ba94129e7746149ba8f3a9fff161c0f34ff9a0123ffc1f68ff8a013402481183e1202546c632d86630b1d401604e809524353ffe80283e51ffd46ae38680a0855f0abc45f463d8c7a119a800cff107da3fea7cece550a8d20e630285fa86670ccc45f4837906e4a2c41c48dd886a4024a02900091af0f847ce479d91ba1e7446b51958aae3ce2260c4c119e923860c980a4917303dc16c42919172238414888e8a2f3035c21c43338666262a859d0b322f246547c0519d8c1e46728d4c0d70149467606182a68b7711442dd868882df004c0b78a1ea3330fc49c24061804201828cbc021004a33fa80cc35302dd3fd680c8d59045e3a12740c3011fe9306e60d8e80a32b0bec72d517f81ee0b6a8bcd0b31ebd454e24d854a8f2750343c985cb09dd080633e9177040144c64c585cb13110dbe43f899b06de25ba4d5d131077d25c64c689870a0e26121b5c97106d626aa8a3cfc505da3802751c30125c92b6656c8e949b37366c7514863883610a4431514582d63cea100c20109b944fe18b834b038129067218a40a2631af42dd5125a54e104288fca831776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394a73bc289048a0ddc54a8139055a035c26884370676132480c86d70da2198c32d8557154a39da80cc28701ae134421b815305122f0c1bb8a9502720ab4728820f08e2031c7294d359a6a034c06a80b90166035c2688ca9014e0b040198fe7848a09c475bc1df120934d61bb81cf1a6a050409a80711d6e3dde54a87589a6b34d4041808106ee28842d187c69a6b34d46544e9da5b22f0a69ac3810722073c3e382b902da038469a8033014d34d626880a701ae003421b815317860914980820d1a6a4b12512ca25103d383e45c93dd12450c8e19183250b8247926c0d1b525e92aae555949a9103321c1c041eb83d60b2a153d205054e46744404d1d9eee370257ac0fd15e92f760d981b101ee4302592c1ff25da347257ac08d09e22bd2556c5ab26390dde86c8aad01b6034c06b8377093e132426884a1263a160c9908b251bc60b0420c4b25826e4d4440a4725872629f407b8724955b43641bb906906ee092a2fed2f721d909ee13d898686ef05342fe8115093e073c06b809b06ee29ac24c84d123d243642c185850b0e141c05b80b901aa3d2416081df29021cbc4558335048a2f7416b45078c1a141c0cc81b322fd141e0c28a7d05ad0dde2fe8115093e04e424490d906ee290404b818502023a721bbc5fd23d216142c190d90272134404d8091012e045424f81cf01ae035421b860d14b6054c52084992236061437b86ff26a22c94556837711821b7412285069a3b0ee44d845fd828a17f2669cd1d1b0123ae158851f12891c9604590188bfb43640a68725006a332c93881cf0152038424481390bfa083c6928db7283a4bd22fec7250912134424c849f029a332c0e7813924e2038405c870d01ae334c47582c109f217f45614cd3829a0cd40e78ccb24e202a470782448e4b1c94107916b029a127c9548ca8986f07fc0b58f888e4b127c24c84c909a2134c2448cd30272073c06b803523d2035486c84370b0616142c38c37072a4b640a98255068e183c7c4828722fe1c943728873215a22ea61bc0d5029a073c06b8fe7244e035c21b80d50126105c0a681cf048a2f0c0ce88c1082a448c97b8baf268a0d944b6887d186e261a7f3c8bf066a09140f482cb117215fa669c139039e334a7e1c0d7015217b273bc68923b9334e604803501ae47a406a8583014e10dc9639229256d249e041892697631bfc36f479387222e343c98bb08f3b234446d879d10d52bde1c88c2b0f26334a556caf717b20bb45564ddb9bb639dc8d68e949d8f411c71382ff1d7538de7638e3705da3f9a7adcfbb1eb60bc46e74f57836e040487748b39ef63ed41758f56915f40dc7e182f11bf5088e1118fb8915b0a141504507915a22bc28388b29e130f9c7c74f05a0ce457c7154d199a323c12696cf09046a08746964e1d87da0f8c70e50f3a90639742cc8f8ca01f469c2358125201d4146052818f16bd09d613a8b8c9b770b9c6dd502d83e60d1a804ccfb2286352a3dec51d0f793f6e7138fdb05e2424279dcdbf21e6396a56ac0191e76027a491d2e715a9248605280312059240e47584f891ff23fc4908923068a240a7dfc07f0189246648c8fb49f3b34944614b1d9f3a0e124f2c6bb02da155c58e49638a9e154c2aa89e4844b3efc11289629f7f3e94731822d1ecd36067df8d8095e3398c7bc82ff1b8d269624f8b0c90433dec823861f20a101062cb80408f7b14144d246cb9ada086c77a413b86b62bc409d43ef87de1b2c3de8820822304442a64ff5821a15327a1c29719713af66808e05045e36426becfdb208e0b9c75d450da592143268dcff51d7a35f41168d1a9d7b08dc1158ebc910722142828882987f0b3461f4f3ba4b204023c3c78718fd1a9610d86a4808300840204e85843a4a42718d2bd0c8d375e96992de9b9743ac8044daba1d63cea1b9c37317a10ece30583b284e306c41384cb38bc23a1258ec39116390a56378829497f71bc46eb4bdd87222f72275d1a309d51e1e1448cb28d4b18643c345158a2a1a925a7c22f17f5253e018894e808316d40204abf810a51e24aacb4f12a9219e38e8abe88431c747a1441f90ce108420f491b8c8e01cc7de49199b960bc47ab484393f638c41108daa907f246c41f8843084624624bbc48d243d1086215842086e70d9c1b98976a5c33e245218e7ca24b44948ce4eed884e4faa07dc2d905ae03ec8c24e8585363d22494c335284d211629b846c884b24a42128427108924a64218429125138269da8073024218326c7d1cf22ee439260dc49903310ace159884a8a9b07a4165854c97230e5477646478c8e382460d8b911b21306e17b82f51b45191e60d86471d1a0c0c6c74e819d024b8417b82fb1d293a069708e811d094d4e0e393dea69f10f48578418a6974d3c9a54e0985f20bcc17d8e08a15b095c8564a258e02289237ac0370de93d3e7af8f7105d63d3a9a7d34f1ba20bd47c0534f85ee0bf46df534b9ebe3dc41818dbca65b03dc16a5141895e4502993c1bd0e121dc276ac1a91da94c567018e97060a4152286c50d13294c263b8840f0c160efa8a1c3051a214236a288e389c4b423424184751c4942ee1118da48e771cec8519142987f42ec00c49af987e26ba845d08d211611f47134fab9f56372c23e8fb4a11b38b4846847721214c1e0fa9280a283350c7318f9327aa3e92795cc790b16) (ReplayFast.packedGroup 6 0x26c01f806b022e04541bb813700c24bcc4fe8f3716ce168c131406181ae00fc03b813701a6018408b811506ee2a4c88d8a950bda4c6c5418b8905fa2eea030c14d007f045c04d806122ce045c04b81150122018476684d1013605c41bb847101ae0cd41f981e718fe16442c2858724fe00fc05c80d525ea3a2416080e31e0a17bc29f925705ae3f6c1f683e520bd00fe030811707e6026c04b811501223b340f3858524fe161c63f8239066a083c53584c906ee031c30682d702ca4aac01f8d311e6e2d9c131c487020100fe238803d002a11bca349421007d059604d81972236295437b86ff0db9018608b8091012e04547668377022e0454268809b012e073c0b8847101ae098c03080e124e202e497a8b670582038c29f849b131e17bc7824061822e025c131813906ee045454a82ad24b200f426880d7086e4aac2698165013611c406388bf1a4a01647c485ed21e644c492580611a8d098e06b816502720ddc08b8115152a134404d81cf099211c4063818515260ab43878b1b058217b48798f931f0e350c022806082cb045c0b283f32556134408a80d71786098c9388de316ce0b0424d8ad884c7045c0b283f30272026c04880d50c1a098c192c9ed1209059608b833502720ddc08a8a9509a2026c0e780d7030a446c1568b1b05823f9a08bc11701b6034c03b807100d6059409081cf07261c341bb84c909a605342df8815003203dc19283230e024afc872939b04df0ccc46e41178662045c269826f117212742518333117e112414484ff1e6922e60a2833091073dcc0308d3e8663045c0b284d304de04840e780d7284e1324268833101c202a405c82c1117e489c8988fa48663035c04c8393055a10dc45f833105120a1498c8153244e44c46e690ab1ef90cc645f8d25240a0c541988c37244d138614388bf02a63494913831509c121be4a2890905610ebe89888be822f05940908393039e0ebc08b8758875f09bc0b281cf22ce509c19c80d7075e0c543c7c9050162138619888be875f459c44c4331a2622eda137c1650242073c1c9870d066a519495781f9049105960b280db01a601dc038806b06ee0cc41378093255e432c26983af050a2a5440a8965254e23721d7c1650662134c26880db00ee035c4798965244e44447b3426f84de059419880770e16034c038806b09a6321c4b28f231ebd0cc60a6816484f725ac4e589d1137225f4975878f09c1066e4e3819b20ea166c839419b8b26066a01fc33104f600fc1d78aa10b3a415a01fcd291ada34dc6b785b5007d09ee43790348337165483b416584f6024c137809902ca3b34957803d09461274269837708e2031c139819b09ff1b94590419b9aa63fc47fe85a100c1059665480d706ee09ec0a284d10992024c1378099219609b423881cf018e083c0b280e1199649c405c870f0582066c59088af25de46343588dab050a445c27f8e0d259a3b1c0b98882833740bc6b4904b207216747eb4165841e134c268827b04de0ddc238892f03ba0a1411c819b0936059445780c70d4a3bcc43e851f130d1a9669f8ed700860cc20cdc27b125e0a1411c80d5041e0ddc0a2809304de02648658471039e031c0cd8b210dca25442d188b9038203dc2c6921514c200f458e86a5138e0ebc4f283e31af60c0c68249e59b120c0c68446a58d4a279470a4b1d9a3a2c744e38303075e33ea4a8cb21238222be882887c83371344195841704f624bc142823901aa0ddc0a284d30992024c1378099219611c40e7819b222e168c25681c10a0205445d343319ee634fc5508f7c8337031c1b688af2112304419892390336262c4c1898712a21e22608c8af07da2e9a497c4d104f6035c21b80d506ee051426984c9012609bc04c90cb039e0a2c54a81c11822340c5908e430cc6196c8538aa5125e2f0c9624d03851610dc107826d08e234e4520849b1a064814493914b146642b2681cedd28dd30461a9932c964f1bdc93b416582ca45c43334b1d9a962a847dc46a5963a0c0c7098db51a061a946d44b1d9dfe41d46bb86a51e8127961819076924f0674608486fa066358c77886a51e591ffe13e890484f71ffc13d916f0266045c0a281cf049207a416587588fff134413781cf04f600cc8b381e70b06161c3ff8a8b23862c9c76692c70ff222e404284b301ae10dc962824925c24c023ffc03303ce16448b3820f06ee11c40638239120a02c413e8f731a7e361c76b427b84f641a4654827b86ee1324137827a854709f479d427b841e11c40638245240a241405890f304fa3dcc69f8fd71ee909be13d814304de0a243ff426f84f6043c08b92f507020e44137427b90de09ec04980991d9a01dc14382a3051209ec60988be8ec74c8480885890ec5220606b92c512960922437c86f01a601c4035888090df0e241c086b104f61ffc01981e71d9a161c49347ff84f6092c834427b828a09ea030c06100421ffa394c0c71b5a26b46b9906e870f3a8c962427b829a32a419d81cf09920ddc69a8289152a0a1c23884d1163a475c06b80b9058249c4054820f04da091437e85bd0b121704744827b070a1ca41c389e5240109ee160826d056a47d413d886e963b34d41bb8289152a04e41568e51050e035c268843702a60cec107826d08e2031c5e18e77070a2c740b68f0b203223bc89192c5033a488280cc20f08e2)) (q (ReplayFast.packedGroup 6 0x5140b39117048a08340d68d2282cf01dc07e80b7016a2f0c01f81bd23be1bc437c9230824f035407ec08b00ee0264049803f039e03f419d8249024e524a07ec07701160264049803f039e432c07e814f0492049e81888b681fb022c03b91d7024e15ac07e82890132024c865803f02ce48544d3816f164e19a48248d4f187105be045807723ae049c218816701fa48541428239053e05142b585710512026404990cb007e48ac0e780d7055a03e44e8914512761b944444167811601dc07e8285047205148eb81270ad610c426682890132024c865803f245626c48138b01035a1b9443c946e824f022c03b8099012603f486591d7007e073c06b84d7086e05bc90a8127029e09248188494824f022c03b80fd0132024c865803f09ae035c8eb843702de485491581cf028a049c2a18a3302ce11842d18100824f00fc26b808b01ae01dc8eb843701fa08e41d980990126432c0b792150512077413d81270cd6163c55286e5258a0f342a2427b807e135c04580d700ee475c21b80fd04720ecc0a280990126432c0b79215134e0a1414481dd2456031c25b83f909fa142428b88af1de505be03b803f105e04ac11c91c281fb01dc045803f23ae48ac04c820f04da073c06b824b048a0cac0a28139066a07a454a8ce3055a03f426684310ae215ac0b7921502d6269c07b827f111e09ec155ce370c323f9213fc88f055648820bec0c702f905be9028077041e00fc0e780d7018e00540fe81f506ee01840be866921ce19ac344845d08a21abc358816e81fb022c03b91d7049604e401f922b028a2a541568245066a035c04c8093041e073c063843704fe48540b580f701fa150c284834b035a08340a98ddd050e0e1a28bd41713010d2e49d8a41050e252c729427f8116035c03b91d7086e0fc41258139007e48ac0a28a95055a054419a8245082e09b40e7803d03ea016413f8bdd0cd20d2c28b819d258a4ca4145836527e1145e06388af248621f460689090546145c4df434b81ae09b4063816d06f6150c284828b124e0a8a13fc08b00ee091402c81f5002a035c8eb8437007e135c12581392456051454a82ad039e0fdc1a5944102de15fc0ce92c51d460f3413f91de8697091402c81f5002a00f406b8ce30126083c13680c702da150c28482a3033a4b1495383d7051616341a5846d02f90a8e6a28fb1221e399a045c08b00ee446415145cb982622aa151c08b028604dc03881cf13ea3dda08bd2e511a5022e0e7808b022e038466584b30546130e0e792710152332c26a84cf007e051419d83390d3a3f0c6db91671a4a22a4261878e822f172c8b38117089222fc2e5c117011613540e7824b049200cc0f482cb0eb224a42e5475980662cba2e5c0d72386524c0418085086e22040a99386822f00fc91580d50116133c0a2833b06721a748b38a950f8e2414058878f03ae15fc13e8e511cb5022e0459167022d0a8e54580310eb1045e08b8449011622fa08bc1cf0272045c66582a300661d62151c5cb039e045c07080b5016649c40548ccb011600fc0a282a31b6e3ce49ad8315035a29523c7d01b11851a0e4ee8f808b97022c19e81170162073c07080b5016649c4054827d117e34940eb935b062a288472d44c3839e038405c80a9007e035c063839b0b06161422e84eb198a3d24692883503bd045e0459167022d0c96469886b0a4a0aaa15cc0b1138627042e5894c856b08a484b42ab92f22974a0b42a39a4a22a208bc905007e0ad40458139028a48ac54a82ad01aa073c15581170c760a8a15ac145007e022c09c80b1067a48ac54a82ad0556185418a8b651f390aae06b878e854733dc4f6417d927605f2045c08b049207a4165824b0066073c747808b04920a8c12581e9059600cc0e780d50ad61d640998033014e020c0e7803f01ae31fc8b2858705561b944be42a3839e022c1258033049207a4165803f09ae048c3ac408b811645942c28c7f00760cd40a2803f039e0a8c07080a924e23d2448280b104fa0ad488b89e4856b288484442a3811645942c38c7f00660cd40e780d5166e4b5409c803f039e035c3ac81b30dee1bfc51086df12f9022e19a8145007e073c12281e905960a8c04580e101522434138820d260217040d682b925b61c8456b82b51246290215cc3890649022e19a82450546133409c81cf03d20b2c0a2803f01ae035415684310ae215ac2618c0301160ae41ac8bfb1481130e482803f13da114c1c0816d111d0e1e6d688a328dd0a8e09c81cf048a07a41658335028a035c1c380b7015226a421b815301160ae448280b105450e1e19a8245007e135c0f482cb027205145e192c7041a4c042c4858b0d0606b495d84c3141e0e1c9388a55944229021c3c03f09ae130c06b82ad26da0e1a4fac03f245527965b2898093a3439c26d49cb85aa0b5c0088ffe86b30d648ee49c78daa1b3c8ee435986b20a024bec37112d727742f7905a92a3273469183e913ea3fbc76782ed1c7d24be07c837691fb016400c48b987d6527a40ac9b1177d1bf65fd84508b7f07a41659427234a1bf227ac4f507ad13fe9528cb109ad0cb619688fc86ef33d49ee8e2e835b160c0d6435389ea43ea198d30523790aaea1391a5166e2882131d16121ce19ac367858308ba2e92045c08b01ee0d4c66c411781160d4c155917e80c303dc707403f822e) (q (ReplayFast.packedGroup 6 0x2d606b80b3024e0184045803f039e48ac07e80b5026e034c0e29227281617fa05ac0fd0116026404980b3024e01840e780e124e212cc05a8a8b14320c8c1998db71dd507ae04c8093039e432c0f580d325e2059c07b8323262507ae04c80932196073c766927102ce525c6db80f30645071619180f7292d05f601f941524de470a0b9cc39090a2a420b7c225244a059e44b93ab1f4a088476d412781b60184045803f01fa202c0e7809301320354865894f1d9903f605988be81f7045c2318e471ed9023620a808d09ea4772030c0b3039e035c0a6806109aa0ce407d80e1199602a493880b91b6e0b049139219117d03ee030869d067213542678139028a0534059808b007e073c06b8437017248ac0938167036603ec91392d90c1e03f20b3c1cf135207ac0e040fb886e1a7434f81b301f603f437d860f117e1b7c69e8b21069d03ee0d9869d0d3e1a5c90283ff09e60a0c5b2884701f6230c43f88b302a205cc1a7412781ae0a241438a9502a60ab4728812682a3373485d8cfa81fb1a7c34b8415050602341a940fb89da150a030c14d0166022c0e780d700c24c0c07d80e10152026405c931902ce02cc030808b029a03ec04c9319039e038405c92710152332c06b826d007e303433481ad25b60c9c26b82c1244e450207dc0b300c2022c04c931901264c0c07e934501f610c4875814501aa073c2b5803f067a19a491d8725111e0e1a07dc03f09ae02cc030808b01324c6404980d7260603f49a28145152a035409c814d039e0cf434380fb02a22d0440a922701f20a644394151816601840458099263203f401f84d7067a1a1c33480d7086e4c0c09c8145152a0ab406a81cf076a0ffc1fc921502d6271c07b8509070d03ee05980d7028a03ec1d78e6905fe373207ec139028a018498180b30116026498c8a95055a035406b814d007e073c6068287067a19a436b86d101fa133452e8151244e0a7c87281ff062a31cc0b58981111e36b40b782b51a3105be15588da82a32a541928d25191a0c74447845118e64d9207ec33d028a0534270843680c304e403089a901ae02cc0a6808b007e073c07e828902a205bc07080b9244e05f4590868282fb48ac04988f707a62a620b7c13900c226a405981cf01aa0ab453e81ea82a3022c07e8289007e48ac09c80611352035c0598145039e05bc58d82ad05820ebc0a8416f8dee1bfc36f87930a9623ac57b40fd807e48ac045813900c226a406b80b3028a073c54a8b1b055a03f40b3c28b21d6489c54c40fd81160a1c09c8061039e051401f922b152a07041568b1b013226a406b80b3029a03f4913816706ca035c19e89dd070a360449a8e550f39059e0e792db0e421b4c45f91951a4903f60308139055a073c58d803f245626a406b80b3028a0b0407e81519f4a38a48499065090a391a07ec0b301ae0eba030c0d7016605140a6808b007e073c0308b0d24e20a241428151099a10c42b8856b0dca21e40d8816701fa204c87240fd81fa267a0b3cf7f1ee60fb47bd415181160534030828524e2035c21b8153007e105c1448b0d02a202cc0a2816702fa05bc30a89e482fb0544059803f01ae391c47582b1128a07142b187e7225e04240ba416f875e3ee41758f5882cf21bc07dc3af1ef901860d881cf036603ec07b80b3011601840a681cf242a02a401f80d702ce135c21b812b076a054c18a8255251d059e0a692150272133496c85b1136101860d881cf036603ec07b814d0166022c01f92710126026490a80610862135c0958315194a31e2030c1b3036204e40a681cf01ae10dc266857100c20d5c18a8319102903ee0598145011603ec0b38153050e29020b3c0d7024f489c2bf40fb811602cc0d880fb029a049c8a7856b099a00fc9158099012604e40a292d9131e06cc0d881cf067a2c9400c80f91b3e05f2093c0d7016606c407d84cd007e48ac0a2814d039e49c42b8856b01fa24ec08b8b2a81fb06cc0d8892e81f705340e780d722a902ce045803f039e035c03b80fd036206dc0de80b3016a02dc05c80fb09aa0cec0a78127006e28648e6843705820a24142813b02ce1a6487382492876343c36786af0a1222bc8234167858210dc85b412780ee365407dc0fd017202dc05a80b3037a06dc0458077007e073c06b80fb029e049c0b381dd01aa05bc3268dde82df02d40598077036e073c0a7803714320a24142813b0172035c85b8895111a0da40b7426384e623720b7d0b7216226220b3c07701f6092a093c4d7049600dc50c90d321ea09241068e730b82477a07dc0fd017202dc0de81b70362022c01f80d7028a0cd4093922b01f613340b381dd05120a14a4b816f234e09ec2b6826314261b7c59089dd06da40dc1f4904c84f74b6c3348b2113ba413445c905482df035c080875702de15b45a1937525de15220b7c0d725b640ec49d8879111e20844e0416781fa03ec2668127007e48ac19a8145016e02d40b3803f234e01dc122820d035a25420b3c0fd036e06f40e781b101f61334387808b00ee049c01f922b066a051405b80b5041e09b4122820d292e16242c581ad02023a2450292cb111e059c2b692690a91059e49d872881f7022c093803f066a051407e80b901ae135c160816705120a14a4b867f09b63f1415b80fb26ea15120b3c07701fa02dc05a80b9024e035c160803f066a) (ReplayFast.packedGroup 6 0x24042bf4359835a16a45f142a7854e428a127d209086e0ddc2b987210a7a13ac2798331049e1fd41bf90a1013a06643718abf0362496420a83b7225a16a425984b128dd0cc629e845d164d093e268853d06620a8c21b837724121c842b9819924a60d640a99209086e10c460e8377066214b429e87210dc61aac2368abf09d60ddc90485730a7a06640b0843708622404923824f11264312198d209086e10c460e84f306ee0df40c2833127264e5c1d9870b0806182c307911b02421f1c9f384c392ca43c21d9c4d109e61b4439084cd241215cc21b84310662118c9c9837d183a328c1bb853d1c5e3c4415c8b490986448ca1389290766059444c44f3886e13ac904843106ee1c8429e86e5149a46bc36e837f06fa11740c286af0d56307463291870eb620a449d925d09e6100488d87f90b0645b42bf44f3a4ba10547ab80330afd13ae90484310e4214f42759303245600d41bf8a4d235e1b7426285330146328c37f80ff18ca1a02276c4d1245513ae29e93030dc9138637286e3035a16a489644c386fe296a259ce211c3a38441f28e0a81c33d6c070891888c715cc01480db170511761bb87210a7a1bfc54a93930db910de90483f3807e10ea1e6c0d71a1e1df409c821e8767428c8ce860f184a48121cfc14517110e3604b81c086ef0ddc390853d032248ec55f4377a4120ddc86d809502fe00c426a814506fe15cc390853d21422c9c37286e324a6128c0d687070d6244b49da85a90252050c1c68a1f17d90e3612389651ff104ae095843a81df03bc156438797ae1b721bbc1910a7a2c9c01f836d826624821abc69d0ead0d4e2c38583114e31e21a5c03f28f50c9e0f482cb1e7d0c965828f66864745e421b42b98cd21b4437e42b58bb6094a158d06720be0f9483142ab87da41ea151c6f31d3109fe995802f1cea3fa213dc0d7275109d6009800f00f300fc03c426f88a20c644154269803e4d8a133d0cb04d2099c8e7860c844b06447c042218ad645e498f421993be29c2109d34d213608320f5c011002a01e2062c0490189074e25b8b94839f3d6469d822f1cad06f61c6895682eb070c0ba41b9943e2f1a0b9d01f1f1d05be3658235043a34a20b2c451063a2e1a070cb5d07da3e1205cc1d3017210c407041278a2227cc44d40ff927a0e7a07ece252115034e57e84c5270502d62b58978812f12ec67a40918d8a1b1c7dd40779f661b0c7da4063808a018a030c59b0b263ee201fc0970286025c03b80d323ce0244030810d007e02d4109809b162e283438582751151034e03b8061012e02441c989d9262e259404d870b171101de03b8091059607a412480b5828a025e04880610136025c385803f24562a542d1926b223d025e0308091012e026c0dc803f28ca0cec05a922b152902d637f83910dee0e4c5868c7f1022168c36f911f01622f440b988fe812f0244030803f012e026c05a8091037206f40b28060816b45f49178a94812301844fe80908153135416040918122018401f81cf012e02a4093810d01f902a60a28091007e018404d80a918fe1a740d680b509d6226205ac09100c2073c49483f324e23b4a054c09100c2026c261816f00c2026c0699167012200fc9158097007e073c06b80e1015202d497a85ed16ca03fc520416f80c2026c0699167012200fc91580d7032e2a4c2f684c312f202d2069c33b01a601840e78091007e026c06b80e1017205bc904942112d505be160870b14ed034e01f80612456026c0cb8981120a02c44bc409181aa018401f81cf0432018404880971d9a034c0f580d500c2024404b803f02721a743e3860d22362dfc334815d272e05bc92988fd2931034e06a8061007e073c10c80d303d6018404d8c7f007e035409c869d0f8e183488d8b7f02ba058c79b803d136208841f992788443031c99c870b13da0a8c488850b122507ae11080d500c204e43e381eb22362dfc030809101aa04e4306809b02ba025c47e8145007e48ac0b791671a4a031c3858979218a1a920b7c06102ba025c04888fd007e026c06b833b048a05bc8b28583204d088603080d50122025c01f81cf1d9a0866535894e83d704e403080d50f8e057488d8f371362058c5bf860d028a026c06b81eb0432088426a83390d2e1a7c21b8c650e750886030809b007e48ac0f58219131e00f401f80d7018e0cf40ff85ed12f243144414219a88229020f5c23922cd07168948f4a82fb1bcc37d86de82df10dc26b812b24b103f653580fc824f2a2c8eb40fda5ea253a069c061039e28a205ac9110572234a059c6b101331c8436f4093a2ea3a82045c789119901c668c924a80d708e4142829e80c3022c01f80d701660184093809903661bdc0de87090dfe06e40be8ccb00d601c40a180930b462a541448285292e040405a84cf09aa034c160930913d21ecc0968bad0dc614345c640d385962ff45d08219117d02d61ca80b5244e2e2205ac39312c9026609380610166022c0e780d70132133c26a80b5016e4b640709497257e050c3b680f70582071447940b581321354267812701ae02d40358071026e034c5aa876301fa0b044ba8de281fb02d4093806102de03f205ac09909aa049c03080b30116073c06b80e101720b040f588be8133049c03080b3011600fc0e780b5016e02641ce80e1292e024c09b8a331bba09ba0e2c2851555)))) (q (q (ReplayFast.packedGroup 6 0x134c26784d5007e03f48d3827f0426071213fd1a7183a328c23483bb0d76395472692068427031407e8213036e133c26991a72252135401f92b902c20e440e484e506c60f1c141882d0e160afa109c4cf09a6469c0b08391039212fc3ae8cf5148639542c585871c9a065c56740fd89aa00fc95c80c509a605841c881c9042629f43e380fd0332372c32585410e16495c523832481fb4ae40cb837d130203f487e87871555084e01f80c509a60e440e481b7042648ac5af802915161a7449d8980842703140cb81b709a613540b08391039200fc0cc8dcb20a2084c32580290a822a2c358925705360a0a062c4d3099e13540b081c9007e0de404a8199038a02748d390cb0c1a09fc6e5864b0a821ac463180c50f621a74545427f807e07241bc8095013a432c30684cf09a605840cc84d5038a469c1c890ef059a0b4c204827f0a821aec9ba8283105a291c48d427f82c21c7429b86b1252a09fa204c6f30df610248a693050dbd116601f821f10be240415fcdc71ece0bf47d4427f9daa103211ed1bd142d08ce93187ee84633cd411982311ad9084e651900b0149084690292bf042504b601f813f026646aa07fd4312321023e24289da800317b473f80011dd2023c7f08fed042e16d40968d51003e03fa096c12d0bda39fc0118de5007e2f94097412d80023ba47f685b50bda39fc10b808f1fc203fe7ae80b120da254a047cf5d00023ba42f68e7f016208447f7859f011e1d7c445930d1fa6436c6f2408f811e3f6409685ed1cfe3fbc2cf80011dd20844058877321aa1f2467e8fd5160e4d0c1fc8fd31e4e009c2ed8251000a002489a863709b22c042be84af08aa12dc7f1408f825a17b473f8fef00023ba410880b107c63f4c01a8fed047a1d7c3b990d50fba33f459a93cb1e4e3f5401e8d5101061e9407f808f25f908f67f783e31fa60f947f485ed1cfe167c0008ee9042202c498693471bc904b60008ee9051e3c9c146812d1fb23b7414394a4825b3fbc1f186d31fa501b62da888b0ec21cc43af90d50b4a084405893cb2292206a000cfed1eba18547f78001018e17b473f8f5d1fda08a4058806d025a3f543528d51047a3f849aa802307be37947ec814128ae06447de423d80da17b473f8fed1eba02c40968fd50d4a3544017804d263a49bc2c282bf1fb20f9413f412d80da04b43698fd8825b016400080c71eba2c1c7f080cd1aa200d4042842d1bae03fc047d0cf24de116422e406d8bda39fc7ae8fed045216640588fd316c21d8439883e316da3f647ea83e91f9a3f82000c5ed1cfe3d747f682290b3202c40008d511fde18640478fd316c21d8439883e31fb22db47ea806d0259023e0008d51009a17b473f8be5005e01e411e8fc1011e036c09782f91bc90afe06d8085085a448c6eb845b21961172047cfed1eba3fbc30c80011aa217b473f822901622f947f086250dfa3f640368fd50d0e16c443092e91bc901b60008d51047a3fb47ae8fef0c3201342f68e7f045216640588be50b860efc87a934d12960a3404782bf0f0a1d849868fbd1bca0a1c0368a108dfb0f7c7f746d387ca435c7f440018bda39fc7f68f5d016232743b2874104520002365c04d0d8f00a403c46a58b3208bc0df8c9c8d0f16640df930c8d071664117804504d117fe33e86a08bdb17b43858f5c8bdb3fb486c8fd31fde17b41f48fe08bdb3d747f786190bda035c4c445ed9fde0a147938f5d0d4a3f542f689f11dd20a3c34345ed9fde17fc6a8868307c617b47ec8fcd04911a962ff8fc1046618642c98b6d0ff620043b990d50e823a14774868313e237944f08d508d0f486c49f46158c323fba2ffc14d1aa23fbc7f685930c2a3fbc2ff868387da0f8c7f48fd90d0300fca4645ff829a35447f78fed0b2617fc30acfd3233600ec7ae8ee9050a18648d98f268bff00fc7f7859d029a35442f682391dd23d7430c8769148e0a3c79345ed806617242c28f5d046a0fb41f18fe91fb2021499f912301421e3429a88c28b6302c448b4563831a21d488d454587e210ea2a1cd3311e914f638f892c8a673cbc5638a2e8a2f1144416926d22291436356921c8a17026c80545098136217a258c4b10b4e127c1bb408b838e022a27ed177122913d631d8e0883071b940c190bd176112c61bf94112455118e2ce915e88bb043486444378de2347a1e6d12315310e864b488c286ef02741d043598726051469e821e842b010c10a8268849f064c37241cf8e42093c0e7845d0663197432b88f8839f482412794a101ae15cc390853d086e073c37286dd06fe1bfc19881391c9d0cc629e92090ae60ddc12780d7039e1b941bf87210dba1aac60e94a10dfe46bc3578c65149a10dc65181850efa13b48c3882912760484164c32f1ff1073e19884d10a7a0ddc12780d709fa3074981843709ea52840b884cd14f22d2489a8359107a4e5c93592471126230c6718071039e25ec164915e86b3093c06b94ac866313f4904930306ee15cc198892906b10cc6904833108c50d6612794a1241215cc06b84fd260610dc3908ca306620d64368818507990d6612793030a7a52841bb80d709fa307426884cd14f22d2489a833109661c8437182a328de1ab41ac84b089fb093c390853d06fe511a27ac7210a7a1ac486844eb983a0b6a22ec53d049e1c843e186dc886f093c39091da8767) (ReplayFast.packedGroup 6 0x33c48718b6c88b702140148dd721962dfa22cc04d00f10f1e6e8870b1ba20f1c107823b1b5e38fc71e85b50b2618642e787fb0ee6435474282851b710f1e6e8836d807e0abc01f802d13e207ac41c925a86c30fa471f4341a1b2368a10acdaf068208521aece3f1cea0f9471c42158b3208521acc3ed1c7d0d060588dd084631c9ca36405583d20b2c969805100aa2dfa0ffc1b1217e4c2209dc2430aae4f9a097c1150149024604c836c80ef33bc048807682230fb446b4073828a050c088818902fe01cc8b380990492287c64f922c82230294039c145022200c44a484a300e5044608780991fea04bc124407382760a240888f5f1f0201cc1728f5080e7043c0ee8285051200c40ff807301e6043c04c803125320b6c1a082d083ff03cc01882308223043c1428289006207fc079811104632aec04a864304620d82088c1ff05120264018835901e6043c018811125320b6c824809505a1044608781dd050a0a24018807380e605fc04a8643022248f45f94073821e07741428289013200c403981a5035e46aa0ffc13b051207fa1acd41102590a7e304850c827702641a0810f08b20d64907809902fe062404a922d0016213a087c145013200c408780f30b92160c09d91d518d2043c01880f305120a1443d85c90b0e0b641188121013206948d5413b821e00c40798289050a21ec2e4858705b208c413f91e708b22894658881f06b204ec21b8b20846300c404a92c11fea404a087c27f0512479c22c8285021e2f5c1ae87b124b650bc69f8f5f1efa08dc45f410f84fe0a248f3810f027607fe7a782df05ee000209dcd3f1ebe3df47c082370d1a2332087c133013204fc386827f0512479c22c828500620d6442c813b078e08c40878495053e439400c81ff02fa22ea087d1e7239e043c330865120b62d2c82c413b827602fc11943c7851211641ac91e7050a00c41e3928d054204340be9048878f026401883c688b311640a28099006204bc8b583c7043d11660a28439813200c40978249078f3fd4096436185a20b6a13fc099025d01ce1b0827f0d6a01ca1cfc88726fe20c21acc3590fc604340a181450a9a09221acc099241e0d0603f8e7081371bc437c87010a2d02661ac8c9121b6204423584e514360f1c04d8341007e523424e86ff07220e5404c850510b64544824865318710d0601f86f721b6139450d83c706b21bfc370809b0b4632441c883950872216c22d904908b1026e0a183590326436c2728a1b0b4613bc22d809b14ce0b2c5dd85ed17020a3c1a0839e88b7436c2728a1b078e168c1ac845a813713bc648846b06b213cc86d84e51436299c2d182cb072a1b141758b8516b202c442d828f013623ea277c19321b6139450d83c710220d641658c39147e2e34615847f008230c2272c1d508d6324416581e907260e540a284ef048213544b28b8888d7139486d881108d600fca468505976a0f8c5ce44e589ca0f1c64882cb03d20e54277c03f04821f8a272c46b093a00fc23584d903260d6437f86f70366523436f92c289b3064c01890d2892700fc052446ba1b620442358bad07da2ed2235c46b03220d6437f87090dee1c14562446b86b2124c23590db0b463f1a249c39519221bdc1ac86ff0dc200fc4ce851d10b511ae86d85a319220d6437f86f7072a0f1c370803f0872267442d851d08b7337c5ec82eb1855116661c86c1186510e65dd8b8505d62e321e3d0db0b460a241e3435982860d648f382cb03d20514124440985960e441c98395060e10241478b7b16b22ddc30c82c512e510261c98395060e0b2c1cf82c5146a2f845ef85930c321da21cfc391072a24da1acc395081200fc21c83590fc60e7a1acc14308121bfc37b839509560d6221cc40906562a9c45f4409828a0b2c0f4932e878f2c5c0d9819114410d8e0428f0686bf480c91f920685a712849374063808a1cd440085b3046a45240314283872206940d881610de909fe1ad9275059e084e2c781fb09dd08461f8912a838b025404e90ca81fb141428888f0818b00fc06283910266248426a803f018a04340b0839118d2044c87792b90872473c2699415028a050c1bc854d1962087c0e280fd0df64f74039835e81fb0de40b0892313d603f20e2c03f0dde1a641b0828512864ad207ec3790722248c228945f0bca42a2062c4d5007e0314220851b0645031626984cf09aa072401f80c501fa084c10881c5225215048f0823da5b24afa0e2c4d309aa08440e480c501fa08f40e285410d7600fc26782130c9639340cb92c0838b05841be853724ae4a540e2423d8422134c26784d502c20e440e4823d0a821c743588cd0847b03f4267816103920e446f3858b240a32c401f84d509a6031410986bb09262cda108c03f0392135426784d3018a03f41098161072206649158c1d25ee0df411e8349042248146f38cb12745084601f8ca30392307426984cf09aa4afc13f9123085a16242f185df18be509c108845884ff328c984944321de1c2c42f803303be508c483423da5ee08f413f92a7038909fe62386b90df6448c206423da5ee0e449028de7224a160c2c4860b047a459495d8c470c4e0eca109c1610722469c8948213183a11a423586bb1caa481c2c58de71c99084e8d3839109ca15042718363082207146f3800b0b123d2498441c5881a32cc20740fd818a)) (q (ReplayFast.packedGroup 6 0x2f122a0c6230fc514ee1b4884a8a3702645e5451785960a3c28b8a8d05d22f0228bc2cb07260e5417a893306162a1a288c06f00ea006207fc03f01fd143604c8a94897b18e463743dd8362058c1ee42218ad6126c11083ff097a135c34c8623069512f624d856b077a12dc11083ff097a143456f8401007e11046488c208a1b271c8e345058d9e1b542ab4459896e29e2087c03f021d0fd624d8356842f12dc10b43df82a644aa1a4c3f922550a1e019828525a909e6243835c817302e40504217890e429400b87b283df43646fd41ed9ebe42cc72d8a9d05f24edc6df40ef9b9a03bc86c8d8a83ab44ac06d83fd28ae42fc5aa40f18ad6065c07840ef841e08bc10b8cfb1b4a00bc22c40e9a25a1b8a044c08921de0f5202fc0d50036017c13c83e301ce03a41ef9065002200c470988110b3e0c1417f82ed05f241d48198fd1200e18ec9cb90c119ee0d2418b8f3d055a09dc0ea40d584f20f8c1ef80e920ca2044073805f0b3e07b483a81ef01de384c01182ff05da0be48198fd1200e029c31d8f3d03aa037406a917f227e2cda0eac63b032e0754660939718f20cfc1fa8c7c81df064c07784a883df02c47c641ed84f20f8c074805f03da0c1470941ed84f20f8c07480e70326204409640a78106065c14380a68347028494280a481d3435c073c05f04f20f8c1f2906f2456436c24f8e35060a4272072c0db04fd017e13c83e307ca017c83790d91d89017e13c83e321ae3a9c02f8e13019700fc039405f84f20f8c2829033007e017c17a9006819340f48c9407d8a7e14dc78b405f80be05346ba405f8656291c79e807d206600cc62d8c57003a143450593191df6083c0218f8d15620a3c3bc87750e821cd43b5805f01ca039c07481ef03da032406581a30b6e4aca286d033060641d2282c03f0a0909e628b90610a1a41f41f690850a36387c2888197208209e417f8eb484f305c401f853b210e126c5238f4504f2176c2b590610a36387c012859d0442110430986030a82420c23d80eb02161d3c40385f50d7e1f0c8a645418b52126c31c84050c4514ee0cb90410a360c0c70f45118a2e41841f690850a1a41f401f851b1c3e14ec288856b01e20bfc820453b9d6a00cc05080810ad608844b3844081e31b6c8a940ef81e203bc660451b832600c464c812c8a2f145c86d8e1e8a2f145c86c8eb48a2f4c0c288c305210d14363ed922b0fb60fac24c90848a0b0a243bb427984da09e43bb9040884f1c04213445d8132253a155c59716d90a9e06182a683730fa415541a78e0a06e20cfc1a7033d04163908104817b047422e4069817a01a2279c0511e8513be1cb8a98898300fc9a944b59e66092a100c39304010a5638082948397072c73744278e0a2fea1fac94710750c861b28eee855f0264768419f836e13020aac429083a26e2083c03f00c50416357934880c713bc4a182af00c608c44c340cf89a22602031c4ef131621344a1855f038e109c031887d02ea263419087c112ad018e42684ef1316109c99287e7101a44bc38c8943055e4a2403186710dd219cc4c184c913021b24884898d0c7e25b2031c51f109a109c277898b0e3224fc05680cf02e24c943f3912f0fd21f540e38943055e4a2459f898d1a9e2c8462891b70d1e1bb40aa81050be204240838063033e260425a83f489df250c98586250c060c8c26a894304620aba1e2c37b24750c8635f832109e60d9427783c5285d13ce38584f30d4e25b41bc83c509dd13ce4c3884d038e147494b43c5a1721c2c1e2809d187d13be4a1946d055d0fd62648982878b0abc0fc86f118ed05d638f91ca82b302bc0ac83c502ea1d4c3df87d907ea1bac3cf44e58f861c7c36e865b11f1127637284ab28dd111e25e92d8885742d42c781fb05b110364c58719130d0f4e4c3842b131106a63058771035206c420685c329464c9c121802909bd0f1e312860b294610444a1435da67e138c2c68dd508da2e7c07c4215842a38b471f80cd07d2385a10ac0cd1c2e38fc10a83ed06ba38e21dec3f904410d86010861926f64664235435d8ad60d6601f844086830fe48fd40cd842a0334685834101b6317491543419c5a38fc86b83eb1c7103366e88341019a38b40638e3d1c7e186401a80b1042a48ac21d844121b2368c3528e19160e0ffc71183e5128638e45e9853a868338f471f8619007e218410ac3591c4638fc10a83e31c2d085610a834086b308546d190d91c7e08546d180d70c4a291c6dc85db18e6188c39380851c7a164c1ac8d0b1ba208d43098e1700420fb471c835d1c322db423585b30ff620041f887f30e5a1ea41e993370732138c2238e3286bb0fe41914215842a385c1ae8e231ba202c41ac8d0b0c260d821aec2151c2e00d41ae43619c7a18943528b071c31085671f83e91c5a0f8c7118e3d1ba202c41ac8d0b0c261a9410a8fcd1c310d6606b83611c2e12741ac8e19041e4f121b0d31d0b0a38fc017839d01ae0d8486b8e3886c32af41f283eb1c4638b404294572256448c1fe90cb22364aaa1acce3d078e368c2cc8397093a38641e38da3004e38f402780d70c262af401483591c7213943b087310b9e16bc1de83bf02460d84716814908021c3489991aa89cb00a49e4826d20a21ddc09a8646893b0f1c6d18e171c7a184c6e881bf804e16640588229037e4f22235c597046a) (q (ReplayFast.packedGroup 6 0x18ec267920504021c7424b82cf23120c9c90585e1081f11241b8c9ed11550b3e01f85570d624edc9cb8011002e07ac4588e9e80c3006c19c80de8037006c8e68061272e00448be93b7080a0dcc19c870b0811006e202806106e647342678cb1067219f4345947706e20d3c7af8f7d1f0234fc9028595046e0bf47ba81ef23164ed417d801b0b0e079c72d4061859e01841b8ccb1080a0ce401f814313e2191a030c2cf080a03141b88cb1239a0ce433e868b28ee0d3c26784d31efe3d7c7be8f811a7e481403082371eea0bf48c581ef00362aea167d1cd059e325c2d485a70b221014062837119620ce4345870b099e48142078ad11efa3dcc72d8f751a7e009c8c5440f828610260f78f5f05f2396a202c405239a18ec01f84eb007e03140524405867217fc1c480c507050db604c81c90e190d3e01f892d0c522402175c2e905d608520a3c099028e3aca16ec37904aa08641454223a05a0c8a10cc23903ba076c1ca420781320724566416f8a7e072404a9255233e0274204801882db4c1c2fd416788322c4c555410f87f22c0206ac029021d01e606a92a300ef03540a68077068e0354016820f007e01e40f58839044501e603b820f01aa0744016803f040e07ac03c90cb239e05bc946407781aa2ab406a820f22320a2403b410f813200fc0a484de80ef026406a802d021e0db4107803f00e60d3c51c807702ce05b4a0c807900922d5410c82dd02c2375c20742dd81aa083c016803f283207ac039834f02ce255410c92f927de50ba10cc151007e088c268821916ca218a03bc099041e035401f802d06da05b40a8820703d610ec22090cb21de3acc0e7807316fe02d403b84d11335088e01f843f215e059a0b6c03f00e6043c1b6834f02da088c322884282db043c107836d17ce0354016803f00e60d3c03c804928324bec40f8a3912ca026406a820f007e07ac0a88f6d1ee23d846de8f6f1e2a3d8c2ed917307da18b43178f6b05ba3da45aa816d090e3c5a1b6c20f263603521a7c1511cf243e2111c09908e20354016820f007e07ac03c8049069e088c5aa434f8b52101447c422388e205444218ecb12f1087616680c50679086e04c8b5e82df28e431582850c4247aa0a8c20f01aa0db46c9410f829a035606a81511a4a083c0878235043645ac77d410f82a23494107810f043a45ac695410f9a4a083c8b58d7481ab0544692820f01aa0d3c0b782230a36043c683451b82a23494107821d021e33e21a7cd25041e474a111c1511a4a083c01993190606150a06ac09902a234941078235043600cc8e98ef51e1e079498c81bb0b0a161c2a182eb1dca0fa478180d507da44ac8918d2d07fa4dd48bf8b9f05b50546692820f0446043c0a84223841e349428d822323a60c0c1a7451b841e127469245178c72337224ec0332631043e087916e8447352c1118ee0892b02640c49329255a0a5c24a854c86a708e41a981e484bb499c0fc825c868303cc25441b9837241fc1f0908e85cf35f46ed849d1b5a0b9c7e783ed1fbd07be0f78e0484ef151467841ef8682380428d8e0303de364428b8d01003e3af470380471bf609dc9e4875f0e5a47a42c283e51bfe2c1c8958d5d1bf909de0f78d91008e37ec01f82771c0d0d0670383410a37011c86b8dfa84ef09b413b8beb1b65145e04c8e07008e37ec28b931d005e39d470183e51bfe16140ea4517808e37ec0178e071c0239d41a0c3eb1c0507be0f780479c0e011c1f48e00842300fc4f8404784223404023803f13e236446df8e05008e08446808e070c3206fc6fe85c30682145a023cda71c0e36fc70285b5008e37f428d8d9111160f8c3af87611bfe1dcc86a87311d0a254c6d993431c01146e6df8e071c0a18646d3821d0b3a146c6d988a10ff615063b990d51d09146e01f8a46808f381c30c821d008e1434155828f0ff636cc39687fd07c60fc48758dfe8a2f0f8c6ff42118a2e3644703859d007e36fc702861907da0f8c5238e031bfe36cc10891b31b4e015411c83de8423381c6df83e31bfe021402e8397007e0844124851a8423026401f805d0a2e364470383ed1c060f8c6ff83e91c0200cc63980850142061c0c78a4700aa0f7c2a0821103f6433446083fd201508466df8e071c0a00fc1f68e0300aa0f8c6ff8619269a08346fe8589042211aa2a0ca8b21c90f7e2e485830b0a0f7c104451b9912087c3f145179c0e36fc1f48e010162089c5b087650e820f8c6ff851707da380a28bc021077a441c6fe450da6be0aaa204c06f029d0e5612a920c86b719342ba425d84ba096c5f9423384aa0d6c0d882328727026401a91aa872301bc03a8a3686174a1475942cb81ce427a13dcfa50b663e4a0d9c59f0b323eda0d5c27b0881026601f80990e121bdc1ca8541036606ac16581e912bd06ce01f80990e121bdc1ca854103561bfc37b8393072a04ea0d5d0d9061502661858099161a026418585ab22da102418586ff07221bdc5c681ab1a5e41220d5c30b035606cc2508c1a881302644d2830a813302645dd9303061502665648099060a2a0a185c4090a1a0c2c04c8c7f0b46447a204c30b0132168c54a8a83170a0a241748b8c86171c2437b851b0b460c2c0a68623007e1022185c70b007e026454a85a30a361c2437b8393072a0a2431183070616145c53f82f516b50c2e1658be90616) (ReplayFast.packedGroup 6 0x3aac0cb83e71596426208bc6250ca6133426a84d1039e00fc08b853102c614b462a922b0dde13ec8d3811d051219a44ee8d23139a0f9c846411da34e17bc92f8c1d14f23d6a08bc1170c4a00fc92f84d12456045c01f84d500c600347c48bb9039e1344312925b13ba194c0e4892904e6213c4c6811d0162062c04e82cb24b206644c082890a4619f20c5c8dd032e0b74a17900120b5047626a84d10c85045e26a84d1039e045c9818a6d0799045e26684d1022e11a42338011002e16341ce83d71531045e312865309aa13440e780fb93ba3eec9158b651389039e73d922308d1025e2df821e801b073c268800d0ad613340e480e70b9e160c1cd85310ada025c07d8407078e2a6207dc4d10392133407385cf0b060e6c006856d039e14c4005860709aa19542b59205012e44940c58653007e183428d85cb14fa071410f890116ca092407d40e7830e003204bc64b0772103c0b086bc801b13340e48097001a06c4200864a801b133404b810f0ae2194c26a84d1039e072401f800d038212fc2e7800b0332174c08e842f07fe160c32a83510bfe0a9c27c860706f20d348b683b2801b025c2b884cd039e05840b1800d07721af4207400d8ca606bc0e480970ae213340e7816102c6181c027814f09a2481426a80e714da1344006839d099a072426f86531276045c19a81a980f2230a073c0970ae213340e7816102c6181c1db83ff0ca606bc0e4804f029e134490284d501ce163c2ef834f1d5a045e26884cd0392137c006839d0ca624ec19581cf0c89039e04b83ff085e194c0d781c90ae213340e7816102c6181c027814f09a200341ce84df021e135401f858722ba082c2dd83350cd224ec08b844701cd025e268809724561a3a04bc653099a072401f8097026e013c99093790b1207fc0e08199080e00a40d4828904351a3e19581c90aea1bcc37884cd240a194c26a84d1039e1a3c00a800b00a605840b184df0d361dc485f858d14da1a6234dc4d10d1e014c26681c90016058c26f8161002a0cac2ba86f1240a194c26a81cf0772162c32a869995de24ec322468f899a0eec1df858903fe13341dd81390392070406184070d35025e0e485750dde194c26684d1029e2a2c8d2811f0ff22e3c2c4858b2612025c27d91228ca705fc0c981c9022604342e691cf007e43bc3298145028604cc34781c90d32163401f84d10226073c26a8669028a04cc2ba86f1032201cc10d8ff5200a246a34cc10d022617348e7865301121a6434dc1071f351a6601f810d022617348e790ef0ca605140a1813303921a3e21d821f0b22151233ecd831d921a0c83c464da39e095c326467b8052061c20246738e4e188a073c669167645440738fb68ccb01d403782068cc3100402782068ca70454a0a464da1960702325c00b077519164cd8991132625bc3cc895a8c87073c33445158386145229dc53b1061086610c8a148b8b00fc33045a39af2168a1e8c20b0d5e0f4223ad2530b8a03a21eecfab07ba372423a821485df30f4177821505da0002177c2ef1ba50f767d5847709063eba04cc09907b9075604c81d486bb02641ae4279813209e231fc0991791026e04c809a88b7026422d412d813204b2285c0990a15158e04c8562810f026404342b981320ae2137c09904dd18f604c913e82cb02640b240978132025a31bc09920a118c604c8f388c5702648d5418b8132062a25ac099096918a604c91bc8c4f026431e45d58132175230ac09918c9182e04c8b7e833f02640cf460981324652303c099135516ee04c85ba8bff026471745fb813245fa2f8c09921f503de04c80f6839702640e545ed813224722f2c09922350f4604c83d08bc7026435b45df813219922e9c09919a112fe04c84be8b9f02646f3429581320a52156c0990559173604c8c688b9702645aa45b78132343a2d8c0990d3516be04c8db68b4b026461045a3813230522c8c099143d15f604c8c2880170264005455f813220b22acc0991055151604c877c8a870264414451b81321f1a188c0990621137e04c875c89bb02643ad445181321c32210c0990e0d103e04c8702880b026426f438d81321b9a1a7c0990c6103e604c80f8864f02642e942d781321732167c0990ab1099604c84dc84270264899420b813211420e0c0990381080604c838c83fb013c36341fb85f608520ebc36903dd05e604c808704d503be2b58fb280c3006c03086a108420cec26784d3028a22fc01f892d00f2082c49a89812036367c0778a0f08fa24140eb8e6480c31a7404c865d0e3a133c030817908a213748de86b10cf64b641328079276244dc1b8417989aa4c1432e865722ee01840fd858902f231fc1214179807e42bc21f913702f2172a0fdc03f09aa4c14857843f00c246242f08c7f03f6077c2e541fb8486018604c86570cba1c7400d803f00c21bec8bb8ca3170d018604c803f00361c7432e865700c2133c90284d50cbe0c9c22891bd20d61ac40fd81f7226e39f421f90af215107ee13281fb040a07f403a82ce83fb026401f81e7049605240a181370e1a2b520fdc00d03fa01340f2840e80c3026416b90c10d6200542289177170d006e030834f007e32c400d83390cfa1354350865d239a18ec10081fb04260c9c303843f215e0b3c2e3814306490b3e63f824a84031014658801b067219f4350865d239a))))) (q (q (q (ReplayFast.packedGroup 6 0x6441808c34804b029c015803f001601cc0ea8009038a336a005c0a70056009400480e50772023c3e481ff28b60b4408783ed0015043e1688cdb197a0f8c0878c948773029c01580250f42203c66a802b069b0fb467341ff98f60fb464241d595f20fb458140e587722aba015c03f014e00242a8854f18c2314c36083e5188a021401587df0a5605c4a4580a1069a2a5a015c0090f92516c627872d05a231840538c5307ca3114012802b021e3102015c55519e2316a012c03f014e0b4400485510a9e00946308c53148a1b0407283e5188a02147838dd7188205c4015852b152e1f7c396822b060a2ca44f88adc805715442a7817102fe062429582d70fbe1eb43e481ff28b600ac62740e5804a29140538c530012120ca294025814e0024012847f03aa066a012c03f014e00240728cdb14be0094557807315f207161f18c95291606441808c2c804b029c66d82d1001200941f18c95010a3c1c63d81c519a9039607283ed14d200241f6814d05fa303a005ccc900160d3a1dcc3ed1571039616883ed15720394534434f87c23282047c0cd21fe023a113ca5f07da29a20ffc0850106089a053c00903fe3184053819718321b0c1688279152e15ac2aa85510aa6153c5c980b1069e025404e83b913ce280c5008535219e27dc305847d21de118462743b98aa2153c29b89a0869f15442a789250a6e24aa053c1ff04f22a5c1a780a687670c14004434f80120d36019834e814f07fc13c8a97001215441a68487189e1e543e687bb060630640538b630bba31148fc8289069f0c1456e434d83fe0b442b5800918c2166c2a586bf007e0294050826d010a020c6228b630f9e17743d6880525a217d20ffc1ff04f300c41a741ff85a215ac00485530a9e07fc1a489c9099226fc24283b683ff0b442b580090aa6153c1a687c504f20ecc1de89c903fe12dc18dc3e3199109e6004834d0f8a0b442b583bb063609e4554431b890a023c18d83b90f410eee004834d0f8a0b442b583b7090a023c2b787a1090e0ee639680cd14b10ede55c83e3153d0ece168856b00122a6c63a8c85090a0c6c1f18c6c869b00840128a1c8693036c6eb845b001a0ff4191431b8aa2153c24384e313dd0b46004834905a20d34655831b1896121426c8aa2876311c4915434d88f2435c62542d1869200241a68c4b006a0ec4655945b0f9a1eec91584a715460c0c61380a7032e2dc42ee8c8f18120a2416843b186920d3462583a3806a123c1ce434d8692002465b834d15da0f8c1828c8f0d022a8a1cdc03f1bf10d3e0c9812c869b0d240048cb701962a8c01983e3191e0c0c0428c270512440a1a4ccb7195e0c6c1f68c4a8637002486d8aa323d216ac168c30515d90b2e0a28bee84c702c45c9422b8aaa154c1d8400b896e0fe41dd896315ea15cc005422796c6177462241ff8aa6153c3e2946b139107560a18a5e821f12dc08741c5a8fa06fe87f9340835f06bc511823715fd06be116822b14c9066e23f8485155d00260048cf2823b0ff42e54009977a06bc65d819b194e0fe42aa854f001229bc48f8ced136e186433989b8801332ec0d7819b194e2c1c6338009023a2c220cdc00916120f8c0cd41af991606fc39687fb035e2d4c2dc8ced177a164c0a89368835f002458481af042229ba0dfd34119d906be2aa8553008a0eac39687fb19da16cc6f08bbc83374364633400980122ef2066c5550aa65112004ccbb0012319c1f18ca7019a167c0cd8c8b07da0ef467041178162089c0ec4009819a007c2cf8ced045e00243af81af03b1002665d8ced0aaa15442a9872d0f5a1f246788c8b160e329c91585d9079611c41f2800919c2113c2478cce819b29bc65d81bf18ce039406682ff1876045c65381c507ca33820e2c1bf21ae319a08bccbb01b600a408b8ef8837f32ec06d83e3194e02141f68ce121ee37e461d82ff042906be0588bbc833702c401385550aa6089c02281d907460eaa0c5c619037d047665d8bbd07da3384019859d010a047405080c701ba062c64583f906920c6c2c482ad0016433c1e0418b80424dec676411d804232ec0c9821504f2333c23d94490e661e9c1cc4117997633b45838c8b04da0a245848bbd0c321a9453791e90b0a0752073c18f030e0b5c2854063807e3072006c4d12456073c329800d007e072426884cd0ae2018c07384d509a219a4939898081f7448c2c49123189a1852073c4df0c4e100c21d860501cd018e00685710ad6194c26684d509a2073c0e4803f02c614b4915811d00c604e428d8451022e469c2ff8c1d051203ec334842f0186062c08380b4831745442bf411789f20ff44814063801a194c29681cf022e15ac2b884cd09a200fc031411d8df631cc9ff411789a200342b581632456194c296803f013a025414488b10b96045c2598dad05f23fe208bc3fd18e603ee339843a80c730741c18f2925ee480c72285fe801b133426a84d10392045c09b926f029a0034298816318aa0b5c37886ef00521144363801909f6119480782730ab5003626884d5039e19a401f84d109aa133408b926f029a072409b802908a20034234846703d6163416883d704c5003601f81cf09a21354329800d0c4a045c937814d023a291c4f8807901f622fc0318f89177249ec131411d89a2045c93781cf09aa194c0a6819b02e2277410a86470832) (ReplayFast.packedGroup 6 0x2e6406e8a3080ef000c03b8b7116d22df4516836307c62dba03bc00300ee32145348cb701bb04c4066407783d201dc2a080dc800f002401990df2632282c1078a09000e299451880e3144e28b453480dd8f06186415e406588f6512c4074041934a0022003c041001200cc50585a9272615442a9800708e20194085851709b60d5c31680dd01d611543e9873902562c641748b228257002450480332632083c02185b5014e2e4c9c08b6281bb47a46274065800e0104004847b01ba019428b8cc281bb00cc0048a0b0a2e2cf2032c59708f60e5c238801d001228240199319041e16a402185b500ca1d0c39f880301ba18b431c858113a6176c5b94041801228240198a0b0196043c55a8a7b150a2a0455c85970c3246ca003c0330012282c00380cb021e2ad453d80411509043e00485a9019647a454b4007801216a401981e704da282498c8a0b2726001c08580a7001228240198a0b16522e4c5b18517182e313c3b787d12891042e8f48c5a800f083c00e80070f56203c1cc859d19cd001e00e87510ef61d0c0328005000e010c0858b0f16462d341b482b481c700240198a0b1412289c5188a2d0a8229a2066c0db0052432c759800d0cc20c8a047c2631939017e00485510aa6203c3d090d50f92113c08780e3151243041848315033500ae07a80310056006410f812a805700c407a920f0a9a028a001c00300be2ea40538c4f0056023c6498cc907da32f41a48a59019a1cb43fd89a31985023e001805f014e0c6c627405f814e017c0478a45019a318439687fb1726268c62d408f80be00ac05380db026200a4050800d011e00a406d81310142002424585510aa6153c4df89d713920c8c4e785230976118462990ef0c15023e01480db0262028494185510a9e0dfc0e789cf249a110202fc02b00be04c4941826d011d04c603f80810b95023e0c4805f0056036c115813115fe002424585550aa2154c5b089ad0ebe1cb43d683ab0752518c002857b09020f2c04741318aa627c45238b4716f21ed45d9405f8312017c004848b0c7219ac34e8c0b026229943db80210e86441c10785c9035d062602f8009091618e42cb85b326821cb43fd81890cd60374345869d0ba206bc56993c1147506269a0872d0ff616cc02f8009091618e401583a50052036c11582ab22f6184c345844108762d140e78aa51d22028206ec0090cd61724345820f0ba1023e06e8c9a80bf0024245802b011e339c02f83ed01bb0d7466a408f801216a42c2848b0c7200ac9a0872d0f42075458188d90506328404291232256023c27883fd0902080455c80dd0312483a141c00907c2336c0788279186a0bfc55c41d5801216a401583e307da023c64a8ae901e209e461182ff153d023e9a087b70e8600242d48585091600ac1ae912322562be427883fd004e172c22582268057029c0018c4b195600ac2c28cb707c6323c1f6933f195d00ae0ea8a53011e1cb43fd80031956029c6258cb50b6608ac8bd868b005508ae10786cb00f100ae004848b168a32dc004848b0c720f8c01541d5996a029c62580cd0e5a1fec00480031956122c31c85b3198e0024117823715da145c5ff408fa68232d2015cc8f07da021465784e3011e4432001c0a7000600240158a9709460752015c02b0006312c2aa94490f961ebc1158c5b01b633c4522422b84562ca42aa8c5b19e229140a689f117de0be456e402b800611c40ea802b0012312c23b8c5301e230641418bcd0c76002417f82f515ba136c5f7428380060024625847103aa00ac23b8c5301e20ba460c41d58006110c1d2827903aa00fc0a2807317de0b8456e41d5806200242a885530a9e2f3486193b715762d0497b800d13f1066e6418a7a805700245a88a968007000c239847b08e2110c015810f0f961ebc0ea402b874a00ac141819b019a1cb42d987fb15723784542419b801215542a88553006209e45ed90c301e64edc0cd8b4125ee43bc4f142cb80122f541a08cae85072ad413c8cd4805700ac50e827914bd00ae0a18aa3155e0d241db400380061e8439687c928920752001c5510aa600ac227844d000615e41cc402b8f961ebc01581d5a682518c098402b8f961ebc066802b14ca00ac65a802b0f961ebc11580db168e27c40a68aff05f2302a0e2ca6d07a906fe9db863b218616a48f3938d006e50ec1418757066e0974977419b89ea2aea09ec477289104c69a080cd14c9043e31980ed28b90396982855e814f4c0c004408f89721b542f8402b837e335a005c2210013002c1d8800b0012435c91590d90912023c01580a7060a2bca053c00901ca029c8f940e580120c1458140a7801218bc00582d10aa2154c18283e515fe2ba48018b0715c500ae047800b05a248ac24490d7005600242a8855315722ad45548aaf0c5e0f948018a9f160e2a6a047c00b05a248ac24490d7005600242a8854f011e287455c8aa9155e036ca2d86c107ca1f340538a9e811f002c16890d9011e036c1d9800b2456122486c90d7001215442a78af316062be4a2d86c107ca1f3457480a78fc2515c0b8852a811f00241828a228057436c0054025814204c409e845080170024053803f001600946298483152e01cc56e82fb05950096005803f014e002423f819b00e62be417d81451809002e01f80a70056002c03981d5004a0fb41a780092916)) (q (ReplayFast.packedGroup 6 0x66c0cb837f0312060c0a2803b007e073c0e5946903aa10f403f80c3172e17ca0ead0dd07ba520420f88410866030c99c83e708a5072e03f8bf0835f060c0a2857f033604fc1bf81890306051401f81cf01622404061883f1e99066e09f81390bc904fe372813f0272182a09fc183028a14cc3728183028a290403e803b066a066ca088189029a04fc1388244827f060c09f8145007600fc2588245052e46448a886511b36085417f904e8337060c0a2803b007e0a2c92b8c1d066a0b5452041838306062638f8999261e188a0c1c03f039e11040c1404380864d9a0c1c145007e073c86c885f03063ea46e38f871f4e12141f68fa30a7e26020c1c03b047200fc083925f06fe05f4456413f867600ea09ec90b00360cb4454410f8aba182201dc081007503a60c18f008077043c01d813d0e3e1c748e980e9075e21c2074c10f031a03a41be803b027a474c38f80b1007e073c99c8a5b0b1a15fc2fd8297018601e40f1813e830748444b2415b852e15f209fc43f290104f601f803b021e065c09e80e906fa04fc8b380b10afe0c54585413f86ca01e452686dd0c461abc1a882a1106622f446588c702b622d209ec13d261e043a09ec03b0162043c1be80e90ab2459c2bf403b81d21c2c087803b23a615fa01dc10f06fa437409f803b01d2134c483403b827a043c1be80e908e2060c86e857f0076078489b89790022161c4224183821e04fe0cb83dc827b03a4485810f06fa241c454853f027a0cf409f831500f104fe074853f021e0df4485813d067a46bc090857f0652125c72f9217127104f658590f900764a2a08fd427024200a431b410f81d200fc8b38c1d021e1b7c29e8532821f1aac35882db148103a61bf8999007e03a409e810f0fc6044c08691cf06fe05f40c1811f2501043e074837f133200fc0e7885f1ef23ea40a282f71ecd03a6074837f02fa1b944cc803f039e02740c3851b021e06ec09f87e301860a8421e90af06a63f1209fc0952242027408781e50b0a0f5c2588a99027b00fc1bf86e5025726648c0410f807e0dfc07486e5030e146c4cc81cf051614cc3f180c3052e01e49f6843d15b103a61bf86e5007e47b40e4867a816f101454540a78242081a047c8931f2e505a040c191049d0196a538e63276a3c8202fc723066101062458a7880573a44191400b80fe020428d400982624a0a003c1850ac5000e00180090016001c9818c40800f000c00580070056051454d402b8006002c640804100ca31d40ff80030016002424580e918e1001e001800b190231c40208009000e31ec24d82790311001e001800b17ea001c571802b05f22a6a015c0030016002402f8041072e31c402e8ae1007e0f8463680850055017e001800b190201040038ae3045e31d409e806508e62a6c4d68031007e09b477c400b8082017400383c300be002c5768cb51a362ffc0538c4b011e02dc655806508e62a8c4d682f3007e04cc09f826d055e309a05bc009097a02da047c00b196a01040538c4b000e2bb402f8bff07860024657849b011e32ac25b84bd234e2aaa047c06515460b84165400b821e023c02f804100ba001c0048555001604ac0cd8cd51816330c0d782f908e62ad425183e119360fe47e6824711bd066e095800b021e023c02f804100ba001c2aa822f033604f464a83e319b504f611780210aa2154c09e8473101e1e843d587c90e8644f4227419b87f23f3412388d0827b0f84649412b8016043c0478041000e00242aa85510aa62bfc5798af900ca11cc53a8031094626cc4dd89bd076a0fe45fc410f80be010402e80070aa604ac57f8ad3096e524411b810e8257001c020805d00be04aca488d268257154c25b9491021f091c46a410b89161162047c0a7000e2b7402f8bef05f22a5c04780f305c22f32047c009014e2a5c251805f17de001c56e82f3141a306202fc041000e002402f869d014e312c62d8add001605146298a97021e313c09e87d30ece023a02fc041000e002402f8aed196a051455180651956122c25b91a705da2f5202fc00b021600240a2800b0d3a0104087812b00ca2abc239805e8257001c5548af3197a12047f58ba8821f00242aa8553091612dc22c89b509ae004400b843100ef00340504041808201dc0a6810e80ef000c03b8a3b17fe03745fa4077808201dc087ca530006292c005822680ef001c03b8aed028602de17c8aa280ef000c06e944d000e000c06e82f915c50106003800900824cac56e8143029a2a5c17c8bee808300249818a44800f00249c9800700ee010460c8bef05ea043a03bc0770006002409580cb016e126c0cd8c71154601946558639096e443464783e3196d066e004849b0006002c0c4ca9b00ca31d4074c35d18da0f8c64240b78196001c0049393016e2ffc61382f5154502de00380092726000c06580b71536307c17a8bf4816f01dc02e8007001216a4074921b25b244e45238287049202dc0fa81ca81d301dc02e8007001216a407482490b9103a600485a9272600cc2a8854f2922170c90280591f9a08344ff90f5139e18ec2b884cb01d2199a095c003190232d4005810b869a335203bc00300ee320465a80dd14c901de00180770216292c5298a271f9a29441f18a68821701dc1088003165a2ce45a6836307c62cca071c131014501de00480e3141201da071c0031746) (q (ReplayFast.packedGroup 6 0xec0b093970546005463f803f039e296c87289ed1d3a022438f890100d5022692982a3011a243c1918dda81030724043826680d73cec1908dbb1b15014e29f803b007e005460e818711c21b3c36a86db0392073c01e8335067649b463f90c12252296c029805980ea04d410d405393da09142db921702a6109421e8dda807b00f401492d6807b005401d8c7f007e005405181310495005601f81cf06fe12c40298059002a090c0ba828b007a110442f8afb162a23741798092802b016400a837f007e01ac151803d167e02043f1406b807e01641bf809d00a64a1486581c90c16064c0c380b680b3014c01d805923ce4c6c8f6405980a625741bf803b007e016436a80950112432c332806a80b3014c01d803f00b2171c035c07323d90166029895d007616a40e4837f049201bc92c8143026e0db40b781990032026c14286cf02d2082c40e866b260a039a029c03b00a614fc02c84db00b2022c0ed801500a600ec36a86390c76195c210819d017a473c035408b80b2016e24e803a80b3016c00a805902a2014c1bf8193013a0a2c942803b0d9e1b5401f81cf2196182c0458c63242e0d1c14d93ed087a09bc6ed408b80a6016c01f801500761b540e791c90fc5016e1bf828b0076014c36786d50a020cac00a8649007e073c02d808b0176067459f820b133a464433888911716205c3f68eed0ac102ee2f688668117016c1bf9285013a014c0c3818f00b2091416b8019051600ec367853f0b0616242c5826b22520b348b1875701ce4c142d8405b80b20914029803b06fe0a2c3678c63250a02740c3818f05ae00640c986d50a7e14dc31f81b70536082c13781010972189a02cc05306fe063c0c3809d05164a1401d86cf0daa14fc00a803f0a0a015402c8259052e0a64205815b0426082c0f9842680b308245e78165096a0672029c03b00a61d3401ec37f013a0a2c2588ce3002a02541518b3f04da00fc0e781c91fea432c6178199040e058c01e804d00b24a9c20a8dad088242bc39782691ae1014e1bf8015012a0a8c59f832b0076192401f81cf01021f8c4ce833b066a46441838b8b0cea014c86f81db21960224103805b074a1a4440b87d72426214c264915110be4dca044c0cb185d014e1228135028230bc029408186fe0a8c59f84b1007600fc0e78c6305420d1c1528c2f050a12549db843d215e0b9a03ec07d1f4e3c247d9407d80fa3e1c1f58f8a80fb0fa42f4401586fe022404084b1007600fc0e78171002a495c045807d02ba061c1518b3f017611c49cb848b0882217c7d08fa71f0e371c7aa80ed08c502ee1bf80810112022c03e90bf24da00ea03ec1c90076066429b853f24da448a00ac0150bc2179c01f8b3f0962073c03e40538cca091200ac37f0392022404a809d219600ec00a853f0cc6196c92a91b1185e066400c860d175e080c3c54015850a0dfc0e48089013a00540298d8503322bec045c4b1007e073c0ba807d88822a62029c0952196014c10382972679014e0fa806f0489005601d8081035a0a1401f837f0112025404e90cb039e014c90b807d002a02fc30582a328524ac419e91ec80fb432c0e4820702b6030c03c8837087a2bc2029c081049a0dfc0e48089012a432c6c281792252014c00c9267043a259472c8dbd05fe1022029c1c906fe02240cc807d007602040d6863100f214dc01f80952196070432481cf002a014c16b80c1218247b441b8b4106560a44462808b1065022604081c909620dfc01d803f039e0454086811324da0224254809502fe0a8c8658b3f038243bc21e8a988113072404490bf0382025486540818076195c38e865d11f20d2c01d86570e3a00fc32e88f906fe449c25881cf10be3e9c7c383ed1f461b3c54c80e5226900ee05d803b010204fc1bf803f08724d2a05dc03b010204fc1bf899912ba02ec01f81cf0dca504421b91510d4246443288439012a47b432390cb149240f428480ff2039020604081930102065c01f80bb0192240409f934a819326640cb80818192020409f803f0176293459f89011615032604080bb027e00fc06486e5149a05f41be8b3f1396240413990f88193020409f803b0dca46bc1be91650b0e484416d8125019104a650c812881f3050c12540bb81f2062405d40f9839204ac09f803b06fe2574436816d02ba494205dc183033604ac09f803b007e073c52680f902a60a8487281f5036e02ec0af93c3047610fc857816681f300ec09f81830392460c9998a5b0b0a16348b28181035e13242378243218e03e20d7c06308d9060601f813f0256060c372817d230606040e48a5b0b0a09840c2819b156e46bc5268281197e074ca34893b035d074e01a88b100324e8457541818302043408991cf0b99060e0e4812b02c2495c1be825f0306066465f922c839701d410d41afa4ba0cbc5ab419b825600ec8d78e4a83071ac4621417d8e3a0e1a095c12b221604ac0cd84110306065c09f803f039e42bc7408033183a291c8e7817d21c9066e29b8afb02a62ee20c1cb91007604fc4ae81970a7e14dc8f68095026e19940378ddd0032030c631813f096200ec0e7817d086e0fdc14f927d0d42135c15b867f017a163c0fb81d28257065c01f812a827f051401f8189027e0dfc1be8197033601fc0d790dd0306072c92e922b1275072e5f884ac830704fc1be81af21ba) (ReplayFast.packedGroup 6 0x47c0038118823f1fe400382ad25a613241df4119834a00fc1c9410fa60603fc24484a1093247a42c187f9020243640878119060a0c040f74119960e08541f282ff2089043e087821505fe4152087c3012629040686c8ac3021e47a42c390d915b22cc467b810107ca4202080d1e90b0a160c080410fa1b247a456185870b0a160c1828ad9166233dc1f28e1b0203301c89185e50bf903fe276803f0552217a07bd31d0b064c8206dc6f30ee1031e9819095245612841828e2a809300d40d1402f805e03e402493f501b62ab49158131026e134475983230bca0ff41828e871d060f94745402f818e35840178049955a191a017c0c71ac240ac86b9025005e0f9480a926f263a1614895912301b602146eb8049085a0ff40b590cb039203dc94940c7818e436474640c7a052435c81280f9045e040480680ff193a1a1c62c875f0c26031c396827682032c1c80a83e5205503fe0588f7081f3046407c8de901fe129410a40ff823204046f780f91bd237d41d1810e81f337dc07f8123232e33fc6fa80f90f461cc408c81011bde36f44d1811e824704046f7811907c60d246f6411f877a37aa08ccdf3023237a41f68df6823304046f78df524564c0c10a8489021d040608c8de9082e040208cc3e91bed043e3248df7021e33fc98e80db0b0a04c486b8eb31be60f946f6912b07fa42fc2e5410f9be208540878deb160e0462087c5b3008a043c39681b50ffa36c41f890eb0233435c6f683e51be5043e3fd89a31b7904066fb8def07d6435c6f940ff87c637b207cc59d073203e4238821501fe37a41f183ed07d237b46f98def010a13a463982210abe15ac1a48deb19fe37d46de861906c211ac59f83f1038903fe5a8821481f319241d884711bd227ec67483e307d237b41ae8dee81db1ee47c740e99f4a08dc6a140e78a0a285a071c0372876005408c40d596ea0812064c23d215d030e7b382f91b8d02fe6ce82fd1d9102f628e88e880934b4c025804881771ef41b540b7859a491204ec85717e500960188024809301242f2409b85f207ea04cc1b90561024e92c8544811b035c041c02901c5020605e801880d704c4759406386ca018c02d8dd9057614ea031c92d0fc60954145405b90d20da445e403b807e005401d837b014900ee31d8015259d009e2ab8208802b016c01d81c900c614fc08a865b0102521c00a86d1185e17ec03540158392018c29f8115290e016c031803b093e338c264848b0a7e198c2728081022a005401f81cf02e2009c96c8e7d087e42bc7d08dc715963e1a013c0152672018c29f803b0cc6139401f81cf0882018c29f803b0cc61394040865f0392016c0138015007e073c04189ed03be061436b93ed0c1201e2041c939084a3e92040c03b00c6198c29f8027002a00fc272892c80c700543858015007600fc031808124ae30749cb40818102072400a803b007e020c046926d14b61ac40b0837d03321b5460e90c114fa047c65983190415023601d863b002a1c7432e801b018a13f42ac4063802a00ec8948063011a296c2c485850bc20994936408d8102016c0358063011a0b3c38f80810392016c013803b0da2061402c86050c0218248c484e7103e130a046c0630102072402d8027002a00ec03586d70da20614049808d21e1024e195813d00c203a2046c0990272026a031c08100b601ac01d806316a2065c01d8635012602040e48015007e023c0cf808d029d018e0c28197007618d404980810392009c00a8099034e0cf433591c50b4e023c0318a78812702040e4805b004e005401d809301320cf4090806b0dae1b440c2809b063a06a204dc10f09cd026634a805f00c1024e040805b004e024c1d090f08127024c04081c9004e484487a94270de21c0404c80d48127005489480810392016c013803b017a024c87883a100364844a1391b90d0a49b438080292416296c8fb409380761a7400a9129218a02040e4805b004e00ec19e8121012606c404d81a70351026e0d881ad09ce18c414e80591e75024e2f2806a810304cc0bf8191022604340e4805b004e005401d845108ba48b48e785910126495c062926d0101024e99c807906e10236014821a80b7009c02d408ba342467c61786648007000c39b40598dae1b441054053832227b201ecdc704f6350c7c99335140e0e3a013c015004e1c04029837d007600f419a8b13030a064436886d718fe072401f8059011a022c0a6824502721572046c3350c1e16f412280751eae18fa02cc027007a0cd402981850076005463f81c9007e023430785bd00b20912046c03b0c720054013803d00a6061463f81c9007e022c97f8201029a0a74122408b866a16f4122806f026a1512013c1c900a6061401d801518fe00f436b84210da2082c01381c106fa00fc0e78b3f011609142c890c702ca030c21e90af1d6d022e0e481ca804f0cec19a813502461a242e082448047008c77e8e5c8047009c0118dc080a700ec00a8c7f00a605fc045808d071a092a046c17f021a072403f83270495022e0a280528113051407c405380a6494c151803b002a31fc0e481cf033230bc8cf816302c2057433291a106760224754926d14b6439419d8bc323bd022602981c90332057401d8161272e494c00a8c7f007e073c04482cf10be11046ed40898392014c617919f0cca13248d0819902ba)))) (q (q (ReplayFast.packedGroup 6 0x3a9201bd2491c92104a017c63b007619b2010c021007200ba010c02f018601f4243814500f603a47c980c300fa121c017807b1f52036c7c385a1017a350c01081451ece00dc1078c6b1f4900be061807d090e371c01b80bd005e3d9c06391a7096e12bc107803c805f371c017807d280e3ea46068af0805f030c05e85171f4a3ea406d8f87090a00ba03ec0c301361b6403e409b806e02f412580c3017e3ea42458e63013603ac6e340bfa8fe026e04d8fa280f703d403d409b8186123407a8039161a3e1c087847f1f5201ee31c80e2806f02fc01b8dc7013601ec7d48485000e3e1a03dc0c302160044290807a813700dc7d280bf018602f46a1809b01ee145c07982371ecd03de6e380bf1f52036c95040f3817e00dc04d80bd018616a401e84af2646010204dcdc71cc60be47b38af11e42371c23880f3181a508a01bc0370073398c0a28f6701363e1c01c80f6806f05148f38f67006e03a607e80c2806f479c7d48fa5017a165401b80c3017e11c46a18f93199a12bc531918e817f030c05f8dc7021e1b6405f8dc7021e00e473180e91ece03de17d85211f5103a607f80bf820602fc7318f21017e398c08180c3091603a42d3810101d70bb45278af100763d52074c0c3091602fc07440db8db2030e06180db1f52127c24d807c81b7036c73186491e42398c17d80ea81b7030c23880bf817a436405f40c38186036c7318f21028a030c06d8fa91cc60bec7b340db81b6032c6e340db81863ea47d0847d017a3e94586802e81873e8407b81190186047c06d8dc6823f12ac7c384731f4606fc7aa8f67023e0b7c7bc411f806e065409640c38232030c6e3809b09563e1a061ce630232040c061411981ee3e840a28dc708f62d447c340f781ee371c255810f828a04067c380bd1f4a00bc04d40f7820602f47d280f31f0e00bc04d8af1181a01f2079c5a7161a03a60818e63160a0bb47b383571ea902fe0178fa4817b053405f932b017a3ea205fc1431b8e3e1c04d80bd1f5202fc98d40bd828603dc6e3409b864a0e5c13c807c806300c4096407b9f0e13bc10b807c805f350c7c3880f0f421dcc0178dc7006e02f47aa80f302023d9c0748a571db6026c7d4938d23ce16a431d90c3276e09b412e82951b1e07e4094833f08563c7403d85d704a5026e40787a30e621e9c404809a820300dc7c3880f00420d4c76d8079008502f60178dc7017a03aa07fc1451b8d03ae0a28f66817b0b9416f80bd1f5100be081810102063e1c6a1880f0f561d0c0758f6714ae278476d8f93240a0bf417a8fa91ef218ec01d802f098e50ea075cf87021e203c3d087c90e5a00847d480ff1f2609ec02293350ffa04647d087950c5e03ac1f887c9074e45cc03d83c907b23e6208cd117141e0c2476d807903e1043e2d483f500f904060808fa91b8e3d5417480bc8203371c1788f5481ff203c3d58743004244ec76d8079156503f64bb8f551f520b947b3409b8d1a209c17282f701363d547bc8bf71f4503de17e8f6681b711ec5868f86818f0b8c7aa40bf847e040c15f8f6705ea02f69c98f7881371b047d3408189822154442406589aa42ba017cdc705fa2c141718fa922d23d52009c97f083a2132005c03f0026002c01a81310141004e00591e90b0a49bc2448aad27ea0b4c01a8521002618943e18b9b22460194017809b017e020417e8d9707ca3682040c11f1d9d01960a6800a802700fc005926f155a0b4c01a8521029a134442f84410831002e27690d7007e002c86d922b0912004c03291a509f1019601a80851162515a009c007006a1484005803f21b2436c44e844900ca47a42c29123017a004c31281ab06462a2c20a401390be11040094065806a005452680a1167e3a449a7400b807e002a015c63d0bf5002e86c922b0942122401a800b01460284015824521ae0194290800723d2161c0638185031a0de42c88a050101031e1458c2f018e18943e181ab06462e6c8a340c78882217c56c4065806a003400580a0805748ac268922b0912435c86d916b006a148400380c700ca028406d91c90c4a1bcc01540db8882217c8fe88be80cb47a42c385850b0645ac00a80db0882217c8fe8065158602f607e80bd11d9019697b850f010a0f5495f87e300c9036e0c681850f8618945cd83232246428c31880d380f222fa063d1e90b0e435c86d916b006a14840248c2f233e07242838a408173180ca0d40139c4e405c17e9090800f436407f8013000e02e43129111018d02e631291111d7d001e98190d901fe436c8f485830ff248ac00381190171001e00380b981a602e418083031b41034e767821505fe416a009d1e90b061fe42c2922b21b2131406983bf0182004c218857325a6328c310800705164b6456040b99d5e07ba009c0d323d2160c91584c5077e030400980f70ff2161486b803521b602e42f281cd0a5a15d489180da81ff48ac07f90d926061264080810f1d823b24583811f87ca3ae2087d0d90932040408784a11b3a047c1818e96823f126486c810101fe3aec8f485830ff2048a087c10123d2160c3fc84a101fe436408f8b07180e043c2f2803f28ad047e08080ff21b2047c1f28eb0823f47a42c187f90246049208cc119023d049608084a121b20f946cb83031d25043e6cc83031d29040698180ff0912128424c91e90b061fe4080810f0247) (ReplayFast.packedGroup 6 0x4fb2017c03f09aa049c016821100f202e419d8f61028637041718f53005e0bf47c84089810a031a022c4d5007e049c0018f8d1f063b640228f6100cb0cec31293ec808b16cc01f80030d1602241088d4113c2011439e87430e5a200c1d6857707e2184c032408985f2397201bc03f006e019202bc03f0007000c08386050ce6000c08386050e16015c59f898d0c4a105c3e194370656261c04e8a3d285e21346a781c713161e242b28088813b000c0838057286e0cac22f4057800604cc0698003020e015c39391da80af000c0839437000604cc199800302661b2c001870b020e485c048845e8007000c4c5809d12ae213492f810704e6015c4c383d3038e1f04992898d0fd21f9c00a813f0f2244bc43e896d058e4424044c9830992260202bc003020e497c04e8273109a262c006887d011204fc6a7898d131210a402b84d1130219a429393708113070c006827312ae25b445782c502ae04d44bf84cd015e40fc4c140579312000c4c58717013a255c426925f24b6041c09e898d1a9e0d144b691d905ba21f45908515130a046488b90e10b1a045a001d25b067605044b6884d1312000c00a800d010e26341e981c70d4e4c4405f4003828225b408a81e9013a255c0de884d020e21f40e1815700ae0b140014057a4b6497c426887d028225b4083811503ee093412c805703ba168c3cb898c80af496c92f809d020e04540fb814104b2095c14b805702360224080411b909a21f40e1814112da027492f925b020e26244c683850e2605dc32c8e308007054c267897f130602bc33b811b00060c4a0a0c989020e497c92d91d912fe17e408a81f5013a255c0de8145018a257426784d310fa28dc4c189810212275433b898d0e261fdc4c28119157605020a2c33b24b5050621d8e3a822b496c19d925b24be041c1a3897f022a02744ab8989048607740ed839512da0b1426a843f02823f7430c8fde82830274083834712fe045492d925f048607740ed839512da13544c388570cf22c4c350898d09a614644c0413f93aa0dec35881a5036208cc91990fd0dbd027692d925f020e04fc04e8f46827f0cd492d413d909a04cc00a887d0656497c08382190676262c0de88af038625b40ab8957058a04d44bf813d015e0c3c001c791000504f6099801510fa497c08382190676262c4b688af12ae055c08d8983099a262438b801510fa1bb44c34135868e054c0f4824d06860c32080c71d2312040204ec1db03ba07cc04e41338e16041ca1b86250462088c08394370462261c0838605167e50dc3e18625082e04cc51e84c1131a255c3e0898a826726344b6812f92ae0d144c5412d8d0e07ba095c6f1097217fa029c05325c504a601f80c6824f0084312861b131100c60158030824b1074932412388760d6a08fc937056625ca08cc2551ca9045e66082d8822b2624211884c82270fb46ad40e5887a0392087c03f25a5043692d807c802f00fc02a40118022005c085c03f0141040e98280588203156406140ff8e2a14742b340fd8056464a07bc1f7068d03d613e80151afd03b66698c8c80a306c49204037840a014401b40e5a15e0262017c14909a608ec658806f007e00b42d4917d162643f4017902107220e548c2835501ca32e2070c0e128e101de014813100ed038608880ec818f00ac907409da4f6095c04e40b9882e4fb405c8836817b27cc05e40c385de030c17d80c681b74b2443b40d9962a3fdc82183db206902ee0518015119e1474464800d014702ec05188c8817721ac29284d11185029e98181048147147c4344091805647b2043c00d130d014e9d982350452348201cc03f025d00ae01580cb00a600e203fc00b043d014e0c8828a805700e40868113039200ac0bf864c80570644015932900fe032c01c8115001a0254560835f002a16142c68c5f06ee4ed4a3780bb01b100ae0a2802b00720de40b0810d022607248e78a3d103229f435a8b36805700e41bc803f005601cc145402b822a031400a866900720584015810d001a072401f825b245a0c9c2c8807911ca014c3f1922b043d014e7b884ff12c900e6015810d022a044c0e4803f22de1c2c0998145002a02440b080c50c1a19a4877803900a6021c27983271a1a48dc46688c301b6089201cc6690e1600e409e8f708123024400a8382812f4a7c40f4091805604cc0e4810d022605fc0e091cf062200540a2870b22de0dcc7af8053027900ae086803f005601cc2a6824080ff043408a933a805700fc048400981ae0294053803301ae189477c800b005600540f381e10b0e1f0c60e8f13014647dc03f80e1188e1794004809681c33b9c07040a781ae00cc051807f2352328c92c8f13002a02c477c8ec300161f0c053851b1ff2065c96083731fe5029e0538f308057436437d802b0c0a4ddc8d492c1002a1c2c01980d71df203861b98ae4812f13ac8b1831f062e0922015c0d70c0618146518fbf0e1618940198ef90eee46a40c68009183a4e4c039809703ce161c070802b05b1025e3028601012d00f61b4803c81e700fc0a340e3883a038a075c01f022d03a6954844881c7144c0ac40db88e2239a063c2e505fa3632061c21500020b8c17740bf8a3a1dfa05ec8a5024e227a04dc383002a0e02035c03f00d5011e17c82f3008d01f621f90af004101ee2208020807b055c94d40399262)) (q (ReplayFast.packedGroup 6 0x114400584d5099e1a5c34f8ec31e520d2c88885f10131006601f801880fb00fc03e4049807e0122012c03f0049018e01f8062811700fc1854089807e26ba041c03f1d65020601f943e80ef00fc04f4075807e2132037c03f10b9015601f885080a300fc21e402d807e02946548025004e03cc14480e9117d009e01f80f3014a0a2434e802706f619a424584d125ee3c2c07688be804f00fc34e8025001650fc66092d3272e00b4334926d011a1b4436b814b00a2054c3f1802700f2139c380812b011e230a028c03f011a44ac0918054805b00b4028838480ab00fc0724051807e0234268810c805b00fca1f8153070a02343f18050800700b401f8131000600540504019873e454408f810903ad000e01f8083003200fc03a8a2b12b201540a6814304220a24037800300ae45849a5406f850a0a2402a803f0262006403a8a2b12b201bc09b8149029a050c016921b1d66003433280930a12101c093843501b20bd438d401980aa053400c4075807e020c01f813100aa05340a1802d0512022c050405189a2014202ac21101a500be0fe8075011600fc0d1401b809a00bc00d8d171ade34fc02a8d6b0016358c0c583e31aca0ef46b340559ade013469f86190036345c11480b1005e00fc02a8d6307ca359c5838089025a359202ac3ed1add006e6b7801b1ace0f8c86c8d628037006c019801f807e3be404280910141006e01f801b148e34da00dc01f1a5200bc00d8d6f009a34fc30c90d9051e358c28683e307da35946b383bd1ad5007e01f82392336007a00dc01b00f101160098988805f002c6b18d6907d235ba00dc01b041e00fc8b5801f9ac634fc385801f050a34da00fcd6f049a0fb46b583e300aa0f7c6b3401b809a345c1148d3e800300fc3128001085e21344bf8057003e003443e81250e8e44bc00d84d113021494084884901c605ec4b68985078a1ffa00dc00d10fa2634590852902f60424067400180020cac009803f010e261c43e80810666473404a87e509a6133c3ec89811306469c06f898d0eaa11144b68c01130900060178045005e006c0438339131600ac090803f109a007c4c386bf0c9e1e244c184c9130219a42b282eb262201dc000860d018202da00dc03f109a007c4c3802f0036262c04b89830f1200546a74097920a00bc00d809b12da0d9c4c5803f109a007c4c3809d0b4a058c4c286a9002a025c4c6409d930e0054055801f00ae03fc4c6409b920a00546bf8d4f013500be01f898710fa020401787490fd602542068fc8812b134c96e8980805f01dc43e803f130e213402b8b6b01560684056893f1d861034376887d0c06261c3ff8825005e25b2043c121009603f203dc5990b263a6a00fc1c7010e007a009c0d7109a0254009800d003d004e761808d013a19a44c08095079e25fc6a7898d01ae213402b852300262614057887d164201ec09240af8a623ed2009c0950e4e476c49f83cf01ae004c426409d89a2025204dc98d1316035c4268037130e15944c081c70f12260c04d93ce812b035c046884d130e071c04a8ec31a9e26344c5803700ae18943e1809d130219a48df8f71066a255a04ec037130e035c42681c71a9e262c20b878913062634388805701363394a108b21147a24fc0568d4c8137140422b8970812b3b0c0468d4f131a262c06b884d006e25b4a1786a7012a261c2b281c7130218943e184170eaa1e2443e89831756025e4b8838b24690256046898d1d8625b4097942f006e015c19a800d151d023690b80d700ae24fc426808d002a2cfc43e801f0c0625fc0ba8539130204942928747002644bc4c2915b078a25b2046c90501ae02340e780a4811b485c49f8ec301ae21344c38adb131501ee3a381091e4901ce2688069807e014642f807a809f002c7b0404d80ae3df200cc09d01ae189402681ab167e01dc3e1804f00ea01bc025854702d601a400c811d12c1013e06e862480971894025808d012a033404d807280970724025816105ae1b1a025c6cb009a01dc301806501ae07ac0e4802b002a1b1c025804f05ae025c02882d50b0a23bc8ff80c2813b01d431280d7026e05243158073826e002c02680770cca01cc1fe8ff88137035c02680770c063a4459f92fb0c4a09fc03290f70a22026c24d80572695026e8ef861109ad01de191862480e700dc032d1d1009b035c03b4045802a263201bc27306560ccc01b893f250e476a01bc2a9006e02b4022840d00ae261c0e3866f0ad1011613980d706561c9c8ed893f109a003400f80ad00ae189497d8673082e207c2fb81e901a21d14149403781ae2132017c755242e2632009c97f00ae004c65691f10249007e0e1887c8007000c1f884d500ae0b0401040038d16000c02b820f0042007c39687fb07d23e549988fb6803f0fa47ca93ad1dbd000e01f8003099e135401f81270d163e347c1802f1cba007c01b820f00f208b40268f610672189406a90ae806f1a2c00f80370286008a01bce5d1f1a16cc26a803f024e1a2c880826d01ea006c7b9809b018a0e24358803727da503c41b40378e3a135401f833b0276037c064401f9cba43cc7c68d4100e2007c8c5402f807e049c017806503d200dc107804500e6370201bc12700ca35047c684cf09aa00fc04e82371ec20ce431280c9006d027626a81271d864fb2032c4d500f2019403c8249043e) (q (ReplayFast.packedGroup 6 0x494c30a8001099a0a9c009400f800e00049308012800f073c2494005800a073c00b80010026001c26a802d001e006c1fd82731ff1006e39084cd005a135426882b8801f00c401680070e42133426a84d1020a006c164802d0e42133426a80fa800f1c8426684d509a2000493794152606001c1ce80a7002600b45458a4d001e00ac20a401b8dba41ac49d400180ae0004010401783a204dc22880828017002c07040018002009a00ac0011311004e00083f2801300243c040118002018c00b400980ae002400080728013015c000806913020024144801301964c0c047801509965094020852d0021005600982890b521fc400a82a30e4248ec00885428013004c2528009019600042d484d50ad6133401089890c2e3eb4297849080270a1414480cb00ae006c0098b0d11c62d9432088ae80270a2400d8057050a00cc0118013161a007c070401380662c34009402380460a2400d8057006602cc586801f20ba2b92011c057003b0004034401b8002015c00e4013803e15241b78ae4801300246a481430025002600d800900260b0c00dc05d00a6004c0128279049602ec7d940138016373c0048e6b05f23dbc17f80051efd002600480011f1e01a40778111010a00cc006810a801300047c7802109de00cc021801e8003004c000802904ea042c0008023009500060118ec3006e015c7b78009000202147b283e3009d0026009803320d1000600080370012024408540098036184c38580090072132472c91a5007618145e992d9005e3d8c01a8f61169e3db201dc03b092500be02280768003004c01780310016087c8d2803b0c4a105c0878001040900ee0098087039216bc03f402f8c0a2f4c094808d0cd2015c0098a8b23de06ec585402d83a200b200fc0850215006e00d800b1aa9006e6af811300361a04811401b872e006c01983e3003e355a00dcd5501f2044c68a801b060a358200dcd151aaa0fa46ac80f105fe006a016c1210062053a015c5f110ca0f5a013c989003310a403a400389aa015c00187b10f8601a2001c0570d26017c01e871d00061b8c08184d500f9000e00c80030d3a092c2248057002a1b44358805b03d9006632f8b0d272600f438e86e30d624e4c01e865d0cae1a74065803303ca079c02f80030056197c00a8a8b099e429c8358019011d000e032802d00761a4c995803d0e3a000c1e88027013100b688980038006050c01d855f0d5a1ac432e869304ca18a434e803d0e3a018401f802f005900fe001828b0d9603dc560403b807a197432b8aa5054600ec8dd869d0d2613540018061239a050c054805106f6059a01ec6570cba00f48dd8aa509aa0b04028803e807b1b3c2af402b8056157c32f86570cba45dc8dd8997128200f426a899514e6015201ec65f002a21fa015c65f002a1354015879b0fda1abc3e18997132a0154281915680571abc35886a30cbe005482e896f132600ac88e94b112b500ae01e929d113500960158024808b00ac4584043801a4442013c027131100fe02b8020802f00fc142922704aa22f412b88cb009a187c30c861d0036489c146807b1d3603ac3af876521aa1ea49e58ef7002e0e5c02480150176022435383ee802f3a6c00d804d206a203c05d847120a60e6c00b81ef23c6011c17680e71ff633ac7e5403f803608d4026402d854611d2013c155083601ba002c057000a008e31284171d86184c000804506790016002801d801a01a2002c00b01e6015c249828904da008c0028e6b1f6e35243418f94800b007419a80f309260a2400e8013005a009c002824500ae083c012826d0102043c10693010b0616242c585c100b219b4238838509ee39544d683e322463982016c4930512007400980f3048a015c0128011021e00b4002803e804f0094249828900ae15fa011c4930512007407982450102009c4a54005851a02040a984930512007402b8025041e09b4021800507da0fa4733931f00410016040849304da0a24012801d041e015c02189ad07c60fb41f484710042014405a80051e3e3c6c57380850bc50016879802303b21d7c3b983ed0bb609440028269181a3512021d0f30046397478c8d4103b2176c3af877304a20014134403f9a262e5a016c20f092609b40088f8f1cd626b403581730e560912013c335003b015c01380f3004a124c144826d005a00740d9800b0046076401f8c0d086640246248dc2807f00b4249801d004a0a24005802704da303421989ad02e62d941f182171b8a0c147cf401d89260a2407980251b1600b40138011021e002c6888e5d003a1214033401d9cba39a400e880f181a39b41788e571e56010c720402d804e124c144802d007e019e6068e6c807f00942498289005a362c008810f00f20bc47958e56805b124c1448025004e30340799009045e1aca013c00b09260a240128027005a00fc874869f1d8600441c28a4d163e019c2c486af0baa448c2a1893b0b8a038201fc02d004e009400580f309260a2404080110b5a0e1419e808d029604e4228803f00a601c41f680ec807f00fc39093ed01460d64561403f949a46bc36e8b1109ba1abc8ac85f1244e0382016c027004a002c0798493051209b4040801106f600b401f806d099a3ca4234893b017a03b4461406d8b5a036c07688c311ca25e459d8ec91b0641c433e806d1dc63c3201fc14b0272) (ReplayFast.packedGroup 2 0x57003a1354000898d09a22604006887d0a4e015c03a8015131600641ba874b0bd6208c3664001800215ac0038005249e000c39086e30d5a0022001c00524760014390800f000e000c26881cf09c2004c953808b0022002a009c0050e42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35997 : (runProg 6 (evenMask 217) (s35997,get4 s35997 0) p35997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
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
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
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
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4513 u32 32) u36 36) u96 96) u100 100)
  have u81 := (R (R (R (R Z4514 u32 32) u36 36) u96 96) u100 100)
  have u33 := (R (R (R (R Z4515 u32 32) u36 36) u96 96) u100 100)
  have u97 := (R (R (R (R Z4516 u32 32) u36 36) u96 96) u100 100)
  have u26 := (R (R (R (R (R Z5532 u32 32) u36 36) u90 90) u96 96) u100 100)
  have good : Claims4 f s35997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,Z7645,(R u1 Z3 1)⟩,⟨Z961,Z5859,Z961,Z961⟩,⟨Z2010,Z6470,Z2010,Z2010⟩,⟨(R u127 Z2837 127),Z7121,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5142 u32 32) u96 96),Z7802,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1094,Z6111,Z1094,Z1094⟩,⟨Z2154,(R Z6591 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z7227,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,(R (R Z5352 u32 32) u96 96),Z455,Z455⟩,⟨(R u26 Z1306 26),(R Z6226 u118 118),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2348,Z6737,Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7375 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,(R (R (R (R Z5710 u32 32) u36 36) u96 96) u100 100),Z703,Z703⟩,⟨(R (R Z1547 u90 90) u96 96),Z6346,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6878 u116 116),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3542,(R Z7521 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R Z7682 u116 116),(R u1 Z39 1)⟩,⟨Z979,Z5962,Z979,Z979⟩,⟨Z2039,Z6500,Z2039,Z2039⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7150 u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z5179,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R Z1177 u88 88),Z6140,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2177 108),(R Z6623 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3119 u116 116),Z7250,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5401,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1382,Z6250,Z1382,Z1382⟩,⟨Z2364,(R Z6762 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3293 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5743 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6374 u88 88),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2549 49),(R Z7051 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3632,(R Z7546 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4792,(R Z7709 u116 116),(R u1 Z90 1)⟩,⟨(R Z1017 u88 88),Z5988,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6535,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R Z7174 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5260 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1208 u32 32),Z6170,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2231,(R Z6662 u116 116),Z2231,Z2231⟩,⟨Z3194,Z7277,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5457 u32 32) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1452,Z6278,Z1452,Z1452⟩,⟨(R Z2395 u102 102),(R Z6796 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3357,Z7452,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5771 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1817 u97 97),Z6402,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2635 113),(R Z7085 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,Z7577,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4865 u36 36) u100 100),(R Z7745 u116 116),(R (R Z163 u12 12) u36 36)⟩,⟨Z1065,Z6016,Z1065,Z1065⟩,⟨Z2122,(R Z6563 u118 118),Z2122,Z2122⟩,⟨Z3005,(R Z7207 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R Z404 u88 88),Z5288,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1290 26),Z6198,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2319,Z6699,Z2319,Z2319⟩,⟨Z3226,(R Z7319 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5604 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z6310,Z1497,Z1497⟩,⟨(R Z2475 u44 44),Z6828,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3489,(R Z7502 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R (R Z911 u81 81) u90 90),Z5820,(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨(R u38 Z1929 38),(R Z6442 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2739 113),(R Z7104 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3745,Z7617,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R Z7650 u118 118),(R u1 Z12 1)⟩,⟨(R Z966 u81 81),Z5870,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2019,(R Z6482 u116 116),Z2019,Z2019⟩,⟨(R u127 Z2847 127),Z7127,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5146 u32 32) u96 96),(R Z7817 u118 118),(R u65 Z233 65)⟩,⟨(R u70 Z1119 70),Z6119,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R u108 Z2164 108),Z6598,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3068,(R Z7235 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5370 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1341,Z6231,Z1341,Z1341⟩,⟨Z2352,(R Z6746 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z7392 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R (R Z5714 u32 32) u36 36) u96 96) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6354 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6883 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3563,(R Z7525 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R Z7686 u116 116),(R u70 (R u65 Z62 65) 70)⟩,⟨Z983,Z5968,Z983,Z983⟩,⟨(R u38 Z2046 38),Z6512,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7155 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R (R Z5197 u32 32) u96 96),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨Z1183,Z6147,Z1183,Z1183⟩,⟨Z2181,Z6628,Z2181,Z2181⟩,⟨(R u63 Z3140 63),(R Z7255 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5412,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,Z6255,Z1393,Z1393⟩,⟨(R u38 Z2368 38),Z6768,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3316 u96 96),Z7423,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5748 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6379 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2576 113),Z7058,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3639,(R Z7551 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4827 u32 32) u96 96),(R Z7715 u116 116),(R u65 Z115 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5994,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2095,Z6542,Z2095,Z2095⟩,⟨Z2965,(R Z7185 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z359,(R (R Z5264 u32 32) u96 96),Z359,Z359⟩,⟨(R u26 Z1241 26),(R Z6178 u88 88),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6667 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3200,Z7289,Z3200,Z3200⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z5462 u32 32) u96 96),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1478,(R Z6284 u116 116),Z1478,Z1478⟩,⟨(R Z2399 u102 102),(R (R Z6804 u88 88) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3395,(R Z7472 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5775 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1886,Z6408,Z1886,Z1886⟩,⟨Z2656,(R Z7089 u88 88),Z2656,Z2656⟩,⟨Z3697,(R Z7585 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z5062 u32 32) u96 96),Z7755,(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1074 u81 81),(R Z6023 u118 118),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2131 u97 97),Z6568,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3014 u90 90),(R (R Z7212 u88 88) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),Z5303,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1294 26),Z6203,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2329,(R (R Z6704 u116 116) u118 118),Z2329,Z2329⟩,⟨(R u63 Z3237 63),Z7331,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5610 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1506 26),Z6315,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2479 u44 44),Z6832,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3498,(R Z7506 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z917,Z5839,Z917,Z917⟩,⟨(R u38 Z1936 38),Z6450,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2750 u118 118),Z7108,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3760,Z7629,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,Z7663,(R u65 Z21 65)⟩,⟨Z971,Z5890,Z971,Z971⟩,⟨Z2027,(R Z6488 u118 118),Z2027,Z2027⟩,⟨Z2855,Z7133,Z2855,Z2855⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z5152 u36 36) u100 100),Z7829,(R u70 Z275 70)⟩,⟨Z1153,Z6126,Z1153,Z1153⟩,⟨Z2168,Z6604,Z2168,Z2168⟩,⟨(R Z3094 u44 44),Z7239,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z492,(R (R Z5375 u36 36) u100 100),Z492,Z492⟩,⟨Z1366,Z6236,Z1366,Z1366⟩,⟨(R u38 Z2356 38),(R Z6750 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3265 63),(R Z7396 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z5732 u32 32) u96 96),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z7042,Z2541,Z2541⟩,⟨Z3575,(R Z7530 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4757 u32 32) u96 96),Z7693,(R u70 (R u65 Z66 65) 70)⟩,⟨Z987,(R Z5975 u88 88),Z987,Z987⟩,⟨Z2065,(R Z6522 u116 116),Z2065,Z2065⟩,⟨(R u49 Z2921 49),(R Z7160 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z5205,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1189,Z6156,Z1189,Z1189⟩,⟨Z2203,Z6640,Z2203,Z2203⟩,⟨(R u127 Z3154 127),Z7265,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z594 76),Z5417,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1403,Z6262,Z1403,Z1403⟩,⟨Z2378,(R Z6777 u118 118),Z2378,Z2378⟩,⟨Z3320,Z7437,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5752 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1791 u33 33),(R (R Z6390 u88 88) u116 116),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2596 49),Z7070,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3645,(R (R Z7561 u88 88) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4852 u32 32) u96 96),(R Z7727 u116 116),(R u65 Z126 65)⟩,⟨(R Z1046 u17 17),Z5999,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2107 u33 33),Z6548,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u26 Z2981 26),Z7195,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z377 u6 6),(R (R Z5269 u36 36) u100 100),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1277,Z6186,Z1277,Z1277⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6672,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3210,Z7296,Z3210,Z3210⟩⟩,⟨⟨Z618,Z5503,Z618,Z618⟩,⟨Z1482,Z6290,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6817,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z7490 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5780 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6414,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2671 u36 36),(R Z7094 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3704,(R Z7594 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5077 u32 32) u96 96),Z7765,(R u76 Z178 76)⟩,⟨Z1078,Z6028,Z1078,Z1078⟩,⟨Z2136,Z6575,Z2136,Z2136⟩,⟨Z3018,Z7216,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z5309,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1298 26),Z6210,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2339,(R Z6710 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z7343,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R (R Z5659 u32 32) u96 96),Z671,Z671⟩,⟨(R u26 Z1517 26),Z6323,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u108 Z2497 108),Z6841,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3506,(R Z7511 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R Z941 u17 17),Z5845,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1977,Z6456,Z1977,Z1977⟩,⟨(R u38 Z2770 38),Z7112,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3764,Z7633,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3866,(R Z7670 u116 116),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z975,(R Z5947 u118 118),Z975,Z975⟩,⟨(R u38 Z2032 38),Z6495,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2872,Z7144,Z2872,Z2872⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z5156 u36 36) u100 100),Z7839,(R u70 Z285 70)⟩,⟨Z1168,Z6132,Z1168,Z1168⟩,⟨(R u108 Z2173 108),(R Z6618 u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3109 108),(R Z7245 u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z510 u90 90),Z5393,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1371,Z6243,Z1371,Z1371⟩,⟨Z2360,Z6754,Z2360,Z2360⟩,⟨(R u63 Z3270 63),(R Z7401 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,(R (R Z5736 u32 32) u96 96),Z720,Z720⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6367 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2545 49),Z7046,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3593,(R Z7539 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4780,Z7698,(R u65 Z70 65)⟩,⟨Z998,Z5982,Z998,Z998⟩,⟨(R (R Z2078 u100 100) u102 102),Z6530,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),Z7169,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),Z5218,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1198,(R Z6163 u118 118),Z1198,Z1198⟩,⟨(R u108 Z2218 108),(R Z6648 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3165 127),Z7271,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5449,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1430 76),Z6267,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2386,(R Z6791 u118 118),Z2386,Z2386⟩,⟨Z3328,Z7443,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5765 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6396 u88 88) u118 118),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2610 49),Z7081,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3661,(R (R Z7565 u88 88) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4857 u32 32) u96 96),(R Z7731 u116 116),(R u65 Z130 65)⟩,⟨Z1053,Z6007,Z1053,Z1053⟩,⟨Z2113,(R Z6558 u116 116),Z2113,Z2113⟩,⟨Z2994,(R Z7203 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z5273 u36 36) u100 100),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6192,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2295,(R Z6694 u118 118),Z2295,Z2295⟩,⟨Z3219,(R Z7310 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5600 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,Z6298,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6822,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,(R (R Z7498 u88 88) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z887 u17 17),(R (R Z5786 u36 36) u100 100),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R Z1923 u97 97),Z6434,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2706 49),Z7098,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3733,Z7611,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5127 u32 32) u96 96),Z7793,(R Z190 u100 100)⟩,⟨Z1085,Z6106,Z1085,Z1085⟩,⟨Z2144,Z6586,Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z7223,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5316 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1302 26),Z6219,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2343,Z6732,Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z7356,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z5664 u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1534,(R Z6339 u116 116),Z1534,Z1534⟩,⟨(R u49 Z2511 49),Z6856,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3524,(R Z7515 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z951,Z5853,Z951,Z951⟩,⟨Z2004,Z6462,Z2004,Z2004⟩,⟨(R u63 Z2814 63),Z7117,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3774,(R Z7640 u116 116),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,Z7646,(R u1 Z5 1)⟩,⟨Z962,Z5865,Z962,Z962⟩,⟨Z2013,Z6472,Z2013,Z2013⟩,⟨(R u127 Z2840 127),Z7124,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5143 u32 32) u96 96),(R Z7805 u116 116),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1107,(R Z6114 u88 88),Z1107,Z1107⟩,⟨Z2155,(R Z6594 u118 118),Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z7230,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z5356,Z459,Z459⟩,⟨(R u26 Z1307 26),(R Z6227 u118 118),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2349,Z6738,Z2349,Z2349⟩,⟨(R u127 Z3258 127),(R Z7380 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,(R (R (R (R Z5711 u32 32) u36 36) u96 96) u100 100),Z704,Z704⟩,⟨(R (R Z1548 u90 90) u96 96),Z6348,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6880,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3545,(R Z7522 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R Z7683 u118 118),(R u1 Z43 1)⟩,⟨Z980,Z5963,Z980,Z980⟩,⟨Z2040,Z6503,Z2040,Z2040⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7151,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z5183,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R Z1179 u88 88),Z6143,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2178 108),(R Z6624 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3124,Z7251,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5402,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1388,Z6251,Z1388,Z1388⟩,⟨(R u38 Z2365 38),Z6763,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3295 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5745 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6375 u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2550 49),Z7052,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3633,(R Z7548 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4795,(R Z7710 u118 118),(R u1 Z91 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5990,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z7176,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5261 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,Z6172,Z1235,Z1235⟩,⟨Z2241,(R Z6663 u116 116),Z2241,Z2241⟩,⟨Z3195,Z7282,Z3195,Z3195⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5458 u32 32) u96 96),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1468,Z6280,Z1468,Z1468⟩,⟨(R Z2396 u102 102),(R Z6799 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3359,(R Z7459 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5772 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,⟨(R u113 Z2636 113),(R Z7086 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,Z7578,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4876,Z7750,(R Z164 u36 36)⟩,⟨(R Z1070 u81 81),(R Z6018 u116 116),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2125,(R Z6564 u118 118),Z2125,Z2125⟩,⟨Z3008,(R Z7208 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z406,Z5289,Z406,Z406⟩,⟨(R u26 Z1291 26),Z6199,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2326,Z6700,Z2326,Z2326⟩,⟨(R Z3227 u118 118),Z7321,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5605 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z6311,Z1499,Z1499⟩,⟨(R Z2476 u44 44),Z6829,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3491,(R Z7503 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z913 u81 81),Z5823,(R Z913 u81 81),(R Z913 u81 81)⟩,⟨(R u38 Z1930 38),(R Z6444 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2743 113),(R Z7105 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,Z7622,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3830,Z7651,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z967 u81 81),Z5871,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2022,(R Z6483 u116 116),Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z7129,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5147 u32 32) u96 96),Z7819,(R u65 Z237 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6120,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2165 108),Z6599,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3071,(R Z7236 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z5371 u32 32) u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1343,Z6232,Z1343,Z1343⟩,⟨(R u38 Z2353 38),Z6747,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3262 127),(R Z7393 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z710,(R (R (R (R Z5715 u32 32) u36 36) u96 96) u100 100),Z710,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6356 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z7039 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3570,(R Z7527 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7687 u118 118),(R u65 Z63 65)⟩,⟨Z984,Z5970,Z984,Z984⟩,⟨Z2050,Z6518,Z2050,Z2050⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7156 u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z300,(R (R Z5198 u36 36) u100 100),Z300,Z300⟩,⟨Z1185,Z6148,Z1185,Z1185⟩,⟨Z2182,Z6631,Z2182,Z2182⟩,⟨(R u127 Z3151 127),Z7256,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5414,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,Z6256,Z1394,Z1394⟩,⟨Z2371,Z6769,Z2371,Z2371⟩,⟨Z3317,(R Z7432 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5749 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6380 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2577 113),Z7062,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3641,(R Z7553 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4838 u32 32) u96 96),(R Z7716 u118 118),(R u65 Z116 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5995,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2096,Z6543,Z2096,Z2096⟩,⟨Z2968,(R Z7186 u118 118),Z2968,Z2968⟩⟩,⟨⟨Z370,(R (R Z5265 u32 32) u96 96),Z370,Z370⟩,⟨Z1254,(R Z6180 u88 88),Z1254,Z1254⟩,⟨(R u108 Z2274 108),(R Z6668 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3201,(R (R Z7290 u116 116) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5463 u32 32) u96 96),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1479,(R Z6286 u118 118),Z1479,Z1479⟩,⟨(R Z2400 u102 102),(R Z6805 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3397,(R (R Z7486 u116 116) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5776 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1897 u33 33),Z6410,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2665,(R Z7091 u88 88),Z2665,Z2665⟩,⟨Z3699,(R Z7586 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5063 u36 36) u100 100),(R Z7756 u116 116),(R u76 Z172 76)⟩,⟨(R Z1075 u81 81),(R Z6024 u118 118),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2133 u97 97),Z6570,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3015 u90 90),(R (R Z7213 u88 88) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),Z5304,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1295 26),Z6204,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2330,(R Z6706 u116 116),Z2330,Z2330⟩,⟨(R u63 Z3238 63),Z7332,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5614 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1507 26),Z6316,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u108 Z2491 108),Z6835,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3500,(R Z7508 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z922,Z5840,Z922,Z922⟩,⟨(R u38 Z1938 38),Z6452,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2767 38),Z7109,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3761,(R (R Z7630 u116 116) u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R Z7665 u118 118),(R u65 Z24 65)⟩,⟨Z972,Z5915,Z972,Z972⟩,⟨Z2028,Z6490,Z2028,Z2028⟩,⟨Z2859,(R Z7134 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z5153 u36 36) u100 100),(R Z7831 u116 116),(R u70 Z276 70)⟩,⟨Z1154,Z6128,Z1154,Z1154⟩,⟨Z2169,Z6607,Z2169,Z2169⟩,⟨(R u108 Z3100 108),Z7240,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5377 u36 36) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1367,(R Z6238 u88 88),Z1367,Z1367⟩,⟨(R u38 Z2357 38),Z6751,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3266 63),(R Z7397 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z5733 u32 32) u96 96),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),Z7043,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3578,(R Z7532 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4773 u32 32) u96 96),(R Z7694 u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨Z988,(R Z5976 u88 88),Z988,Z988⟩,⟨Z2066,(R Z6526 u118 118),Z2066,Z2066⟩,⟨(R u49 Z2932 49),Z7162,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z5207,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1192,(R Z6158 u116 116),Z1192,Z1192⟩,⟨(R Z2212 u44 44),(R Z6642 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z7268,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5432 u32 32) u96 96),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u26 Z1409 26),Z6263,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2380,Z6778,Z2380,Z2380⟩,⟨Z3324,Z7440,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5761 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R (R Z6391 u88 88) u116 116),Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z7071,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3647,(R (R Z7562 u88 88) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4853 u32 32) u96 96),(R Z7728 u118 118),(R u65 Z127 65)⟩,⟨(R Z1048 u17 17),Z6003,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2108 u33 33),Z6555,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u26 Z2984 26),(R Z7199 u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z5270 u36 36) u100 100),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1280,Z6187,Z1280,Z1280⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6690 u116 116),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3213,(R Z7305 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z619 15),Z5507,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1490,Z6291,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6818,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3451,(R Z7491 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5783 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6416,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2672 u36 36),Z7095,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3706,Z7596,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z179,(R (R Z5091 u32 32) u96 96),(R (R Z7766 u116 116) u118 118),Z179⟩,⟨Z1080,Z6102,Z1080,Z1080⟩,⟨Z2141,Z6576,Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z7217,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z5310,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1299 26),Z6211,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2340,(R Z6711 u118 118),Z2340,Z2340⟩,⟨(R u127 Z3250 127),Z7349,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R (R Z5660 u32 32) u96 96),Z690,Z690⟩,⟨(R u26 Z1518 26),Z6327,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u108 Z2498 108),Z6844,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3517,(R Z7512 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z948,Z5846,Z948,Z948⟩,⟨Z1978,Z6458,Z1978,Z1978⟩,⟨(R u38 Z2773 38),Z7114,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3765,Z7635,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,(R Z7671 u118 118),Z35⟩,⟨Z976,Z5958,Z976,Z976⟩,⟨(R u38 Z2033 38),Z6496,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2875,Z7145,Z2875,Z2875⟩⟩,⟨⟨(R u70 Z287 70),Z5173,(R Z7841 u116 116),(R u70 Z287 70)⟩,⟨Z1171,Z6135,Z1171,Z1171⟩,⟨(R u108 Z2174 108),(R Z6619 u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3110,(R Z7246 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z531 15),Z5394,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1375,Z6244,Z1375,Z1375⟩,⟨Z2361,Z6757,Z2361,Z2361⟩,⟨(R u63 Z3272 63),(R Z7403 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5737 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6368 u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2546 49),Z7047,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3595,(R Z7542 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4781,(R Z7703 u118 118),(R u65 Z71 65)⟩,⟨Z999,Z5983,Z999,Z999⟩,⟨(R (R Z2079 u100 100) u102 102),Z6531,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2947 113),(R (R Z7170 u116 116) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5236 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1201,(R Z6164 u118 118),Z1201,Z1201⟩,⟨(R u108 Z2219 108),Z6651,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3166 127),Z7274,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z602 76),Z5450,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1440 76),Z6268,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2387,(R Z6793 u88 88),Z2387,Z2387⟩,⟨Z3335,Z7445,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5768 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6398 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2632 113),(R Z7082 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3665,(R (R Z7566 u88 88) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4858 u32 32) u96 96),(R Z7732 u118 118),Z139⟩,⟨Z1057,Z6008,Z1057,Z1057⟩,⟨Z2116,(R Z6559 u116 116),Z2116,Z2116⟩,⟨Z2997,(R Z7204 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z5274 u36 36) u100 100),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6194,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2300,(R Z6695 u118 118),Z2300,Z2300⟩,⟨Z3222,(R Z7313 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5601 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z6302,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6825,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,(R (R Z7499 u88 88) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z902,(R (R Z5787 u36 36) u100 100),Z902,Z902⟩,⟨(R u38 Z1925 38),Z6435,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2707 49),Z7100,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3735,Z7614,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,(R (R Z5128 u36 36) u100 100),Z7799,Z194⟩,⟨Z1087,Z6107,Z1087,Z1087⟩,⟨Z2145,Z6587,Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R Z7224 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5326,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1303 26),Z6220,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2344,(R Z6734 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z7359 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z5665 u36 36) u100 100),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1535,(R Z6342 u118 118),Z1535,Z1535⟩,⟨(R u49 Z2514 49),Z6862,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3525,(R Z7518 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z952,Z5854,Z952,Z952⟩,⟨Z2006,Z6464,Z2006,Z2006⟩,⟨(R u63 Z2815 63),Z7118,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3793,(R Z7641 u118 118),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,Z7648,(R u1 Z8 1)⟩,⟨(R Z964 u81 81),Z5867,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2015,Z6479,Z2015,Z2015⟩,⟨(R u127 Z2841 127),(R Z7125 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5144 u32 32) u96 96),(R Z7812 u116 116),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1108 70),(R Z6115 u88 88),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2156,(R Z6595 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z7231,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z465 26),(R (R (R (R Z5363 u32 32) u36 36) u96 96) u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),(R Z6228 u118 118),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2350 38),Z6740,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3259 127),(R Z7381 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R (R Z5712 u32 32) u36 36) u96 96) u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6350 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),(R (R Z6881 u116 116) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3546,(R Z7523 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7684,(R u1 Z44 1)⟩,⟨Z981,Z5964,Z981,Z981⟩,⟨(R u38 Z2044 38),Z6504,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7152,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),Z5186,(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨(R Z1180 u88 88),Z6144,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2179,Z6626,Z2179,Z2179⟩,⟨(R u63 Z3127 63),Z7253,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5408,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,Z6252,Z1390,Z1390⟩,⟨(R u38 Z2366 38),(R Z6765 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3296 127),(R Z7421 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5746 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z6376 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2551 49),(R Z7054 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3635,(R (R Z7549 u88 88) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4796,Z7711,(R u1 Z92 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5991,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2084,Z6539,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z7177,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,(R (R Z5262 u32 32) u96 96),Z349,Z349⟩,⟨(R u26 Z1236 26),Z6174,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2269 108),(R Z6664 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3196,(R Z7287 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5460 u32 32) u96 96),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1470,(R Z6282 u116 116),Z1470,Z1470⟩,⟨Z2397,(R Z6802 u88 88),Z2397,Z2397⟩,⟨Z3392,(R Z7465 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5773 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1873 38),Z6406,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2645 u116 116),(R Z7087 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3690,Z7581,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4885,(R Z7751 u116 116),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1071 u81 81),(R Z6019 u116 116),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2128,Z6566,Z2128,Z2128⟩,⟨Z3012,(R Z7209 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z408 1),Z5296,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1292 26),Z6200,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2327,(R (R Z6702 u116 116) u118 118),Z2327,Z2327⟩,⟨(R Z3228 u118 118),(R Z7329 u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5606 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z6312,Z1500,Z1500⟩,⟨(R Z2477 u44 44),Z6830,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3495,(R Z7504 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R Z914 u81 81) u90 90),Z5824,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨(R u38 Z1932 38),Z6446,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2744 113),Z7106,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3758,(R Z7627 u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,Z7659,(R u65 Z19 65)⟩,⟨(R Z969 u81 81),Z5872,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2024,(R Z6486 u118 118),Z2024,Z2024⟩,⟨(R u127 Z2850 127),Z7130,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5149 u36 36) u100 100),Z7822,(R u65 Z238 65)⟩,⟨Z1129,Z6122,Z1129,Z1129⟩,⟨(R u108 Z2166 108),Z6600,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3086,Z7237,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5372 u32 32) u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1363,Z6234,Z1363,Z1363⟩,⟨Z2354,Z6748,Z2354,Z2354⟩,⟨(R u127 Z3263 127),Z7394,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u70 Z711 70),(R (R (R (R Z5716 u32 32) u36 36) u96 96) u100 100),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6358 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z7040,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,(R (R Z7528 u88 88) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z7689,(R u65 Z64 65)⟩,⟨Z985,Z5971,Z985,Z985⟩,⟨(R Z2055 u36 36),Z6519,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2912,Z7157,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z5203,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1186,Z6154,Z1186,Z1186⟩,⟨Z2187,Z6632,Z2187,Z2187⟩,⟨(R u127 Z3152 127),(R Z7263 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5415,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1396 26),Z6259,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2375,Z6775,Z2375,Z2375⟩,⟨Z3318,Z7434,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5750 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6386 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z7066 u118 118),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3642,(R (R Z7554 u88 88) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4849 u32 32) u36 36) u96 96) u100 100),Z7717,(R u65 Z117 65)⟩,⟨Z1023,Z5996,Z1023,Z1023⟩,⟨(R Z2104 u33 33),Z6544,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2977,(R Z7188 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z372,(R (R Z5266 u32 32) u96 96),Z372,Z372⟩,⟨Z1273,Z6182,Z1273,Z1273⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6670,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3203,(R Z7291 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5500,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1480,(R Z6287 u118 118),Z1480,Z1480⟩,⟨Z2401,Z6807,Z2401,Z2401⟩,⟨Z3412,(R Z7488 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5777 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z6411,Z1911,Z1911⟩,⟨(R Z2668 u36 36),(R (R Z7092 u88 88) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3701,Z7587,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z173,Z5068,Z7758,Z173⟩,⟨Z1076,Z6026,Z1076,Z1076⟩,⟨(R Z2134 u97 97),Z6571,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3016 u90 90),(R Z7214 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),Z5306,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1296 26),Z6207,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2331,(R Z6707 u116 116),Z2331,Z2331⟩,⟨(R u63 Z3247 63),Z7336,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5653 u32 32) u36 36) u96 96) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,Z6318,Z1508,Z1508⟩,⟨(R u108 Z2492 108),(R Z6836 u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3501,(R (R Z7509 u88 88) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z938 u17 17),Z5841,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u38 Z1941 38),Z6454,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2768,Z7110,Z2768,Z2768⟩,⟨Z3762,(R Z7631 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z7666,(R u65 Z25 65)⟩,⟨Z973,Z5918,Z973,Z973⟩,⟨Z2029,Z6492,Z2029,Z2029⟩,⟨Z2865,(R Z7135 u118 118),Z2865,Z2865⟩⟩,⟨⟨(R u70 Z281 70),(R (R Z5154 u36 36) u100 100),(R Z7832 u118 118),(R u70 Z281 70)⟩,⟨Z1155,Z6130,Z1155,Z1155⟩,⟨Z2171,Z6615,Z2171,Z2171⟩,⟨Z3101,Z7241,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5378 u36 36) u100 100),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1369,(R Z6240 u88 88),Z1369,Z1369⟩,⟨Z2358,Z6752,Z2358,Z2358⟩,⟨(R u63 Z3267 63),(R Z7399 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z716,(R (R Z5734 u32 32) u96 96),Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6364 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),Z7044,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3589,(R (R Z7537 u88 88) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4774 u36 36) u100 100),(R Z7695 u118 118),(R u70 (R u65 Z68 65) 70)⟩,⟨Z989,Z5978,Z989,Z989⟩,⟨Z2076,(R Z6527 u118 118),Z2076,Z2076⟩,⟨(R u113 Z2940 113),(R Z7167 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5211 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1194,(R Z6159 u116 116),Z1194,Z1194⟩,⟨(R Z2214 u44 44),(R Z6643 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7269 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z599 76),Z5440,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1428 76),Z6264,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2381,(R Z6779 u88 88),Z2381,Z2381⟩,⟨Z3325,(R Z7441 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5762 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,(R (R Z6394 u88 88) u118 118),Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z7072,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3649,(R Z7563 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4855 u32 32) u96 96),Z7729,(R u65 Z128 65)⟩,⟨Z1051,Z6004,Z1051,Z1051⟩,⟨(R Z2109 u33 33),Z6556,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2986,(R Z7200 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z5271 u36 36) u100 100),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6188,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6691 u116 116),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3215,(R Z7308 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5587 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1491,Z6292,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6819,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,(R Z7494 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z864,(R (R Z5784 u36 36) u100 100),Z864,Z864⟩,⟨(R (R Z1920 u97 97) u102 102),Z6423,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2673 u36 36),Z7096,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3719,Z7604,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5116 u32 32) u96 96),(R Z7767 u116 116),(R u76 Z181 76)⟩,⟨Z1081,Z6103,Z1081,Z1081⟩,⟨Z2142,Z6579,Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z7218,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z5311,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1300 26),Z6212,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2341,(R Z6712 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3251 127),(R Z7350 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z5661 u32 32) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u26 Z1519 26),Z6336,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2504,(R Z6845 u116 116),Z2504,Z2504⟩,⟨Z3519,(R Z7513 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z949,Z5847,Z949,Z949⟩,⟨Z2001,Z6459,Z2001,Z2001⟩,⟨Z2775,(R Z7115 u116 116),Z2775,Z2775⟩,⟨Z3767,Z7636,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,Z7672,(R u1 Z37 1)⟩,⟨Z977,Z5959,Z977,Z977⟩,⟨(R u38 Z2034 38),Z6498,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2877,Z7148,Z2877,Z2877⟩⟩,⟨⟨(R u70 Z290 70),Z5174,(R Z7850 u116 116),(R u70 Z290 70)⟩,⟨Z1174,Z6136,Z1174,Z1174⟩,⟨(R u108 Z2175 108),(R Z6620 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3113 108),Z7247,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5399,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1376,Z6246,Z1376,Z1376⟩,⟨(R u38 Z2362 38),Z6760,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3291 127),(R Z7404 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5740 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6370 u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2547 49),Z7049,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,(R (R Z7544 u88 88) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4788 u32 32) u96 96),Z7705,Z88⟩,⟨Z1004,Z5984,Z1004,Z1004⟩,⟨(R Z2080 u102 102),Z6532,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2952 113),(R Z7171 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5247 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1204 u32 32),Z6166,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2223 108),Z6659,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3175,(R Z7275 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z603 76),Z5451,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6271,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2390,(R Z6794 u88 88),Z2390,Z2390⟩,⟨Z3351,(R Z7450 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5769 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6399 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2633 113),(R Z7083 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3675,Z7567,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4860 u36 36) u100 100),Z7737,Z141⟩,⟨Z1058,Z6014,Z1058,Z1058⟩,⟨Z2119,(R Z6560 u116 116),Z2119,Z2119⟩,⟨Z3002,(R Z7205 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u70 Z394 70),(R (R Z5276 u36 36) u100 100),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1287 u81 81),Z6195,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2302,(R Z6696 u118 118),Z2302,Z2302⟩,⟨(R Z3224 u118 118),(R (R Z7317 u88 88) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5602 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z6306,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6826 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,(R Z7500 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z903,(R (R Z5788 u36 36) u100 100),Z903,Z903⟩,⟨(R u38 Z1926 38),Z6436,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2719 49),Z7101,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3739,(R Z7615 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z5138 u32 32) u36 36) u96 96) u100 100),(R Z7800 u116 116),(R u1 Z213 1)⟩,⟨Z1089,Z6108,Z1089,Z1089⟩,⟨Z2146,Z6588,Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z7225 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5341 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1304 26),(R Z6222 u116 116),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2345,Z6735,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z7360 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z5669 u36 36) u100 100),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1536,(R Z6343 u118 118),Z1536,Z1536⟩,⟨(R u49 Z2515 49),(R Z6866 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3536,(R (R Z7519 u88 88) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z953,Z5857,Z953,Z953⟩,⟨Z2007,Z6466,Z2007,Z2007⟩,⟨(R u63 Z2826 63),Z7119,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,Z7642,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R Z7649 u116 116),(R u1 Z9 1)⟩,⟨(R Z965 u81 81),Z5868,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2016,Z6480,Z2016,Z2016⟩,⟨(R u127 Z2846 127),(R Z7126 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5145 u32 32) u96 96),(R Z7816 u116 116),(R u65 Z232 65)⟩,⟨(R u70 Z1110 70),Z6118,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u108 Z2163 108),(R Z6596 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3063 127),Z7234,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z5366 u32 32) u96 96),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1310 26),Z6230,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2351,(R Z6745 u116 116),Z2351,Z2351⟩,⟨(R u127 Z3260 127),Z7387,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u70 Z706 70),(R (R (R (R Z5713 u32 32) u36 36) u96 96) u100 100),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1550 u96 96),(R Z6352 u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2527 113),(R Z6882 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3547,(R Z7524 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R (R Z7685 u116 116) u118 118),(R u1 Z45 1)⟩,⟨Z982,Z5967,Z982,Z982⟩,⟨(R u38 Z2045 38),Z6507,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7154,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z5189,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1181,Z6146,Z1181,Z1181⟩,⟨Z2180,Z6627,Z2180,Z2180⟩,⟨(R u63 Z3128 63),(R Z7254 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5411,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1392,Z6254,Z1392,Z1392⟩,⟨Z2367,Z6767,Z2367,Z2367⟩,⟨(R u127 Z3298 127),Z7422,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5747 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R Z6378 u88 88),Z1783,Z1783⟩,⟨(R u113 Z2575 113),Z7057,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3637,(R (R Z7550 u88 88) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4802 u32 32) u96 96),Z7714,(R u1 Z104 1)⟩,⟨(R Z1020 u116 116),Z5992,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2086,Z6540,Z2086,Z2086⟩,⟨Z2961,Z7178,Z2961,Z2961⟩⟩,⟨⟨Z353,(R (R Z5263 u32 32) u96 96),Z353,Z353⟩,⟨(R u26 Z1239 26),Z6176,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 Z2271 108),(R Z6666 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3197,(R Z7288 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z5461 u32 32) u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1471,(R Z6283 u116 116),Z1471,Z1471⟩,⟨(R Z2398 u102 102),(R (R Z6803 u88 88) u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3393,(R Z7466 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5774 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1874 38),Z6407,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2654,(R Z7088 u88 88),Z2654,Z2654⟩,⟨Z3691,Z7584,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4886,(R Z7752 u118 118),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1072 u81 81),(R Z6022 u118 118),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2130 u97 97),Z6567,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3013 u90 90),(R Z7211 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z411 1),Z5297,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1293 26),Z6202,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2328,(R (R Z6703 u116 116) u118 118),Z2328,Z2328⟩,⟨(R Z3229 u118 118),(R Z7330 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5607 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1505 26),Z6314,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2478,Z6831,Z2478,Z2478⟩,⟨Z3496,(R Z7505 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R (R Z915 u81 81) u90 90),Z5834,(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨(R u38 Z1935 38),Z6448,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2745 113),Z7107,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3759,(R Z7628 u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7660,(R u65 Z20 65)⟩,⟨Z970,Z5886,Z970,Z970⟩,⟨Z2025,(R Z6487 u118 118),Z2025,Z2025⟩,⟨(R u127 Z2852 127),Z7131,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5150 u36 36) u100 100),(R Z7828 u118 118),(R u65 Z239 65)⟩,⟨Z1130,Z6124,Z1130,Z1130⟩,⟨Z2167,Z6603,Z2167,Z2167⟩,⟨(R Z3092 u44 44),Z7238,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z5374 u36 36) u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1364,Z6235,Z1364,Z1364⟩,⟨Z2355,Z6749,Z2355,Z2355⟩,⟨Z3264,(R (R Z7395 u116 116) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z5728 u32 32) u96 96),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6360 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7041,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3574,(R (R Z7529 u88 88) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,Z7690,(R u65 Z65 65)⟩,⟨Z986,(R Z5974 u88 88),Z986,Z986⟩,⟨Z2064,Z6520,Z2064,Z2064⟩,⟨(R u49 Z2920 49),Z7159,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z5204,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1188,Z6155,Z1188,Z1188⟩,⟨Z2189,Z6639,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7264,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z593 76),Z5416,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1398 26),Z6260,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2377,(R Z6776 u116 116),Z2377,Z2377⟩,⟨Z3319,Z7436,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5751 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6388 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2594,Z7067,Z2594,Z2594⟩,⟨Z3644,(R Z7556 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4851 u32 32) u96 96),Z7722,(R u65 Z118 65)⟩,⟨Z1025,Z5998,Z1025,Z1025⟩,⟨(R Z2105 u33 33),Z6547,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u26 Z2978 26),Z7191,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z5267 u32 32) u96 96),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1274,Z6184,Z1274,Z1274⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6671,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3209,(R Z7292 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z612 76),Z5502,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1481,(R Z6288 u118 118),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6816 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3415,(R Z7489 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5779 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1912,Z6412,Z1912,Z1912⟩,⟨(R Z2670 u36 36),(R (R Z7093 u88 88) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3703,Z7590,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5069,(R Z7763 u116 116),(R u76 Z175 76)⟩,⟨Z1077,Z6027,Z1077,Z1077⟩,⟨(R Z2135 u97 97),Z6572,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3017 u90 90),Z7215,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z5307,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1297 26),Z6208,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2338,(R Z6708 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R Z7340 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R (R Z5656 u32 32) u96 96),Z669,Z669⟩,⟨Z1510,Z6319,Z1510,Z1510⟩,⟨(R u108 Z2493 108),(R Z6837 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3505,(R (R Z7510 u88 88) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R Z940 u17 17),Z5843,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u38 (R Z1950 u6 6) 38),Z6455,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨(R u38 Z2769 38),Z7111,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3763,(R Z7632 u118 118),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,Z7669,(R u65 Z28 65)⟩,⟨Z974,Z5923,Z974,Z974⟩,⟨Z2030,Z6494,Z2030,Z2030⟩,⟨Z2871,Z7136,Z2871,Z2871⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z5155 u36 36) u100 100),(R Z7837 u116 116),(R u70 Z284 70)⟩,⟨Z1167,Z6131,Z1167,Z1167⟩,⟨Z2172,Z6616,Z2172,Z2172⟩,⟨(R u108 Z3107 108),Z7244,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5379 u36 36) u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1370,Z6242,Z1370,Z1370⟩,⟨(R u38 Z2359 38),Z6753,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3269 63),(R Z7400 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z5735 u32 32) u96 96),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1712,(R Z6366 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z7045,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3591,(R Z7538 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4776,Z7696,(R u65 Z69 65)⟩,⟨Z990,Z5980,Z990,Z990⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6528 u118 118),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),(R Z7168 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5212 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1195,(R Z6162 u118 118),Z1195,Z1195⟩,⟨(R u108 Z2217 108),(R Z6647 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),(R Z7270 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5443 u32 32) u96 96),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1429,Z6266,Z1429,Z1429⟩,⟨Z2384,Z6782,Z2384,Z2384⟩,⟨Z3327,(R Z7442 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5764 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1810,(R (R Z6395 u88 88) u118 118),Z1810,Z1810⟩,⟨(R u49 Z2609 49),(R Z7080 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3651,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4856 u32 32) u96 96),(R (R Z7730 u116 116) u118 118),(R u65 Z129 65)⟩,⟨Z1052,Z6006,Z1052,Z1052⟩,⟨Z2110,(R Z6557 u116 116),Z2110,Z2110⟩,⟨Z2992,(R Z7202 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z386,(R (R Z5272 u36 36) u100 100),Z386,Z386⟩,⟨(R (R Z1283 u81 81) u90 90),Z6190,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6692 u116 116),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3216,(R Z7309 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5598 u32 32) u36 36) u96 96) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,(R Z6294 u88 88),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6821,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,(R Z7497 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5785 u36 36) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6428,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2700,Z7097,Z2700,Z2700⟩,⟨Z3722,(R Z7610 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5117 u36 36) u100 100),(R Z7768 u118 118),(R u76 Z184 76)⟩,⟨Z1083,Z6104,Z1083,Z1083⟩,⟨Z2143,Z6580,Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z7220,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z5312,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1301 26),Z6218,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2342,Z6731,Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z7351 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,(R (R Z5662 u32 32) u96 96),Z694,Z694⟩,⟨Z1520,(R Z6338 u116 116),Z1520,Z1520⟩,⟨(R u49 Z2509 49),Z6847,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3521,(R Z7514 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z950,Z5849,Z950,Z950⟩,⟨Z2002,Z6460,Z2002,Z2002⟩,⟨Z2806,(R Z7116 u118 118),Z2806,Z2806⟩,⟨Z3773,Z7639,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,Z7677,(R u1 Z38 1)⟩,⟨Z978,Z5960,Z978,Z978⟩,⟨Z2038,Z6499,Z2038,Z2038⟩,⟨Z2878,(R Z7149 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u70 Z294 70),Z5177,(R (R Z7852 u116 116) u118 118),(R u70 Z294 70)⟩,⟨(R Z1176 u88 88),Z6139,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2176 108),(R Z6622 u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3116 108),Z7249,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5400,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1381,Z6248,Z1381,Z1381⟩,⟨(R u38 Z2363 38),(R Z6761 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3292 127),(R Z7407 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5742 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6372 u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2548 49),(R Z7050 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3620,(R Z7545 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4791,Z7708,(R u1 Z89 1)⟩,⟨Z1010,Z5986,Z1010,Z1010⟩,⟨(R Z2081 u100 100),Z6534,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2953 113),(R Z7172 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5258 u32 32) u36 36) u96 96) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1205,Z6168,Z1205,Z1205⟩,⟨(R u108 Z2224 108),Z6660,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3177,(R Z7276 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R (R Z5454 u32 32) u36 36) u96 96) u100 100),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1447,Z6272,Z1447,Z1447⟩,⟨Z2393,(R Z6795 u88 88),Z2393,Z2393⟩,⟨Z3352,(R Z7451 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5770 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6400 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2634 113),(R Z7084 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3680,Z7571,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4864 u36 36) u100 100),Z7741,(R Z162 u12 12)⟩,⟨Z1063,Z6015,Z1063,Z1063⟩,⟨Z2121,(R Z6562 u118 118),Z2121,Z2121⟩,⟨Z3003,(R Z7206 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z397,Z5285,Z397,Z397⟩,⟨(R u26 Z1289 26),Z6196,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2318,Z6698,Z2318,Z2318⟩,⟨(R Z3225 u118 118),(R (R Z7318 u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5603 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z6308,Z1496,Z1496⟩,⟨Z2454,(R Z6827 u118 118),Z2454,Z2454⟩,⟨Z3488,(R Z7501 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z906,Z5819,Z906,Z906⟩,⟨(R u38 Z1927 38),(R Z6438 u116 116),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2738 113),Z7103,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3742,(R Z7616 u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5141 u32 32) u96 96),(R Z7801 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1091,Z6110,Z1091,Z1091⟩,⟨Z2153,(R Z6590 u116 116),Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z7226,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5345,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1305 26),(R Z6223 u116 116),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2347,Z6736,Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7361,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u70 Z702 70),(R (R (R (R Z5709 u32 32) u36 36) u96 96) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1546,(R Z6344 u118 118),Z1546,Z1546⟩,⟨(R u49 Z2518 49),(R Z6867 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3538,(R (R Z7520 u88 88) u118 118),Z3538,Z3538⟩⟩,⟨⟨Z960,Z5858,Z960,Z960⟩,⟨Z2009,Z6467,Z2009,Z2009⟩,⟨(R u127 Z2834 127),Z7120,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3795,Z7644,Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35997 ok35997)
