import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s18608 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100061195714584) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 115455096930372) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047258149) (lf 111057654333508) (lf 7047258149) (lf 7047258149)) (lf 3457327)) (node (node (lf 5033517067) (lf 8855419025868775440412) (lf 5033517067) (lf 5033517067)) (node (lf 1499317) (lf 1098953083654275080) (lf 1499317) (lf 1499317)) (lf 1135039063399416036) (lf 3441009)) (node (node (lf 46731190509587) (lf 1135007169977434156) (lf 46731190509587) (lf 46731190509587)) (node (lf 7046995977) (lf 7748371182666264117268) (lf 7046995977) (lf 7046995977)) (lf 8121147447) (lf 136350381572136)) (node (node (lf 188431) (lf 8855365009061525962828) (lf 188431) (lf 188431)) (node (lf 8929206034056095482002) (lf 9002902910864219226148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023663) (lf 819734300642869264))) (node (node (node (lf 1597579) (lf 138546787287064) (lf 1597579) (lf 1597579)) (node (lf 1071952929991475342) (lf 630578719186059272) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 16040911015) (lf 3178813)) (node (node (lf 81000834017453136196747268) (lf 1135002771930857512) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 138001260044443) (lf 666609715228344332) (lf 138001260044443) (lf 138001260044443)) (lf 16040943791) (lf 3187075)) (node (node (lf 5838675991) (lf 138546787287084) (lf 5838675991) (lf 5838675991)) (node (lf 8634004080183119200394) (lf 801722102096216084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13872528070710259515496) (lf 837765199141748782)) (node (node (lf 1400995) (lf 963883575726997582) (lf 1400995) (lf 1400995)) (node (lf 1108003719927611542) (lf 945847186716393510) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244303) (lf 918813494458548240))) (node (node (node (lf 10000375941) (lf 783712100156801052) (lf 10000375941) (lf 10000375941)) (node (lf 8929061900174174208146) (lf 6272631650169745866760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7315742763) (lf 3293521)) (node (node (lf 5301985295) (lf 1080976068271767592) (lf 5301985295) (lf 5301985295)) (node (lf 11658617006051033448476) (lf 747674510937079820) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 7718199347) (lf 734172510832263184)) (node (node (lf 3959660571) (lf 981880382318870574) (lf 3959660571) (lf 3959660571)) (node (lf 130305886871693) (lf 1098959680724041748) (lf 130305886871693) (lf 130305886871693)) (lf 16980598971) (lf 131948912214051)) (node (node (lf 56628540137479) (lf 9150566962934502342742) (lf 56628540137479) (lf 56628540137479)) (node (lf 1794253) (lf 909820588183814186) (lf 1794253) (lf 1794253)) (lf 3440925) (lf 9150566924451595370512))) (node (node (node (lf 1122313) (lf 9150395794262824747036) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 8707628889501600137224) (lf 99517816152213) (lf 99517816152213)) (lf 68727060930637) (lf 3318163)) (node (node (lf 9731940489) (lf 1135043453861691432) (lf 9731940489) (lf 9731940489)) (node (lf 1630279) (lf 909804095509397516) (lf 1630279) (lf 1630279)) (lf 112434528969722038816768052) (lf 89620667007004)) (node (node (lf 10477894764999764770828) (lf 1135006070466052148) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 925775) (lf 9002776810074652622884) (lf 925775) (lf 925775)) (lf 14020102025498824900668) (lf 702640709391581200)) (node (node (lf 32438613270539) (lf 1062926485121916940) (lf 32438613270539) (lf 32438613270539)) (node (lf 1990885) (lf 9002956961756329164850) (lf 1990885) (lf 1990885)) (lf 3424553) (lf 138546786926616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927853678659469336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 134148203995204) (lf 1433647) (lf 1433647)) (node (lf 7852564549) (lf 1062964968028782660) (lf 7852564549) (lf 7852564549)) (lf 3277107)) (node (node (lf 13624254603) (lf 100059182366760) (lf 13624254603) (lf 13624254603)) (node (lf 16644489396) (lf 909801898499457032) (lf 16644489396) (lf 16644489396)) (lf 1135039063399366860) (lf 3178869)) (node (node (lf 46732801187861) (lf 927853678659469356) (lf 46732801187861) (lf 46732801187861)) (node (lf 50032947060747) (lf 747678906030800916) (lf 50032947060747) (lf 50032947060747)) (lf 16712130791) (lf 100066497314860)) (node (node (lf 1269903) (lf 981896874993287244) (lf 1269903) (lf 1269903)) (node (lf 64327135043605) (lf 1062939679261524004) (lf 64327135043605) (lf 64327135043605)) (lf 8658034801) (lf 79170474704912))) (node (node (node (lf 872488965) (lf 1117012562409111576) (lf 872488965) (lf 872488965)) (node (lf 16107552912) (lf 630578721601978376) (lf 16107552912) (lf 16107552912)) (lf 66528037642343) (lf 3178821)) (node (node (lf 112709673787525) (lf 1080962874132037672) (lf 112709673787525) (lf 112709673787525)) (node (lf 137451504222362) (lf 8707529812508821061644) (lf 137451504222362) (lf 137451504222362)) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 12282159239) (lf 1117024657037197356) (lf 12282159239) (lf 12282159239)) (node (lf 5167996997) (lf 801722104512135188) (lf 5167996997) (lf 5167996997)) (lf 1693423836756607080) (lf 1135002774548742190)) (node (node (lf 24741763391493) (lf 8043744299713359953998) (lf 24741763391493) (lf 24741763391493)) (node (lf 12765696389844703002698) (lf 891803992664358950) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3490065) (lf 9298077826646756917264))) (node (node (node (lf 2617319431) (lf 927827290380140572) (lf 2617319431) (lf 2617319431)) (node (lf 33538661834773) (lf 738665112659066888) (lf 33538661834773) (lf 33538661834773)) (lf 15906726091) (lf 3342675)) (node (node (lf 11745239183) (lf 981897974504865832) (lf 11745239183) (lf 11745239183)) (node (lf 516155) (lf 7748398199865981878284) (lf 516155) (lf 516155)) (lf 16443662515) (lf 918823943845543952)) (node (node (lf 10537361547) (lf 9150666020136072118318) (lf 10537361547) (lf 10537361547)) (node (lf 5302214727) (lf 8707773011286746021908) (lf 5302214727) (lf 5302214727)) (lf 16846250171) (lf 1135039058432458864)) (node (node (lf 1035923583015338118) (lf 9298239996915272777818) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 2072781) (lf 891806191687614506) (lf 2072781) (lf 2072781)) (lf 3359007) (lf 927827290380009496))) (node (node (node (lf 2751668233) (lf 918820091528314908) (lf 2751668233) (lf 2751668233)) (node (lf 1098977826827436180) (lf 8707664918298619166728) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 110016824881924623630630988) (lf 3228003)) (node (node (lf 5570207763) (lf 1080959575597105196) (lf 5570207763) (lf 5570207763)) (node (lf 963883583311200390) (lf 1098955282677530636) (lf 963883583311200390) (lf 963883583311200390)) (lf 139104933028069) (lf 819744752848519196)) (node (node (lf 10478020867438799912972) (lf 9298239976024551850036) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7583932433) (lf 801730900605157412) (lf 7583932433) (lf 7583932433)) (lf 139105000128748) (lf 702640712344371216)) (node (node (lf 837765199679471754) (lf 81370840555540) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1990887) (lf 6979878972) (lf 1990887) (lf 1990887)) (lf 3244331) (lf 113254932512792)))) (node (node (node (node (lf 1335429) (lf 1080976068271767576) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 115455701016658) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906676901) (lf 909835983359918150) (lf 15906676901) (lf 15906676901)) (lf 3424567)) (node (node (lf 13624369291) (lf 5637505064) (lf 13624369291) (lf 13624369291)) (node (lf 67624059232307) (lf 9002956938666584981512) (lf 67624059232307) (lf 67624059232307)) (lf 7584211023) (lf 3252619)) (node (node (lf 810733704834072708) (lf 1135019264605519916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99740291233317385788735498) (lf 9002758786880050085908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781975) (lf 119857706909740)) (node (node (lf 2214830097) (lf 8043744298613848326220) (lf 2214830097) (lf 2214830097)) (node (lf 12617996332616565440534) (lf 765703203097755686) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3293443) (lf 783705505637187600))) (node (node (node (lf 2483134469) (lf 819740897712603164) (lf 2483134469) (lf 2483134469)) (node (lf 63225878470707) (lf 6567707497755597504520) (lf 63225878470707) (lf 63225878470707)) (lf 8121098345) (lf 3342661)) (node (node (lf 918820095555379338) (lf 1080963973643681832) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 68723570860085) (lf 738667308729532428) (lf 68723570860085) (lf 68723570860085)) (lf 7584194665) (lf 3539325)) (node (node (lf 13745439023113) (lf 9150395804158429397038) (lf 13745439023113) (lf 13745439023113)) (node (lf 42336231399437) (lf 81370840268820) (lf 42336231399437) (lf 42336231399437)) (lf 2040053) (lf 981884785264377910)) (node (node (lf 98967120789636) (lf 9298140911126400680014) (lf 98967120789636) (lf 98967120789636)) (node (lf 16846119123) (lf 1062940778773151782) (lf 16846119123) (lf 16846119123)) (lf 3375385) (lf 981863889644453904))) (node (node (node (lf 11208302727) (lf 1080949679992438812) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412501) (lf 747672308961034248) (lf 64324987412501) (lf 64324987412501)) (lf 16846250187) (lf 3359063)) (node (node (lf 13892968591) (lf 131948912214056) (lf 13892968591) (lf 13892968591)) (node (lf 581699) (lf 801717703512834060) (lf 581699) (lf 581699)) (lf 16846315699) (lf 89620666875928)) (node (node (lf 14698111123) (lf 7896125296833490157620) (lf 14698111123) (lf 14698111123)) (node (lf 131405532684431) (lf 6272640672762163413028) (lf 131405532684431) (lf 131405532684431)) (lf 68727732084845) (lf 810727101253746704)) (node (node (lf 57727112241161) (lf 74773166522376) (lf 57727112241161) (lf 57727112241161)) (node (lf 778331) (lf 97863514685490) (lf 778331) (lf 778331)) (lf 3227941) (lf 98959536488472))) (node (node (node (lf 9195012228) (lf 9298077833243826683932) (lf 9195012228) (lf 9195012228)) (node (lf 11437512784544503578646) (lf 74773770502152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 110016824868412175078228012) (lf 3178861)) (node (node (lf 12013707411) (lf 98961684070444) (lf 12013707411) (lf 12013707411)) (node (lf 581701) (lf 9002920912068589207564) (lf 581701) (lf 581701)) (lf 1135043461982863540) (lf 1134996726765027356)) (node (node (lf 86321998758028) (lf 9298077847537477845046) (lf 86321998758028) (lf 86321998758028)) (node (lf 102158438020456222141603906) (lf 1098968476816998436) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1056863) (lf 810727101253877776)) (node (node (lf 33538124898341) (lf 93464864260138) (lf 33538124898341) (lf 33538124898341)) (node (lf 1925315) (lf 1062960569982206012) (lf 1925315) (lf 1925315)) (lf 3375405) (lf 918829986595848216)))) (node (node (node (node (lf 1335431) (lf 981897974504865816) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 6051162634893771505672) (lf 11745419407) (lf 11745419407)) (node (lf 7047274535) (lf 1098993765584797778) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 42333143965709) (lf 138546786959400) (lf 42333143965709) (lf 42333143965709)) (node (lf 94905178124558541550600218) (lf 6124985642184786214924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175194343) (lf 3449251)) (node (node (lf 810733704834072708) (lf 1117005965339246636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 129207314800843) (lf 7453250299084138692628) (lf 129207314800843) (lf 129207314800843)) (lf 2039929) (lf 138549404860460)) (node (node (lf 352291) (lf 9150566957436944203852) (lf 352291) (lf 352291)) (node (lf 16577650899) (lf 91266444918822) (lf 16577650899) (lf 16577650899)) (lf 3244301) (lf 9150395787665754980368))) (node (node (node (lf 4630814725) (lf 981870486713860124) (lf 4630814725) (lf 4630814725)) (node (lf 133603213615283) (lf 666607518621007880) (lf 133603213615283) (lf 133603213615283)) (lf 1925227) (lf 3293515)) (node (node (lf 3154239499) (lf 927853678659469352) (lf 3154239499) (lf 3154239499)) (node (lf 33538661785629) (lf 9002749775282748817420) (lf 33538661785629) (lf 33538661785629)) (lf 16175186156) (lf 3441023)) (node (node (lf 1261021641035644936) (lf 918829987132964910) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7315496973) (lf 909808493555908628) (lf 7315496973) (lf 7315496973)) (lf 8255135803) (lf 918836589504331834)) (node (node (lf 1368103) (lf 1117012562409111636) (lf 1368103) (lf 1368103)) (node (lf 16846119067) (lf 93465468174378) (lf 16846119067) (lf 16846119067)) (lf 3490073) (lf 8043744265628499492880))) (node (node (node (lf 11208417415) (lf 783712102706954268) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 765686707470549000) (lf 64324987297813) (lf 64324987297813)) (lf 68727060930667) (lf 3391835)) (node (node (lf 1140957193) (lf 1117012562409111592) (lf 1140957193) (lf 1140957193)) (node (lf 1663171) (lf 76972793757708) (lf 1663171) (lf 1663171)) (lf 68727597867061) (lf 102265520603160)) (node (node (lf 1286173) (lf 927840484922605620) (lf 1286173) (lf 1286173)) (node (lf 130855776862350) (lf 765702101170208804) (lf 130855776862350) (lf 130855776862350)) (lf 14020102025499227619436) (lf 981863889643962384)) (node (node (lf 1333122667058085896) (lf 74773770788872) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 942187) (lf 1062947375842623538) (lf 942187) (lf 942187)) (lf 3211559) (lf 5637472280))) (node (node (node (lf 1006739467) (lf 1080949679992766492) (lf 1006739467) (lf 1006739467)) (node (lf 16577388723) (lf 909801896486141960) (lf 16577388723) (lf 16577388723)) (lf 139104396091621) (lf 3342701)) (node (node (lf 12013756563) (lf 918834384642424876) (lf 12013756563) (lf 12013756563)) (node (lf 581641) (lf 9003074034455920082956) (lf 581641) (lf 581641)) (lf 2023543) (lf 100066497314856)) (node (node (lf 778273) (lf 7896125300132025040954) (lf 778273) (lf 778273)) (node (lf 1089990970954113218) (lf 90166933356580) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 909407) (lf 1080943082922639376)) (node (node (lf 59927477723179) (lf 6375899196) (lf 59927477723179) (lf 59927477723179)) (node (lf 1876069) (lf 909835981346619460) (lf 1876069) (lf 1876069)) (lf 3522861) (lf 98961684070424))))) (node (node (node (node (node (lf 155653) (lf 1080963973643681816) (lf 155653) (lf 155653)) (node (lf 59927477723149) (lf 6979878975) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852630117) (lf 1062960569982206020) (lf 7852630117) (lf 7852630117)) (lf 3522863)) (node (node (lf 9597722763) (lf 9150566931048665137180) (lf 9597722763) (lf 9597722763)) (node (lf 16711606453) (lf 891787499989942280) (lf 16711606453) (lf 16711606453)) (lf 1080994218402152652) (lf 3457393)) (node (node (lf 29139004497941) (lf 918836583665713196) (lf 29139004497941) (lf 29139004497941)) (node (lf 860169) (lf 738671709728833556) (lf 860169) (lf 860169)) (lf 7986798647) (lf 138549404860456)) (node (node (lf 778263) (lf 9150512914241415659596) (lf 778263) (lf 778263)) (node (lf 64327135158341) (lf 8707773020082839044132) (lf 64327135158341) (lf 64327135158341)) (lf 16779231470) (lf 837748699420786704))) (node (node (node (lf 1335443) (lf 981902372551442456) (lf 1335443) (lf 1335443)) (node (lf 1433745) (lf 7305541231908302716936) (lf 1433745) (lf 1433745)) (lf 16577781959) (lf 3277117)) (node (node (lf 81000834017453136398098436) (lf 918833285130780712) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 102816283967642) (lf 7453151215494289850380) (lf 102816283967642) (lf 102816283967642)) (lf 16040911055) (lf 3219847)) (node (node (lf 5838921751) (lf 1080981565829988396) (lf 5838921751) (lf 5838921751)) (node (lf 8634058123378647646346) (lf 7305712375291212873748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1693423836756623476) (lf 95668451049518)) (node (node (lf 1466531) (lf 981897974504915022) (lf 1466531) (lf 1466531)) (node (lf 2040023) (lf 91266444984358) (lf 2040023) (lf 2040023)) (lf 3408145) (lf 8043699229632225706000))) (node (node (node (lf 11074117765) (lf 810733698323677212) (lf 11074117765) (lf 11074117765)) (node (lf 8929061901273685835922) (lf 738665109706276872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7181262891) (lf 3162451)) (node (node (lf 81605370723237347941498886) (lf 1117004865827602472) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11658900734477227950124) (lf 765688906493804556) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 16577896691) (lf 89619861700624)) (node (node (lf 6107144219) (lf 1080959575597416494) (lf 6107144219) (lf 6107144219)) (node (lf 15906480269) (lf 891794097059708948) (lf 15906480269) (lf 15906480269)) (lf 16846315739) (lf 131948912214083)) (node (node (lf 88859811084653856798556166) (lf 9298140915524447191126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2072795) (lf 945849385739649066) (lf 2072795) (lf 2072795)) (lf 3473693) (lf 85764591550488))) (node (node (node (lf 22541666230281) (lf 7527091322972686172188) (lf 22541666230281) (lf 22541666230281)) (node (lf 12148056213) (lf 9002776794681489833992) (lf 12148056213) (lf 12148056213)) (lf 68727060930605) (lf 3514795)) (node (node (lf 79724123619464) (lf 918829986595848236) (lf 79724123619464) (lf 79724123619464)) (node (lf 127008023109831) (lf 945832893065232396) (lf 127008023109831) (lf 127008023109831)) (lf 112434676543674628493180980) (lf 85766403620892)) (node (node (lf 10478020867438799962132) (lf 8043744285419708792884) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 647185) (lf 801730897652367396) (lf 647185) (lf 647185)) (lf 16980599029) (lf 702640709660016656)) (node (node (lf 58827831877675) (lf 81368424374292) (lf 58827831877675) (lf 58827831877675)) (node (lf 1876163) (lf 1098976173398753330) (lf 1876163) (lf 1876163)) (lf 3457321) (lf 98959536521240)))) (node (node (node (node (lf 1106053) (lf 112155823800344) (lf 1106053) (lf 1106053)) (node (lf 11142112669538808283150) (lf 108858631249990) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852564517) (lf 129749620686916) (lf 7852564517) (lf 7852564517)) (lf 3309875)) (node (node (lf 11476787339) (lf 102258474057768) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 8707773004689676255240) (lf 1531963) (lf 1531963)) (lf 1957999) (lf 3228021)) (node (node (lf 83417800140907063963435012) (lf 112155823800364) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99740291233317385855918146) (lf 747678906567671828) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16712130775) (lf 102265520603180)) (node (node (lf 1237135) (lf 1080976068271833164) (lf 1237135) (lf 1237135)) (node (lf 1531270608053633044) (lf 1098968476817358884) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162371) (lf 1080943082922672144))) (node (node (node (lf 1409359877) (lf 85764860084252) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 8707493781512778776584) (lf 1466419) (lf 1466419)) (lf 62129454243881) (lf 3227973)) (node (node (lf 702640716170477700) (lf 1116991671687872552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1126002723126591642) (lf 9002677717688710758412) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1974385) (lf 3441021)) (node (node (lf 14429642887) (lf 1135039055815114796) (lf 14429642887) (lf 14429642887)) (node (lf 7315497035) (lf 9002812830075578630164) (lf 7315497035) (lf 7315497035)) (lf 16712130805) (lf 837768497676632116)) (node (node (lf 55528357437477) (lf 9150548944137946316878) (lf 55528357437477) (lf 55528357437477)) (node (lf 12765696389844703002650) (lf 7748542329347709157414) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178773) (lf 927820693713305616))) (node (node (node (lf 4764803079) (lf 85767544471580) (lf 4764803079) (lf 4764803079)) (node (lf 64325524299827) (lf 8707601867903835865096) (lf 64325524299827) (lf 64325524299827)) (lf 15906726059) (lf 3391829)) (node (node (lf 13892722831) (lf 1080977167783411752) (lf 13892722831) (lf 13892722831)) (node (lf 516151) (lf 765688909446594572) (lf 516151) (lf 516151)) (lf 16577880275) (lf 89619862028304)) (node (node (lf 12550643867) (lf 7527109350565335220276) (lf 12550643867) (lf 12550643867)) (node (lf 131405532717255) (lf 945837292588253204) (lf 131405532717255) (lf 131405532717255)) (lf 16846119099) (lf 702640708586242064)) (node (node (lf 1035927981061849222) (lf 9298276025712291807322) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679517) (lf 945849387216158762) (lf 1679517) (lf 1679517)) (lf 3440927) (lf 85767544340504))) (node (node (node (lf 79174032212100) (lf 7896125283639350624284) (lf 79174032212100) (lf 79174032212100)) (node (lf 1499191) (lf 74771354583048) (lf 1499191) (lf 1499191)) (lf 110016824881924623630630956) (lf 3260771)) (node (node (lf 5570453523) (lf 837768490630152236) (lf 5570453523) (lf 5570453523)) (node (lf 1035941177349128326) (lf 891789699013197836) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139104664461493) (lf 837759151358033948)) (node (node (lf 10537361557) (lf 9298276004821570879540) (lf 10537361557) (lf 10537361557)) (node (lf 925713) (lf 90164517371940) (lf 925713) (lf 925713)) (lf 1056891) (lf 7895909104260166680592)) (node (node (lf 1053944579064422562) (lf 1062930883168428052) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1892547) (lf 129749620391996) (lf 1892547) (lf 1892547)) (lf 3260715) (lf 5637505048)))) (node (node (node (node (lf 1597573) (lf 1117004865827602456) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 129749620686943) (lf 11745452199) (lf 11745452199)) (node (lf 16443547813) (lf 1098987168515031110) (lf 16443547813) (lf 16443547813)) (lf 3473719)) (node (node (lf 13624500363) (lf 117653515894824) (lf 13624500363) (lf 13624500363)) (node (lf 32439015923739) (lf 1062924286098735112) (lf 32439015923739) (lf 32439015923739)) (lf 7584210991) (lf 3375481)) (node (node (lf 85771907383428) (lf 113255335444524) (lf 85771907383428) (lf 85771907383428)) (node (lf 120410416455883) (lf 6567806583544469602324) (lf 120410416455883) (lf 120410416455883)) (lf 16577781943) (lf 131952334995500)) (node (node (lf 2214797329) (lf 9150548943038434689100) (lf 2214797329) (lf 2214797329)) (node (lf 12618104422856248672278) (lf 8707628905994274553894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3318163) (lf 7527082309176361648144))) (node (node (node (lf 4630618117) (lf 918820090991149084) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 666607515668217864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 66528037642281) (lf 3162443)) (node (node (lf 918820095354028164) (lf 1135007169977434152) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33539064438813) (lf 738667309266403340) (lf 33539064438813) (lf 33539064438813)) (lf 8657969261) (lf 3359103)) (node (node (lf 18143619751945) (lf 819750795330633774) (lf 18143619751945) (lf 18143619751945)) (node (lf 59928551710733) (lf 1062930883168141332) (lf 59928551710733) (lf 59928551710733)) (lf 2056315) (lf 1080963977066709046)) (node (node (lf 125356406513826) (lf 981902372551442516) (lf 125356406513826) (lf 125356406513826)) (node (lf 14698569883) (lf 801734196187250730) (lf 14698569883) (lf 14698569883)) (lf 3408153) (lf 1080943082922999824))) (node (node (node (lf 13355786375) (lf 1116978477548273692) (lf 13355786375) (lf 13355786375)) (node (lf 33538661720085) (lf 747672309497905160) (lf 33538661720085) (lf 33538661720085)) (lf 16846250155) (lf 3408215)) (node (node (lf 1187857) (lf 136347495596072) (lf 1187857) (lf 1187857)) (node (lf 614467) (lf 801717704049704972) (lf 614467) (lf 614467)) (lf 16309182643) (lf 10939105304)) (node (node (lf 12550627467) (lf 8855355988668131672116) (lf 12550627467) (lf 12550627467)) (node (lf 130855776895174) (lf 747687702123823140) (lf 130855776895174) (lf 130855776895174)) (lf 70926889558125) (lf 918813493921251344)) (node (node (lf 57727112224777) (lf 74773166587912) (lf 57727112224777) (lf 57727112224777)) (node (lf 778327) (lf 1062947375842558002) (lf 778327) (lf 778327)) (lf 3260709) (lf 102258474024984))) (node (node (node (lf 9664798854) (lf 7896134290838605381660) (lf 9664798854) (lf 9664798854)) (node (lf 11437512784544503480342) (lf 1062924286098374664) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 110016824881924623227781164) (lf 3244397)) (node (node (lf 14161191059) (lf 1080962874132037676) (lf 14161191059) (lf 14161191059)) (node (lf 7047012421) (lf 945832894541742092) (lf 7047012421) (lf 7047012421)) (lf 1117027414004498612) (lf 10939105320)) (node (node (lf 270363) (lf 1080963973643927606) (lf 270363) (lf 270363)) (node (lf 102158438002440724053245970) (lf 891802890871013412) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1007711) (lf 918813493921382416)) (node (node (lf 24741897609229) (lf 93465468461098) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925283) (lf 129749620686908) (lf 1925283) (lf 1925283)) (lf 3391789) (lf 95663149137944)))) (node (node (node (node (lf 1597575) (lf 119852807913496) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 6124949611188743929864) (lf 16040452263) (lf 16040452263)) (node (lf 7449927719) (lf 1099008059235991656) (lf 7449927719) (lf 7449927719)) (lf 3391803)) (node (node (lf 42334217707533) (lf 810743593928343592) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816351084699) (lf 6272559594774731063308) (lf 102816351084699) (lf 102816351084699)) (lf 16175194319) (lf 3473785)) (node (node (lf 98966516703364) (lf 1135020364117164076) (lf 98966516703364) (lf 98966516703364)) (node (lf 120410416439435) (lf 7748398204264028389396) (lf 120410416439435) (lf 120410416439435)) (lf 66528440393833) (lf 138546787147820)) (node (node (lf 417827) (lf 9150666036628746534988) (lf 417827) (lf 417827)) (node (lf 14430134423) (lf 1062940778772791334) (lf 14430134423) (lf 14430134423)) (lf 3260685) (lf 9297969740255699828752))) (node (node (node (lf 9463472261) (lf 1080949679992406044) (lf 9463472261) (lf 9463472261)) (node (lf 6863008549520194945170) (lf 8707529810309797806088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7449976939) (lf 3178833)) (node (node (lf 5301723147) (lf 112155823800360) (lf 5301723147) (lf 5301723147)) (node (lf 68723570810925) (lf 6272640659568023879692) (lf 68723570810925) (lf 68723570810925)) (lf 1990771) (lf 3506559)) (node (node (lf 1261025489527685128) (lf 9298077843139431333934) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 59928551661581) (lf 945837291111743508) (lf 59928551661581) (lf 59928551661581)) (lf 16980599027) (lf 1080966176089964602)) (node (node (lf 30239724216359) (lf 1117024657037197396) (lf 30239724216359) (lf 30239724216359)) (node (lf 138003407855771) (lf 1062942977796046890) (lf 138003407855771) (lf 138003407855771)) (lf 3522841) (lf 9150548910053085855760))) (node (node (node (lf 13355901063) (lf 7527082315773431414812) (lf 13355901063) (lf 13355901063)) (node (lf 12148170917) (lf 765686708007419912) (lf 12148170917) (lf 12148170917)) (lf 62129722712141) (lf 3440987)) (node (node (lf 10035172900632860393480) (lf 1135026961187029032) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1728707) (lf 1062926485121630220) (lf 1728707) (lf 1728707)) (lf 66528305913909) (lf 136350381572120)) (node (node (lf 15944730714125) (lf 9150512901047276126260) (lf 15944730714125) (lf 15944730714125)) (node (lf 647245) (lf 7748398213060121411620) (lf 647245) (lf 647245)) (lf 14020102025499227619388) (lf 1080943082922508304)) (node (node (lf 1333122667058069512) (lf 76970377863180) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 106994141370981130044981282) (lf 1098976173398458418) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260711) (lf 119852807553048))) (node (node (node (lf 2885787659) (lf 1134992876326518812) (lf 2885787659) (lf 2885787659)) (node (lf 12282290327) (lf 945830694041976840) (lf 12282290327) (lf 12282290327)) (lf 132507057823949) (lf 3285391)) (node (node (lf 14161240211) (lf 927841584031383596) (lf 14161240211) (lf 14161240211)) (node (lf 7047012361) (lf 738671706776043540) (lf 7047012361) (lf 7047012361)) (lf 8121147507) (lf 102265520603176)) (node (node (lf 221207) (lf 9150503897146556252218) (lf 221207) (lf 221207)) (node (lf 981902380672499858) (lf 1062939679261229092) (lf 981902380672499858) (lf 981902380672499858)) (lf 115457138689183988937637950) (lf 1116971880478474256)) (node (node (lf 59926403964941) (lf 129749620613180) (lf 59926403964941) (lf 59926403964941)) (node (lf 7315726437) (lf 108858631045188) (lf 7315726437) (lf 7315726437)) (lf 3359023) (lf 1080962874132037656))))) (node (node (node (node (node (lf 155659) (lf 918836583665713176) (lf 155659) (lf 155659)) (node (lf 11068532865973856059428) (lf 6980100164) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7315693637) (lf 1098989367538040900) (lf 7315693637) (lf 7315693637)) (lf 3162419)) (node (node (lf 10403029131) (lf 9298239962830412316700) (lf 10403029131) (lf 10403029131)) (node (lf 2039991) (lf 9002902895471056437256) (lf 2039991) (lf 2039991)) (lf 1135039063399416012) (lf 3482023)) (node (node (lf 46731190542357) (lf 1080966172666970156) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663051) (lf 9002749779680795328532) (lf 1663051) (lf 1663051)) (lf 7986667575) (lf 95668450738220)) (node (node (lf 86441664369572614215221262) (lf 9298086866831360507980) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 46734814781461) (lf 945846088681275428) (lf 46734814781461) (lf 46734814781461)) (lf 8658067577) (lf 918813493921415184))) (node (node (node (lf 7158066364012550996100) (lf 1080981565829988376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974447) (lf 7453115184498247565320) (lf 1974447) (lf 1974447)) (lf 16577781927) (lf 3350935)) (node (node (lf 86321394720907) (lf 927840484519739432) (lf 86321394720907) (lf 86321394720907)) (node (lf 137451504287914) (lf 7748299120674179547148) (lf 137451504287914) (lf 137451504287914)) (lf 16040911023) (lf 3375485)) (node (node (lf 12282159251) (lf 1080983764853276716) (lf 12282159251) (lf 12282159251)) (node (lf 8634058124478159274122) (lf 7453286327881157722132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1693419988264583272) (lf 1080959579020197934)) (node (node (lf 1351717) (lf 1080977167783460942) (lf 1351717) (lf 1351717)) (node (lf 2031830) (lf 1062940778772856870) (lf 2031830) (lf 2031830)) (lf 3440913) (lf 8855355968876922372112))) (node (node (node (lf 11074183301) (lf 819740897712635932) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 738665110243147784) (lf 1482805) (lf 1482805)) (lf 16040960235) (lf 3227987)) (node (node (lf 9731956875) (lf 1135019264605519912) (lf 9731956875) (lf 9731956875)) (node (lf 95509714816837451367415836) (lf 765688907030675468) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16846332147) (lf 783715955024183312)) (node (node (lf 6107389979) (lf 1116988373153251374) (lf 6107389979) (lf 6107389979)) (node (lf 129756131049612) (lf 9002902902068126203924) (lf 129756131049612) (lf 129756131049612)) (lf 16846315707) (lf 1080983768276009050)) (node (node (lf 819750800901554310) (lf 9298239994716249522262) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1794205) (lf 93465468239914) (lf 1794205) (lf 1794205)) (lf 3490077) (lf 85764859985944))) (node (node (node (lf 1677860873) (lf 7527109337371195686940) (lf 1677860873) (lf 1677860873)) (node (lf 16443154597) (lf 801715505026449416) (lf 16443154597) (lf 16443154597)) (lf 62129722466349) (lf 3162467)) (node (node (lf 1204243) (lf 927837185984806956) (lf 1204243) (lf 1204243)) (node (lf 118211393151111) (lf 76972793823244) (lf 118211393151111) (lf 118211393151111)) (lf 139104933028083) (lf 783715955829489692)) (node (node (lf 10478020867438799962124) (lf 9150566944242804670516) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 925773) (lf 801730898189238308) (lf 925773) (lf 925773)) (lf 16980599021) (lf 6641530507245635469328)) (node (node (lf 90068884478223274941366282) (lf 81370236354580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1876131) (lf 108856349327420) (lf 1876131) (lf 1876131)) (lf 3522857) (lf 100059182366744)))) (node (node (node (node (lf 1138821) (lf 963882476215304216) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852390) (lf 111057654505546) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6778560549) (lf 134148204068932) (lf 6778560549) (lf 6778560549)) (lf 3326259)) (node (node (lf 13624270987) (lf 112155286667304) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 9002920909869565952008) (lf 33539064487979) (lf 33539064487979)) (lf 7584211051) (lf 3277173)) (node (node (lf 83418980840614172431630340) (lf 1080976068271767596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99739700883462732043010058) (lf 7748380189865518874644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712130743) (lf 112161125400620)) (node (node (lf 10335993998) (lf 1117004865827668044) (lf 10335993998) (lf 10335993998)) (node (lf 1531287650685304852) (lf 765703200144965670) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3195139) (lf 1116971880478507024))) (node (node (node (lf 4630585349) (lf 783712100156768284) (lf 4630585349) (lf 4630585349)) (node (lf 32439284441139) (lf 9002641686692668473352) (lf 32439284441139) (lf 32439284441139)) (lf 8121032807) (lf 3260741)) (node (node (lf 7526974222789667537028) (lf 1135006070465789992) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33539064504365) (lf 6125057699778824273932) (lf 33539064504365) (lf 33539064504365)) (lf 7584211053) (lf 3473789)) (node (node (lf 14429905047) (lf 1135043453861691436) (lf 14429905047) (lf 14429905047)) (node (lf 5167996941) (lf 81368424349716) (lf 5167996941) (lf 5167996941)) (lf 16712130805) (lf 1135006073083625524)) (node (node (lf 88255274414891845003001860) (lf 9298122896727891165262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12765696389844702937114) (lf 945847188192903206) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293461) (lf 8855364976076177129488))) (node (node (node (lf 9597689991) (lf 963856087935975452) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 6272640657369000624136) (lf 29140480991253) (lf 29140480991253)) (lf 16040943819) (lf 3424597)) (node (node (lf 13892706443) (lf 1135020364117164072) (lf 13892706443) (lf 13892706443)) (node (lf 516143) (lf 8707628891700623392780) (lf 516143) (lf 516143)) (lf 16577880243) (lf 1080943082922860560)) (node (node (lf 14698127515) (lf 7600977391653600460852) (lf 14698127515) (lf 14698127515)) (node (lf 113813078204559) (lf 1062930883168501780) (lf 113813078204559) (lf 113813078204559)) (lf 9298289549712696230074) (lf 79167521751056)) (node (node (lf 22542605918217) (lf 747672311309844488) (lf 22542605918217) (lf 22542605918217)) (node (lf 2072733) (lf 1062942977796407338) (lf 2072733) (lf 2072733)) (lf 3490079) (lf 1080949679992307736))) (node (node (node (lf 79174032212100) (lf 8855355975473992138780) (lf 79174032212100) (lf 79174032212100)) (node (lf 65424633258023) (lf 891787497708158984) (lf 65424633258023) (lf 65424633258023)) (lf 110016382146554406048989228) (lf 3309923)) (node (node (lf 10134659219) (lf 918833285130780716) (lf 10134659219) (lf 10134659219)) (node (lf 1035945575395639430) (lf 909804097522712588) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135043461982863588) (lf 918823944650850332)) (node (node (lf 10537361549) (lf 7527109351664846848054) (lf 10537361549) (lf 10537361549)) (node (lf 1513271052682756112) (lf 90166933291044) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 1056887) (lf 9150287701274697891856)) (node (node (lf 1053937981793255562) (lf 90166329376804) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1892515) (lf 108858631045180) (lf 1892515) (lf 1892515)) (lf 3309867) (lf 131948911886360)))) (node (node (node (node (lf 1138823) (lf 1135019264605519896) (lf 1138823) (lf 1138823)) (node (lf 11745452175) (lf 134148204068959) (lf 11745452175) (lf 11745452175)) (node (lf 7986815079) (lf 9003074068540780544074) (lf 7986815079) (lf 7986815079)) (lf 3506487)) (node (node (lf 1155085) (lf 131948911886376) (lf 1155085) (lf 1155085)) (node (lf 67623924949035) (lf 1098953083654569992) (lf 67623924949035) (lf 67623924949035)) (lf 7449731119) (lf 3408249)) (node (node (lf 98966516703378) (lf 981897974504865836) (lf 98966516703378) (lf 98966516703378)) (node (lf 129206509478091) (lf 765693304540315668) (lf 129206509478091) (lf 129206509478091)) (lf 16577650871) (lf 136350381572140)) (node (node (lf 303139) (lf 9298122895628379537484) (lf 303139) (lf 303139)) (node (lf 12618104422856248573974) (lf 801731997163995174) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3350935) (lf 810727103401459728))) (node (node (node (lf 2483200005) (lf 927827290380107804) (lf 2483200005) (lf 2483200005)) (node (lf 92487031319405306755432466) (lf 666607516205088776) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7584161833) (lf 3195211)) (node (node (lf 918820095555379332) (lf 918836583665713192) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 68723570860077) (lf 7748371178268217606156) (lf 68723570860077) (lf 68723570860077)) (lf 13577380161132323242088) (lf 3383707)) (node (node (lf 10330320810210796666888) (lf 7527109347266800336942) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7315497029) (lf 1098959680723976212) (lf 7315497029) (lf 7315497029)) (lf 8389615707) (lf 1116992774085738550)) (node (node (lf 125355399856260) (lf 1080981565829988436) (lf 125355399856260) (lf 125355399856260)) (node (lf 16846119115) (lf 8707664936990316838954) (lf 16846119115) (lf 16846119115)) (lf 3424537) (lf 1116971880478834704))) (node (node (node (lf 11208351879) (lf 1134992876326191132) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299813) (lf 747672311913824264) (lf 64325524299813) (lf 64325524299813)) (lf 15772246187) (lf 3490135)) (node (node (lf 1140973581) (lf 138546787287080) (lf 1140973581) (lf 1140973581)) (node (lf 680003) (lf 8707664920497642422284) (lf 680003) (lf 680003)) (lf 2007157) (lf 13086588952)) (node (node (lf 14698373275) (lf 9150503893848021368884) (lf 14698373275) (lf 14698373275)) (node (lf 113813011087502) (lf 8707610890496253411364) (lf 113813011087502) (lf 113813011087502)) (lf 70926889558077) (lf 79170474541072)) (node (node (lf 1333088032240467976) (lf 891787499385962504) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 778319) (lf 1098976173398392882) (lf 778319) (lf 778319)) (lf 3309861) (lf 112155286634520))) (node (node (node (lf 9664798852) (lf 8855364982673246896156) (lf 9664798852) (lf 9664798852)) (node (lf 12282388647) (lf 1098953083654209544) (lf 12282388647) (lf 12282388647)) (lf 139104396091627) (lf 3260781)) (node (node (lf 12013723795) (lf 1116991671687872556) (lf 12013723795) (lf 12013723795)) (node (lf 4765294601) (lf 9002956940865608237068) (lf 4765294601) (lf 4765294601)) (lf 1135041812513980596) (lf 4496654376)) (node (node (lf 270359) (lf 8855419040162426601526) (lf 270359) (lf 270359)) (node (lf 102158438020455122562727954) (lf 909817289648930852) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 974959) (lf 927820693310341136)) (node (node (lf 59926403964965) (lf 97862910771250) (lf 59926403964965) (lf 59926403964965)) (node (lf 1990819) (lf 134148204068924) (lf 1990819) (lf 1990819)) (lf 3440941) (lf 1080959575597105176)))) (node (node (node (node (lf 1204363) (lf 131948912214040) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 6272523563778688778248) (lf 131403384971431) (lf 131403384971431)) (lf 6912794663) (lf 3440955)) (node (node (lf 42334217805837) (lf 927837185984806952) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001260109995) (lf 6567707499954620760076) (lf 138001260109995) (lf 138001260109995)) (lf 16175194287) (lf 3506553)) (node (node (lf 1237015) (lf 119852807913516) (lf 1237015) (lf 1237015)) (node (lf 8634058124478226456770) (lf 765693307493105684) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 70926621122665) (lf 810743601377476654)) (node (node (lf 1351843) (lf 9298239989218691383372) (lf 1351843) (lf 1351843)) (node (lf 16577650887) (lf 1098969576328626214) (lf 16577650887) (lf 16577650887)) (lf 3293453) (lf 819734302656217104))) (node (node (node (lf 10000343173) (lf 1116978477548240924) (lf 10000343173) (lf 10000343173)) (node (lf 8929061901273753084066) (lf 9002677715489687502856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 8255283307) (lf 3211601)) (node (node (lf 3154239495) (lf 963882476215304232) (lf 3154239495) (lf 3154239495)) (node (lf 68723570810909) (lf 747674507984289804) (lf 68723570810909) (lf 68723570810909)) (lf 7852679251) (lf 3539327)) (node (node (lf 1261025489527668744) (lf 927837186387722286) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15906480331) (lf 81370840334356) (lf 15906480331) (lf 15906480331)) (lf 16980599019) (lf 1116994973108994106)) (node (node (lf 30239321546759) (lf 1135039055815114836) (lf 30239321546759) (lf 30239321546759)) (node (lf 138003407790235) (lf 1098971775351881770) (lf 138003407790235) (lf 138003407790235)) (lf 3375389) (lf 9298122862643030704144))) (node (node (node (lf 13356032135) (lf 810733700471226396) (lf 13356032135) (lf 13356032135)) (node (lf 12148170901) (lf 7305676339897124077576) (lf 12148170901) (lf 12148170901)) (lf 59930564993069) (lf 3490139)) (node (node (lf 9731956877) (lf 1117024657037197352) (lf 9731956877) (lf 9731956877)) (node (lf 5704884293) (lf 1098955282677465100) (lf 5704884293) (lf 5704884293)) (lf 68727329169461) (lf 89620666974236)) (node (node (lf 33537051025421) (lf 1080962874132299828) (lf 33537051025421) (lf 33537051025421)) (node (lf 7583948877) (lf 765702103586127908) (lf 7583948877) (lf 7583948877)) (lf 14020102025499227553852) (lf 1116971880478343184)) (node (node (lf 1400875) (lf 76972189843468) (lf 1400875) (lf 1400875)) (node (lf 1892581) (lf 9002902918560800620594) (lf 1892581) (lf 1892581)) (lf 3326247) (lf 131948911853592))) (node (node (node (lf 5033271307) (lf 8043744272225569259548) (lf 5033271307) (lf 5033271307)) (node (lf 16577388711) (lf 74773770567688) (lf 16577388711) (lf 16577388711)) (lf 139104396091597) (lf 3375473)) (node (node (lf 14161436819) (lf 100061195714604) (lf 14161436819) (lf 14161436819)) (node (lf 860229) (lf 738671707312914452) (lf 860229) (lf 860229)) (lf 8121147495) (lf 119857706909736)) (node (node (lf 221199) (lf 1080966172667183162) (lf 221199) (lf 221199)) (node (lf 1089988771729391762) (lf 1098968476817063972) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2056439) (lf 783705503087034384)) (node (node (lf 33538124849165) (lf 108858027065412) (lf 33538124849165) (lf 33538124849165)) (node (lf 7852597349) (lf 1062958370958917700) (lf 7852597349) (lf 7852597349)) (lf 3408175) (lf 1116991671687872536))))) (node (node (node (node (node (lf 548875) (lf 102260219002904) (lf 548875) (lf 548875)) (node (lf 11068532865973856010252) (lf 129749620613188) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7315693605) (lf 115455700910148) (lf 7315693605) (lf 7315693605)) (lf 3227955)) (node (node (lf 11476770955) (lf 98959536521256) (lf 11476770955) (lf 11476770955)) (node (lf 2039989) (lf 7748542312855034740744) (lf 2039989) (lf 2039989)) (lf 1135037413930598604) (lf 3539313)) (node (node (lf 46732801155093) (lf 1135009369000722476) (lf 46732801155093) (lf 46732801155093)) (node (lf 50033081294923) (lf 6272640663966070390804) (lf 50033081294923) (lf 50033081294923)) (lf 16712130803) (lf 98966985670700)) (node (node (lf 1269911) (lf 963882476215369804) (lf 1269911) (lf 1269911)) (node (lf 64327135158293) (lf 9002956954059747770404) (lf 64327135158293) (lf 64327135158293)) (lf 8658067569) (lf 927820693310373904))) (node (node (node (lf 1089541) (lf 1080983764853276696) (lf 1089541) (lf 1089541)) (node (lf 1974417) (lf 7748263089678137262088) (lf 1974417) (lf 1974417)) (lf 15503777959) (lf 3547567)) (node (node (lf 86321394720901) (lf 981883680853491752) (lf 86321394720901) (lf 86321394720901)) (node (lf 137451504287898) (lf 666609717644263436) (lf 137451504287898) (lf 137451504287898)) (lf 16040714415) (lf 3391869)) (node (node (lf 14429642899) (lf 1117012562409111596) (lf 14429642899) (lf 14429642899)) (node (lf 1679437) (lf 7748434233061047418900) (lf 1679437) (lf 1679437)) (lf 1693423836756623464) (lf 1116988376039227438)) (node (node (lf 29140078370853) (lf 1117005965339295822) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794139) (lf 1098969576328691750) (lf 1794139) (lf 1794139)) (lf 3457297) (lf 9150503874056812068880))) (node (node (node (lf 1006706695) (lf 918820090991181852) (lf 1006706695) (lf 1006706695)) (node (lf 33538661834789) (lf 7305649318299359805448) (lf 33538661834789) (lf 33538661834789)) (lf 16846266603) (lf 3277139)) (node (node (lf 9731956871) (lf 113255335444520) (lf 9731956871) (lf 9731956871)) (node (lf 11658900734476825231388) (lf 7305676342096147333132) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 16443662547) (lf 837759150552727568)) (node (node (lf 10537361555) (lf 1135002771931168814) (lf 10537361555) (lf 10537361555)) (node (lf 1695823) (lf 909808495569223700) (lf 1695823) (lf 1695823)) (lf 16846250203) (lf 1117012565295038554)) (node (node (lf 1035927981531652258) (lf 9150666044325327929434) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980336797) (lf 1062942977796112426) (lf 16980336797) (lf 16980336797)) (lf 3522845) (lf 918820090991050776))) (node (node (node (lf 2751602697) (lf 7600977378459460927516) (lf 2751602697) (lf 2751602697)) (node (lf 16443154581) (lf 801715507442368520) (lf 16443154581) (lf 16443154581)) (lf 68726792233005) (lf 3195235)) (node (node (lf 3422724115) (lf 95663149137964) (lf 3422724115) (lf 3422724115)) (node (lf 1035945575865442498) (lf 1062926485121695756) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139104664576181) (lf 810737553593761820)) (node (node (lf 10478020865789331144716) (lf 9150666023434607001652) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 630801) (lf 7305712384087305895972) (lf 630801) (lf 630801)) (lf 16980549869) (lf 7526974222785304559632)) (node (node (lf 90068884532266470469812234) (lf 945837291984273428) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1925351) (lf 111055641018428) (lf 1925351) (lf 1925351)) (lf 3162411) (lf 112155286667288)))) (node (node (node (node (lf 1204357) (lf 981896874993221656) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 1062960569982378058) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443613413) (lf 1099008059235991620) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 11476885643) (lf 113254932512808) (lf 11476885643) (lf 11476885643)) (node (lf 33539064487963) (lf 8707809033486695284744) (lf 33539064487963) (lf 33539064487963)) (lf 7584211047) (lf 3309941)) (node (node (lf 83418980840616371454885892) (lf 1117004865827602476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 99740291179273090748661770) (lf 747678908983590932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577880279) (lf 117658683621420)) (node (node (lf 2214830105) (lf 1135019264605585484) (lf 2214830105) (lf 2214830105)) (node (lf 1531287650685190164) (lf 765703200681836582) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3285391) (lf 1134986279256424464))) (node (node (node (lf 1409392645) (lf 810733698323644444) (lf 1409392645) (lf 1409392645)) (node (lf 32439284424723) (lf 6272559592575707807752) (lf 32439284424723) (lf 32439284424723)) (lf 66527500754985) (lf 3293509)) (node (node (lf 918813498284261508) (lf 918834384642424872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33539064504349) (lf 6272631652368769122316) (lf 33539064504349) (lf 33539064504349)) (lf 70926084186217) (lf 3506557)) (node (node (lf 963870385950048390) (lf 810743596075876398) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 59928551710789) (lf 891794094777925652) (lf 59928551710789) (lf 59928551710789)) (lf 2040055) (lf 837769597188259894)) (node (node (lf 88255274414894044026257412) (lf 9150566958536455831630) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14698569931) (lf 9002956955159259398182) (lf 14698569931) (lf 14698569931)) (lf 3326229) (lf 963849490866536464))) (node (node (node (lf 10134560903) (lf 981870486713892892) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 6567788562548890320904) (lf 64324987412517) (lf 64324987412517)) (lf 16040943787) (lf 3490133)) (node (node (lf 13892706439) (lf 119852807913512) (lf 13892706439) (lf 13892706439)) (node (lf 565315) (lf 9002776796880513089548) (lf 565315) (lf 565315)) (lf 16846315731) (lf 1134996725959720976)) (node (node (lf 12550627475) (lf 918833285667848244) (lf 12550627475) (lf 12550627475)) (node (lf 131405532717199) (lf 1098959680724336660) (lf 131405532717199) (lf 131405532717199)) (lf 2072701) (lf 79167790186512)) (node (node (lf 57727112241189) (lf 74771019038728) (lf 57727112241189) (lf 57727112241189)) (node (lf 138553096503452) (lf 9003074050948594499626) (lf 138553096503452) (lf 138553096503452)) (lf 3178789) (lf 2953117720))) (node (node (node (lf 79174032212100) (lf 9150503880653881835548) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512784544503578662) (lf 909801896486076424) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 110016824881924623630434348) (lf 3342691)) (node (node (lf 10403094675) (lf 927840484519739436) (lf 10403094675) (lf 10403094675)) (node (lf 8486466157489704943750) (lf 8707773006888699510796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298276040563618513076) (lf 1080953531236483100)) (node (node (lf 10537312397) (lf 918834385179476022) (lf 10537312397) (lf 10537312397)) (node (lf 50033618231379) (lf 1062939679261163556) (lf 50033618231379) (lf 50033618231379)) (lf 1056879) (lf 79167790317584)) (node (node (lf 1053944578863022218) (lf 91266445205542) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1990891) (lf 111057654333500) (lf 1990891) (lf 1990891)) (lf 3326251) (lf 138546786959384)))) (node (node (node (node (lf 1204359) (lf 113255335444504) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 5460866824533992112136) (lf 16040452267) (lf 16040452267)) (node (lf 7047274567) (lf 1062964968028962898) (lf 7047274567) (lf 7047274567)) (lf 3522871)) (node (node (lf 24740957921293) (lf 136347495268392) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550665754) (lf 6051198665889813790732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175194347) (lf 3424633)) (node (node (lf 98966046916740) (lf 1080977167783411756) (lf 98966046916740) (lf 98966046916740)) (node (lf 129207314784459) (lf 765693305077186580) (lf 129207314784459) (lf 129207314784459)) (lf 9150697582724241866934) (lf 138546786959395)) (node (node (lf 319523) (lf 8855419052257054507084) (lf 319523) (lf 319523)) (node (lf 14430134471) (lf 91264028999718) (lf 14430134471) (lf 14430134471)) (lf 3178765) (lf 8855247882485865283600))) (node (node (node (lf 4630683653) (lf 85767544438812) (lf 4630683653) (lf 4630683653)) (node (lf 102816619602099) (lf 7748299118475156291592) (lf 102816619602099) (lf 102816619602099)) (lf 8121032745) (lf 3244363)) (node (node (lf 3154255887) (lf 1080966172666970152) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 738667311682322444) (lf 68723570860061) (lf 68723570860061)) (lf 16175194349) (lf 3408255)) (node (node (lf 1261025489527685140) (lf 837765193840148526) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 5167947789) (lf 891794094777991188) (lf 5167947789) (lf 5167947789)) (lf 8389615675) (lf 1135007172595253302)) (node (node (lf 1026919682161262724) (lf 1080983764853276756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698504347) (lf 93463052255274) (lf 14698504347) (lf 14698504347)) (lf 3473689) (lf 1134986279256752144))) (node (node (node (lf 13355835527) (lf 7527055294175667142684) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299797) (lf 8707610875103090622472) (lf 64325524299797) (lf 64325524299797)) (lf 1941613) (lf 3359067)) (node (node (lf 1140973577) (lf 1080983764853276712) (lf 1140973577) (lf 1140973577)) (node (lf 1630403) (lf 76970377838604) (lf 1630403) (lf 1630403)) (lf 68727597867093) (lf 95668450738200)) (node (node (lf 8043618171440365453450) (lf 9298077846437966217268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 130855776895118) (lf 765702100633337892) (lf 130855776895118) (lf 130855776895118)) (lf 68727329366077) (lf 963849490866044944)) (node (node (lf 1333122667058085924) (lf 945830694914506760) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 876645) (lf 97863514751026) (lf 876645) (lf 876645)) (lf 3326245) (lf 113254932480024))) (node (node (node (lf 1138699) (lf 9150512887853136592924) (lf 1138699) (lf 1138699)) (node (lf 12282388631) (lf 891787497708224520) (lf 12282388631) (lf 12282388631)) (lf 132507057873101) (lf 3309933)) (node (node (lf 14161207443) (lf 1135006070465789996) (lf 14161207443) (lf 14161207443)) (node (lf 860231) (lf 1062926485121990668) (lf 860231) (lf 860231)) (lf 1135043461982748852) (lf 95668450738216)) (node (node (lf 270351) (lf 9150666024534118629430) (lf 270351) (lf 270351)) (node (lf 102158438020456222074355730) (lf 945846087204765732) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 974943) (lf 79170474672144)) (node (node (lf 33538124898317) (lf 97863514972210) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929278100447367282850) (lf 1099008059235991612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457325) (lf 918833285130780696)))) (node (node (node (node (lf 1335435) (lf 136347495596056) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 630578718649188360) (lf 131403384971407) (lf 131403384971407)) (lf 16040911047) (lf 3506491)) (node (node (lf 81000834017446539126980612) (lf 95663149137960) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 138001260109979) (lf 666609714691473420) (lf 138001260109979) (lf 138001260109979)) (lf 16040943823) (lf 3539321)) (node (node (lf 3691192343) (lf 131948912214060) (lf 3691192343) (lf 3691192343)) (node (lf 8043708269824413548682) (lf 801722101559345172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13872528070710259515496) (lf 819750800632234030)) (node (node (lf 1368227) (lf 9298276018015710412876) (lf 1368227) (lf 1368227)) (node (lf 14430036119) (lf 909818389160558630) (lf 14430036119) (lf 14430036119)) (lf 3326221) (lf 7600977371862391160848))) (node (node (node (lf 11074084997) (lf 1134992876326158364) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 6125057697579801018376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7315742795) (lf 3260753)) (node (node (lf 5301723143) (lf 981896874993221672) (lf 5301723143) (lf 5301723143)) (node (lf 68723570745373) (lf 747674508521160716) (lf 68723570745373) (lf 68723570745373)) (lf 7852679219) (lf 95668450910254)) (node (node (lf 1269787) (lf 963865983540953134) (lf 1269787) (lf 1269787)) (node (lf 13758980237) (lf 1062930883168206868) (lf 13758980237) (lf 13758980237)) (lf 16980599003) (lf 1135009371618508858)) (node (node (lf 56628540153895) (lf 8855419057754612645974) (lf 56628540153895) (lf 56628540153895)) (node (lf 1126020317460381850) (lf 891806189405896746) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3391773) (lf 8855419019271705673744))) (node (node (node (lf 7305658333200028598407) (lf 8855247889082935050268) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443154611) (lf 765686710423339016) (lf 16443154611) (lf 16443154611)) (lf 68727060930661) (lf 3539291)) (node (node (lf 9731956873) (lf 1135039055815114792) (lf 9731956873) (lf 9731956873)) (node (lf 97926681115943859833552900) (lf 891789696731480076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 112434676557187077582389300) (lf 85764860043292)) (node (node (lf 33537050976269) (lf 1116991671688134708) (lf 33537050976269) (lf 33537050976269)) (node (lf 5302231057) (lf 8707628904894762926116) (lf 5302231057) (lf 5302231057)) (lf 14020088513050675347516) (lf 1134986279256260624)) (node (node (lf 32438747504683) (lf 76972794044428) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925349) (lf 945853785262669874) (lf 1925349) (lf 1925349)) (lf 3375401) (lf 136347495235608))) (node (node (node (lf 5033287691) (lf 8855401011470265925660) (lf 5033287691) (lf 5033287691)) (node (lf 1107986125593821334) (lf 1062924286098440200) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9298240007368016167116) (lf 3408241)) (node (node (lf 1220629) (lf 1080963973643681836) (lf 1220629) (lf 1220629)) (node (lf 565257) (lf 7305649324896429572116) (lf 565257) (lf 565257)) (lf 8121147479) (lf 131952334995496)) (node (node (lf 778267) (lf 927853679062138956) (lf 778267) (lf 778267)) (node (lf 1089990970752647314) (lf 891802893152731172) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056431) (lf 810727101253910544)) (node (node (lf 59927477723173) (lf 111057050353732) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047258181) (lf 1098987168514752580) (lf 7047258181) (lf 7047258181)) (lf 3440943) (lf 918834384642424856))))))
set_option maxRecDepth 524288 in
private def p18608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32b60a381490049328615b8ca09957047c09d4ca988e2329e2cf8678994b143c2c144cd899a160a651c495041d328629b8298993f175c31843bf8a960efa358c105026d171e2e386b0993b05f406d4c9b80a2072264ac1210275324e1b38c9498df10440d94c6b8312038a1d6c5350759314629a85870aba1abc35686250d060eb425a83050916318a32fc10502c516ee09a85bb0cbd30d603187fc893b127425c46bd8916083a0dbc03f036d1aee04480b28d7314e42d946b7809a01c21d5c36f0755084624a82108d6b14d41d545ef8bde1722359c08b01260d5a026c04d009e0632354c0090b411a9e0c2866a8d4700ec05586a1802a01aa34cc49b09711a4601f85e88d1b03f426982408d0b010461644f7832213da331c33b18dd17b604085ec8cc30b3c635465d806a30d2200c1950801189e01b8c50841f0b3410741e78332079a0f2c19903c90c46169831084e70b2c13941c3832e070a108c2cd0421082e166820a861f0b4c187426f859609ba106c2cd041906b60ca81ac835f06540d74235833608d216fc2cf05bd0dce16a837286e30b541b8437785aa0dda1d6c3d107590ea61e883a88c2f189c30b46038c4e180a2fcc6270bf1179631385e48b77189c2dd41858cc60612327c6630c9d171633185c48c4b198c32e45a98cc616a22dcc6630b71175e31285d68b3f18942cf460d8c4a1832004c6610011190633086408b3b19842ce46838d0a1a0a300c6850c0117de34285f68bc71a142f1464d8d32193233dc6a90d4d196635486588c971aa4325461b8d52186a2f9c6a90be5199e35a86668b1b1ad42c646578d6a195a328c6b50ca1186635a86188c1f1ad4307466f8cf61a32311c67b0c45030e34880c28c6f1a4431b45998d22166231ec6a30c79172e35085ca85931a8416446438d42190a2bdc6bd0af519b635b857a8cd71aec2bd46698d7215ea333c6b30af50f6e33583da8ccb19a41ed45cd8cce0f6a2e5c66507b5172633783da8b4319b41ed41858b9a06122c8c5cb030916362e481848187168406140098b2200222c5c58d00110b262c5800885330b2414c43ab87a20eaa1c9c3d307250e461e98390872b0f4c1ca430d85a60c32185c2d306150dd616a8374990306846494c6d833e32020d8c19d0361316e2218c6c863f0b6418f4c5785b2315a61cc2cf187131162038c44852f0b2414b4c2985b2316a1bcc045185106ce0ce81b283d306840f441ed834207b20f5c1a103d50c9616c8324863b0b6418e42db85b60de20e5c19f0395071e0cf81c683df06840f7423b834608ea11fc1a3047d0e0616d838086f70b6c1bd41c5833e0712176c2d705d9090e0d18242847b068c11e424183460902177c2d705dd0bae16b82ea85cf0b5c17342e985ae0ba2190c2d906410c8e16c832286ff0b6c1bf4c1f85b2307a646c2d7191932662088c5498ef068463b45b58d3216d22f0c6990bc1195633186548c231a643084c97829605c2588c62f0d1d2c365868b10992b089c3cc4c93842a022c0f64c918b7e177a647c5ad0d1d323602e842705dd2c366468b0d07122e82646c38707062c2a645c389070e301a2e3c6270b8d32262a082a4975f126424b83f68d2f1a6434b4ba794e228a40af8a3895e30cbc19d8af096232c445d78385174d321e02080748bdf18942f74c85807a044c641c01700d5320602881ca884b109421085828467066c1194c7f8a820a9a1bec2db06f931f620881b498f700f40384c798a820aa263bc455012607ba63ac4410886300a250c4a509420fda639c19900f6079a638c5870ab517b616984430bda31b2637c03318d531b60cc808103cd31ae20282de8c5f198431745ad8cc216b20d8c043036131a631885af8c4a16ba633c3e707d21532632c3df07c21532610c4271841318e065835698c31a9c354867e98bf100c2ab84708c0b1a843024c5d8196038a138c2cb04e10c7e0a68149063d17ee0938025028e06322dfc6b50bf514e635485be816b140429c40b18162003405a41c9833e072262dc089064130860cf8c2098b3124c0dd82108bbb03442ee4c5781120c8a62ac043036914e616581bb092608440c08272852f14e40a2829698a7152c2c14c4787b6311c2384c5184a20e24073810e880310040d64c4f81c201aa626c32b08e1312e33985d0989300a419c80d9013d311e33886a10cc931160ca8031040206ba621c03b01c202ba620c44103f611b2339c6910ce530fe1f283df03d930f62ab84e298770054006806e9873102401b838905bd30de1c380e9021d30d62058259035d30ce09d8c318a4e30be2dc86630d3911ce165811f0a0209cc293811b8c1e1ad434941158236003c08a4075810e02aa039c075001601ca237c2d9185d0f5e23983d708dd30be22a8093064130b60888c2381de03b40c645dd894e0d5a2cac5950bb9179e61185e68c671a843194c2b8d42179a323c441087e2f022c7c58f0c8d18262c786089853067413181b0984f18dc34886448bdb0c3c2c985ec984b11c43198c238d4219c22ecc6a30bb118e62088c0a8bd306740d845938b2618e20dac19d0369169e30384898d2217a20dbc19d036d121634285a6824f049c0958024825312241ef8484824b04a40928024984301740e544f7812e036a278c4f707c213c260fc149029a0c8a60ec16b0319015602a80590319) (ReplayFast.packedGroup 6 0x2246b78da106a936a619786609b4f05540a7837e9a2304ec6178522970316242394b6789ae14a24aac36b06c21e1a0b9c0fb06fd05a60a1895512c9059e0b3817302d105d62bf8d10827b14a434e85b9027304f40ba813895ff2e0457f825116cd1a1e4c58463131d17e62fc868684f701740e4405980b209ea6d2c46308ca23126d1c501186232aa542ca85152a0bcc5404da180b60e7c1764d9f801a00540384d9d8a02047c3534d9b80a2013c13f40bf801602fa13dc27b03953666083884a9b2f14042934d9582960a9a6c9c33f185136466a085269b1f1a5c340421d843a12a26c6c087015d33f667e810e982b303c60a833115f1362e1588902996f0aa465b81530165362644a88c108ce237a6c3c2091aa9361602982ea9b0731dc1a24d81897e039c11a4d7f81ce08ca6aec01503d934f616a8d5c9a330e1c69e46a989821aa22f7c2d30bdd30f612b8c3c8147100c68c40298052028a655c1931955327e2068c9e8cbb065432e4d0b880a342a665c1f9199531661668c5883cb07ec0f24663859e198a6bec2f705fa2dca0f2c07b088207926bdc3af064509c628082709af3016c1744d77889a0c926bac41f05d535c602b818c950735c46ba8a8305ee29f26bacd751ae30bfc6b84d75950629da6b9c2f105fa304a5eec41903852d165ee824f049a2d125eecb2304b22f725f1cd7317c609645944d73849e09345a74d7186060be45fd4a8385fa0bc45414d6f819606326b6c49f07ed35ae04883b70645327e01c8c9e9ad3021c0f74233897e08ca69fc6510d25104e2098d3e9acf00fc0da4d2f8c0a066c2e58235087234ba6b2c0e70465358e12e80f09ac3021c0f64c4f80a200ec6274d5f887e172a6aec0eb0982340a6adc01d001a044a6acc0450bd1355e0758234990700f46418116885710ac2e54d55883201240e881c29aa7112c0f74d51866e0b7a6a7c4b108d135362d8813a9a9724c409a4d49807a01440384d47889612026a2c28d18b5343e2068d0e9a87147c6a0c6970cd134fe13281b29a7b12f46478c369a770f7c0f74cf787ba33da64fc2df193e343a689cd130c6134e60498455064902fe00a80aa817702ec05f82c881e303c408b410d821a323e64784e2994703046514d37807e31f269ac05305d134ce2a58155055134c607d837c9a5f0a2c0f7465d84021972696c1f314c131ce11a85a718e534ae1f781ee9a53190c2d54d2784aa07f40d74d258896120a691c51107ed3486224832081b3115419140a3867203640514d1f801a07b268ec61704e5346e1db8d15869a0632270c07d087e3452200c401086e138268cc257187a057c34785ad186d31ce22081fb18e5345e2a085688b1717642c54d1586660c3a689c5af021934462758568997b145465e4d0f807206ba612c07d087e0ccc612830e8d5303ac12382350d5206ba08cc0410232007405946a98c0a173a0dfc197037a06fc3544d0d8d2e1702672cce50cd5342e197843f08e1001600282349a1311242434d078a6213c2682c66f0ce9336619f8cd89a0708d430685c89a0318143104cff87de13b267ec2c90b5533ee347862f066a30e267cc00f003a02ba670c03b19c102b6007801d015930f61c384bd1879338e1f083ef090d0d061a08ce29897312c2364001851a00022f7c4430bde316a67bc3e7090d33d600581b48b2318442c84cf3881e13b41f7847e99e30f741f3848299df30bc09b4ced881e159c2764ceb875e0b6a277c3ef09dd33a603d809e99cf110c1874ce587aa03040c24ce38892315a670c06d19bf00540564cdd80a601c266dc59d014133661d78c5699af0e5c66ac05305d9312603e8c4899a718542dc813699a303f426982428b33166404f40018002000c0f385a70469180e249820d0af7180c2bd4ccf882606d2666c1eb03d20f7c00681b499970a342208c728b3316642e84cc9810e07a21b9c4c101d60dca663c0f3022d331625f84e089a301440e244cd89a213322aec5370ab9330e06280c70049144e289827e8247141409182728727048427f83929983184430e4cbf823e14041394cbd825a0e820a3c14702e103ee07d80f7031932ee611803d022532e60a5818c996f052c1544cab80ca32aa35cc1ed093e1ae2649c4a701a20d624adc12312b531460438c35889607b24b5c14b18fd259e032813a82f705ec14c49658a6a15724afc5b90c290a5e11682968c2f185c2bd495b8a0a09c24aac5c702c924c62da859091eb0104055479980a631ea2d2c8f50f32089c2d2895506ca259a47ac5a506ce25522d2c3cb0b4922ae611811690c300f402680248ffb013403546b988aa0d5a2d2c5a5044e259c35c83c906ca255235cc5a510c21ae40d888ab11ea0384113896712d624c415f8463025229cc5b781d317e51ae62d2822712ce218447a8c3507920f0c4aa896512be02741ae814312b631743fe8061031e041409e86b902c130d647a822712ce25ac15f846312622554094809d15b524c647a822712ce25ac23182bf11560f044b2814306c210d4628895a8b4b21843cc89310b4a25aa498c36b12ce0f2464989548b4b0dac4b38225126202dc47a82bf012e22ac0c88c3509ee16942d187fd0b6a14e409d817b02c932d61ef83ef09e532ce20981b2996317a40d9800d187d32be082816087530dbc1d445fb814e17ea650c1411941)) (q (ReplayFast.packedGroup 6 0x22343ea88c3156a04142188b3096b720cc1b2883a90eb25dc43a8b5b1c560bc417e8aeb02be2d0a580c4a319aa37f2252cb8705fa2c045a743079c22306417e8b8516062adc68c8b8a8437008425284a71b0a03246cf8e29088a0f241e683c31a42086c10b848307c205cc65d8d7316b621d44bb8e2b05e20bf45bf8ba918223844580830696b72b245cb897695930bc417e8bec957301445484ab598322b245ad81f7156a0e0c55c4ac983fa07c45648383159d38ae715815f1c5938c65748aa11c5f0e1c5714aad955a07dc5a84e1183fa07c46fb81cf159530667178e10969f30641c28b4e9c5f07c40fe8ac496030e0c1c48b01039e2d2a5c3cb0d047238b40e78c8b18192c165808b8716092c061c1838916012e5e5cb8b6b039e2fa2716cafd1616073c59e4e2b957e2acc0e78ae49c5303840104e278afe099c2b44e2581c6388e02b8a82884310840e34237846e322210ec4210439008601080e318ba031c6ba8a82959b07f45664dd98afe3762710c1fb04062d5a6abcd5703f608045204cb786560ce419a8ae0976332dc5d88b89039a2a4a65bccb71496073c52b4cb783a632da6efc3f11bbd288e51182f31451304e18082f51825387e21b84351375339e0408ce69c232d640fb8ab29bef07f40f88aba835b00440d64b6183e228725adcb6116b20e0c5ad4ac1956e07345604de39bc628646f7c1f71481378e50d81f316ed286e50d81cf1451375655b81d115590d0658681cd068134660af8d18996f2d540e88b8897330ca419a8a8a952310840e44a3d8842086c0e44a37952228d451b838314792a465cc8389070a2a425ccca81070e29ea5c3c385170d2dde52f81cf149925264a48a711486073c528494992922db40e88b52929307340e98b9886832c340e88b8b19162c0a11ccb7715fa0e1c5be41ad8046068c089826880430f2411c81ad079a385401081758afe15a40ba84e7175d08e606e8239094a129c4a4423987d60f0c0d683cd01ba2a0c20f817504720d024bbc97706ca2e461b088b892ef2304465c35b119506b61e484b7088a120c1ee81ad04360a040e341ad850e06b24a4ca83068336846ba8dd5031906b625b8445090632641e683c31bde0d0411183f1068e37dc1458de3035a252470e897713362e4452f499b886e10d44cd4b9194922a240f885ec92ef200c70e806906060bfc3f381f116f1252641987d51186230445d810508621fd659e82ff147106b625b83c304460a041a087f50359200e40181d103a62d42401cb5d039a2e423fac7f506ca200c21b82fd129225dc0dd8a52900729f41948a888feb01a41b2830305fe200c3fa81bb174506b625b8445090632641e68def07f2153c122857f07e237dc1458cb7004e06b4161c2c314b60bf452f42c3860638420d6ce1d035a0d943ee88d110760b740828afc835b06b42e9862303e20b0a70ece1d14e20bf45354e1d86060bfc5f44d57943a07d450c4d2d83e62f32654ca2b1a5a292a269c1a31aad03f626980fc813f11040fd807b1952027a6a7c6731a9d21d643a836506c2219a43ac86d06b621d26fbc0cb078637dc0714e1b95b208045b64e1995b62eec0f98b6e9c2f03ec1bd4e158022007c0594239893e08e46fbc49f0946315c6d58355016636840078df69c270bd45754e1185fe2f1211cc1530472068c6b642398472054a707c2731c0a0832657c18f195d363e6c784b49c1b1a0c25a4e0b8686038a0a9cc8902a631fa704c18b01c5381e01e80ef0225381630086129c07111423f4d5781ea00921c6c10709ba0e3207ec0fd06fd0b9601d806c80bf0b9402f4cdf8016337a07cc4bf1aad03d607a80f887d70b5c1f54e0186622cfa6ffc4c9047d0fae16c83eb1bfb032c1aa4dfb883e0b9a1f8c3dd07e137e626d85c7104137de0ab8d6e87e30f7c25443eb87d60fc26fac0850106063202bc05705d537ce22781ec9be3023c0c64def808202cc00e81129bd337a42d841eb889e07aa6f3c585031e041426b8de680eb010c03a4ded84723652091c1bb024537ae00c82ea8237046c6cb4de98286163248ec3e907de12a2183c91312160c1c48e4de7823e14046774d019a020b120a9c15303d90fc61f884a89a7b066c69e4de5888a12026f1c44f1ac137862bf85689bbf11142414d6d894635b26eec58509ae148a010c013004202ca6edcc230225376613285689baf010408946d58da61b541fb4dd5801600546e9c16d016537465bf82f516f104f6083813c8fc710c421b88948adb041c2198589027b136c09e452997c61f8c3f581090f891496294856d0a49373e04581ec9b9b267c26d89568b8f135c26c87f88ab7156c2e381629b9713742d24dc585ba041c26e8dc5026d35ce6b98c0d05ee2ffa6e4c10509ae04f26e3c67b12c937161c7864b0b6533be67785229b870d8c1b389089b7f04b413f4d998b0a04f242fcdbf1b32217a6dfc103020a25726ccc10710f12f8e5f18d9910852f8e081810511e12d165f18b451b7e2e2a6e0cb4f05fa2d026dfc25104b22da26dec2f116f136ee16585050c2e048a6dcc13f045631fa6dbc4d917e936d61b08365121136ce0c3827e84e3047c138439589fe0e526d8c67b0d2936be08f8136968b2f8c5814aff968a2bfa5c0c43117012dce18082fb16e503e607c818c9b57032c6d54dad8a02047c6194dab810a) (ReplayFast.packedGroup 6 0x24419182ff079601bc1cb831906360c5a18cc3890706279c70389d681ef15dc0bc81830ae230ca036c58106960e82007c2d9062a03dc1cd800f064a02340c6400f85b203dc1cd818d1ade0d3c067839709960dfc007806d05e20bfc4ea40f786320b640378a0901ee0c6a1b6c39f1a290c6e07f857707a205e40c185710746206c4dc82ff186204d218cc31505b20c5e0378a09142227a41c183710b1e18b461c8327066e315c4ef42d9862a01bc50483af076e18f41e0831906360f14508838306e2163c316836d05b20f8c18b863f024e06341a6834f07421364691463f80de00f431ac2ff13b10db64f48c39066e0bc44ef8a0b073e346a18cca0900de0c5431e83c1185218d419b89de862f00440118112862b01bc5048449062a0c5c18c836d015a18d231ec06f140918d61ea83c3074625fc4c284d713050c56224831506db01bc509431594120c54226845106d90c561ea83d1062a0e8c1e489a3135e135c4d8436d80de28241e88a050b060cd41cc898901ef0e0c50840ad866a2812037ca0901ee12c417e840100de0c9c195833913fe27741b680ad073a18d431dc451089a160a31ac39f1a36364a056c9ff0112174450084570c6a364c62b834b07a60f1405684b913ca0e1c4da463587ce11342eb831905de0f1466f45d787a20f4c25c89be8ba30e5c1d78d7b07de0b6a1b6c2fd060603844e9406f8802282407b82fd07a20f4c03789dd0ba227fc1b6863b0c7e190c33785d7140212f41b883771c4e0e1c0728dd713c9175e1cb85d686db0bf425883d506da0c0c06989d300a60b922e8c2fd09620f541858635060618f44e9836d00a638a2037c401141203dc17e83e30606274c0378d6713d901be17e830313a6014c63d82fd0606274c2e884b107aa19742ea864100dd174610082fd096200f44f2865d0ba219cc1eb855713f1100617e84008baf0f441e9833f075e2642200c2f713f9098618189d281e30984078431187aa0f4404084430621054624d8c6281ef282417e82f70606281c4fe89d31a6e27b407b8a0108020e1c69440f780a6335c1cb83e91a6a0b6c1be8151001e03dc6b7806c88030dc432186890c92175c25e83fd080234a266ec3971415100601a8400986f005c0894a15807e33721f1c3e314110fe61cb82da815b01040568112861b0f541e8830c86e30f441e984bd06e10f8e1f283e307be0fe41ee83d107a630dc17f82fd05e227645058d851b42014c66a839714220e0c25e83710b1e18b467080cb1aa20b7c61c8027006627a44ef8df51429354619383370652277c5068d6f076e315a670c2e500da277c0138d50986f281418189d300e6281417b89fd0606274c67083dd19aa0e5c5008d8500a636841fc80cb186e27740298dcb13da00c4710838719762792710c4bd07a20f4c1b886490c86175c34484011a531e644f2440184b2100261bc4bd07ca0f8c1e883d302b206346568027007a00fc4f289ed070e09641b88d29186d33861ee8cd51b0a014c1f283e319c20b9406580a50bf5338601d83dd19aa0e5c50084bd00a60f5467083270686281c2588e210c760db4714c0d305c933860708ce09a37346c62b4e2782de27945c289f89c430f941f183d107a618cc321830b06ee27fc0728089004931ee63d89e4942b308c0124a09942a28226e8c08301120d5a185c3d507a210fc185430d80fa0c3250ac2fd1429372e01f807080df0db4069806e8d67126c3598c34884f155c201846a836f06dc1ee8c9a81b3024c06c405d80ba109a5b9c011003e02ba57ecafd04b2093c5904a47977e2f1417d8a5a8fa3291c5b98dd08ee31dc403287d0884f109c1754a47949229141798a4696cb01a4033875095fb2bf41288b64847b133411e450f89ae372a265c4cf0996160a26cc50f0b06133c1d044c5931e253c26c898c8987131426185829c33064415f809702c914262a082aa8423030410845078a12141c1fb4dfb89fe149a1cac1210729259e0c989669bdb007c1914deb834e081a6ecc4090c4e12fc6474db785ce37ec6b6c4230b05319e63385829a5b10c46db4d21833e088267fc40f19fe12025a7cb4f181934661f68dea9a070f741f3848080df014c0374cb791a610c44684c3d886210d446c416983220afc04b8168982310dc2394ba9888e12025c5c57f097113ae16b84ea970b100c61e40a3805e028a10ec44f04392d662a28dec84f7109c13d4aef8336340a301c2cd0c0521d621c81ee89d7107c1fb44e7996e2bba010c22700410fae007801700e105ce5578e18804305cc253802117022d6427584e707d635b20b9c02116b605cc7138dd907920f341118ab901c221d235dc33f0d752d660b98de095672acc10081fb16b12ace56281f515652abe5578b84863b113418e4b87971234b457b4aef95de0cb419b8c0295df2b9c1948aee955f080c0fc81ff155d2e165c28ab103ea2b0a5c2c2011c412e06008801900e12d6e0298d7492df178c2db430796da086e56c81f3177105ce2b380211a6e11140108d9f07920f0c19183cd04362ae4714854f048a0a1c1408c350906037c1fc83e107e232ec0b98dfd00a601c40138b5b094a25bc48f88791316250c4b98307013a06ec55e496f86ca263449c896f101606ec5c044a5894a2c325adcb5b170a22ec1b288d0970b2e14460889505ba02747184b8586ca))) (q (q (ReplayFast.packedGroup 6 0x20244bf84c9130505fe24380b102fd0c36111822712390be6007840f07be01bc26c8d9302ff05fc1a78a0682ff0ce419a89dc82a3103c23f40ad886612d2037c0ad00de0f441e989b30782261c0a8836513690546056806f001e0f4c0bf81510f5d05fe1e9806f015a0f444d983c1130e034c18c40ad80de003c1e880ad01a60e8c0bf83c107920c341b8417f815a0dac1b383a3001e01bc1e8898913160f0c18640ad80de0f441d180ad103626e407b88ce815b0e8c1e0806f015a202c4c688bb01ef10dc07b40ad801e0f041e183a300de0d9405682f90f66032c1bb8c62815b0d9424d83150f66032c0bf406f80de146405683a4861b126c17cc4c305ca13b216ec1550a960a9a037c2f9078201bc056800f07a620341b383650eae20940a8c0cb02a101be056800f07820f141d2852b0622098466a84a300de0d2c2a3406f801e14ac1e18c5304c2018426a817903060f4c08281350b66192c1c782dd132a01bc4bc42f9815a0f441e989c10a62003a0a8c49b09720d5c2078567067a3422056c00f07a202b4065830d02a20e8c3e0836b138e126c2618ced09710b9620784b882a3054405680cb05ca0be4178807313a90be603989d285cb0bfc17c89fc82a302b428c830d019e032c00783d106a20d342618ced097205441a282e504c3098431a8a04861b02b4065800f09aa15dc2b98179030615c418d84c307820f141d183c319da13b425c83bf06a613641ce8c53061a15e4275876706d621b21dfc34d06210d3e19b89e0863702b41a8831084c30bf4130430b87ca0fd427640ad86160f0420080ad077e05fe1ab817f09b2126c701834e815b003c200831b06160f141e084d50aee15cc0bc81830ae2150c1ab835509360e5c056857909d621b421880f7106515e640a88050f8e204415b843118e236c428f4543877e0c2a275c4d509930414677440187860c2a18dc30b078a0c6c1dfc31506ef0d641ce834a86db130c276434b876a160a18dc00f07820e8c1ab83550786126c1cb8cf3015a0efc186c81310de267c037897a86170c6c00783d106160c341ab8355093e126c16b839707460d2c3a38829138e13ac1b2836b081e26643e083cb068a0f240548ddb1106272c493810508c627aa1a5c3d1069613641b2874507ed0d2e1e8834b05fa0c0c21889d3104e265c1e58cbb110204144f2434b801e13542bb83d102f2060c2b88a050a3e284417f869d070a27642dc89e9026a00f440783cb1bb50c36186839706210c6e25182e306b10c36186831586960c462008314861b0c341ac839d0b060e8c0078563050213c2186c3a3061a0d641ce82fd0b0611441cf830b001e0f4467685630972281c2a684b11972209c4e3888112ea379c4e4430d940a0d6417f8a1113b20e144f4803d06da308c089c16b02250c2e18583a3001e0c3426183d109360d2c4e38c3d06290c36186800f07a2130c3ed834b086e0c52186c00f09aa15dc0bc81830ae2148c34e85b902760c0c17f8a0486171774186800f098e132425d831b06150c3600784c709920fbc25d82fd13fe27d4188830d065a2772186c3d107a627fc50089dd01d60ddc613830c86230f441e98d6113fe28044f880eb06ee309c188430b87a20f4c50689f7142203ac1bb86450c6e0c2c188830d142627cc62889de89b3003c20783bf82fe0d3e5078329140d05fe195833513fd058e6f683f682a305443df83650f4505461b3836b132d01be082806e815b05541df406f82fe05e40c182b70a86058a007c00f07aa0f4c1a784d9015a01bc4d083c1130e0d9418c8151136902b61e183d507a626b41e0899506ca0d9c4e281510f7901be1a780ad09b20f0450484dd07a601bc143895080df003c037831a8a8f0f541e9886b10e60d941b3887f02a21daa2a1c5c10b6a04d417f89f889b302b41a7800f14120f441e989b309b226441e489c309ba0a1c4b1431b941a0ca450240ad869e003c50483d507a6150c1e083c30a8e0c6c4d08319015a318a18dc5791412135c18d457987aa0f4c4d580ad06ce318c3dd431b94120f541e989ad06ce02b4631831a8a8f264c4ca84d7130d150e1e883d3138213644c883c91366135c4e144d987a60f441ea89a906ca0d9c4df81510f710d3e1a7806f141228141c18a1105e233721f1c39d0b050d3e1d1806f07a20d3c1e089b9103603dc46743718f620dac4db434f8746003c03783d506e20d3c40580f711750d3e1ea800f07460dc41a783e307a20d941b384d9093602b41e189b689b30f441a98c6305ae0e7417187b10d96160c2a1854707ed0d3e03783d5069d02b603783e30936380c0568a1286e3269c4c6836506ce26ec0a887b4869f205c46380f780d203da18bc0cb06b10b6626582da801f01bc504857907aa0f440bf8179030615c41e9800f05b20cfc19e83c113520f2c1e489b310fa270c4118105062e26fc1b587b918ba018409a85b30b6e14e434181630aae12d218bc3d107a60f5434c89a885b30b6418b431b8f7a135c3dd431986ce1eba18bc06f062b282c1788a0485b3003c1e883d305b20c544c842d985b20c561db83b5001e36dc1a6834b1ada36840c642d9801e0f541e883d313520d2c1b283670f720b6422485d685b30f4c1e883d5135201bc62b832318ba007466a879907d20e0418b8a04801f18f403782f11416282416c8315001e) (ReplayFast.packedGroup 6 0xefc19a8ae488930cac600440b960609245b44005851a00140f344018ab20fa663084b487630ec43b780690e9d0ec603380650f9d0dd628a8dbe869f0d3c5be4297856208b414b8cc112b50dc622883b506450b26049845503d90a66265837e84b30ebc1bf424f849e095412c8b1e84df09bc126825317a909be59a8247165508de08f859104e108360fc84710bce316a105c141056e0592103c0e506fd07063028197097e039c2e582c9038208ca102c4cd048506962058d2682f7022463184a31b55053e21f8c4c815b1f640a78755040a053c3aa817b103a019c05687cb044a1fcc05b87eb09ee168c29c81a482f71fac10388210b0e05ea103c20b029e0da43aa41a5829e1d5405687cb07920f040d28820840b0d9c40541a59036050c70c418383a62b020bdc14f0eaa02b43e5846306d2202c1e081691035053e3f58223029e207c0c181dd015a1f2c3f981df100e089c699881d10361624249817b034a208415f846312ca1f6435684331c190696113881d0926053c40f85890306077411b854119122004115825f0fb206ec2808569086609bc22b8e0d0c2505ee113881d03061fcc0ef8807029e207c05687cb0ff20ae40bd87d9034e10cc2a0837118de2db20bdc0ad0f961fe415c8227103a053c40f84f11bf205ec3ec414f850e088c3ec87f9034a20843f581a7015a1f2c15c818303ba1fcc0ef880718f232240a78285047e20041f483e10376071c0d98b52834b1fac0d287d90ff2069c05687cb057a0a144008207053206ec102420788c6161c3fc80ad0f960af40c181dd0aba25944038d331035081623186ab0d4a1ab42f085bf0bee0754108820700c2205c04a8c5c83071fac11187f3044e2074249820d1042161c0c180ad0f960afc2318281050a1fe440f87d9034e10cc102420d8446060c142820c86e315a46598b6c841b207c113881d0fd6060c3ec87f30926162421980ad0f960a043fc82b9034e0814232820b8792202a102c2050bf212d20c1c183034b089c40e4183841620843f5880103060a1c3fc87d9034e0dc40d28575086a0a640dd820d1922075a1b8c2870ff208ac11688070a8231fc644808f044637cc61a85830a5a15a20d2c7d91002069414cc2230fe5069624981bb034a08320c1c81f041620842c488010a02088c3f987d9092606ec2198e0f041a060c2ff85bf0c061a5c33e85330a4212d426a84570ad1082e3f58227103a118c05687cb057e161c40087d904461fcc0dd8493041a17f42df85f30cfa081425a81a708661fe4143881e823b071c0e283e71ab902b608e82250159047640e80ad04461d541b4811c82fb2fdc0fd8bbc82f710cc5fa40ad815a04761e5880a815b1fac1e6882108ce1f643f983710ff20a041438801103e06ec280858502f6201c056811d0c26180462c820b103902b628081bb030202dc13987550c26089c341881d092602b20bdc2b50a6e077c0bd817d03020a64660827286e30f3441084670fb21fcc15d81a706e2201c29b81df040a17c430c8299028a0f1440d43718fb2069c1e6882105760914233832702960dc45b78129044e0d9c3aa437186f206c40b8431f83d2022e0458df0841720843ec87eb044a146410584f10ff2171c0d382bb16e21a442f481b314ea002c5fa83dd03a207245ce420b8b0a08943f982270eaa02dc3ec87eb0502200428081bb02f6201c08e860f0d2610dc293411d829609bc139822b023a0a9c1518cb90a9232020bdc2b503be14dc10585ff0bfa184430d817b04e50696702826e82930ec416d414786ea051c1e5822306e20f3411380e102e205240a581e90252037c03083a5063e139c20081a5007e333c6e581b500a60f741ef8c6506aa12a42c184f91ae6112445d88c509ae230a224c99b03b6177c2f185bf0c1e1a6c1bb847f0aaa1124293890e88ff267c4b8893b016a2672224c2b50aaa20144bd893507c625b21bbcac906ed10060948311121a238c4468911121e1f9c2c388f907c706ec6084311955e0c4417e8b86863f0c7c60f849f08a20f8c18b4375828e0f2c1b883cd07460a1c1f58531044e038406f869102e2052c11d8375063e307c1f3849f19aa0c5a1bac12909ce0dd4580835686eb34d41ba8b4505ee2bfa1ffc4c50a1e37320a3c28507fe0f3414084f10796088c1b8822701c21a440a343ff80a60e941ff8cbd01fa366a0a3c1710296061c0a3840107fe09fc51e8c67193510060a4814b03d204a407e824107de307c273840108fe11244a582b511d911fe4888ab5131d112615d8d8a880304a40b9890d1222243c69688ec87ff143428a83a4877f0cdc19c8c0a871f1124191437797d20bdc5f24375929a0d844a94371807a05ac35b435187e60f94243434f834a2bf45ed824d16810d3620283ff0812306a1a5c46508ce26f218dc1a11a410c666da890c862b32b40b8431195662f1c5bd81f315cd070e2c581c2814300bc0af80a0861b110423842f99a6e038a130c19900f60b220bfc0e9070e04de25e837481ef03dc5958383164d03de1c4838517c101be6f48136801f0f54007806f07a20f4c4d483a3135e206407b88c8801f0f04007417986d62692007c06f001e0e8c1888d3504c1003e1ea806f078a003c3e4887701ee20d2007c3c50786003c2b8818302f20f542bb84d500de0c5417c84ed07de130c186817e862b)) (q (ReplayFast.packedGroup 6 0xa1c03581ad0e5e1bec39e86d90a0206ec031811f04e6273430a85a9030a057406d41ad81a60064008806b050e0a040c881ab0346067c0a082b3035a1cd438086db03c706ec031822d051a293a0d6c2810e12034c00c801100d6078c14681ad0de608b60d5819f034206ec0318a4c83c70fd41f283f307da1b540d580b7059a003c11b41e183c21bea0aac19d03422b345af4145804606ac104819d03420acc0b98ac3012e0274364847d045104462c383e88003130400086a8804706ac0d18023033e0684008854709ea051437987190376161c0f1854d054a1b842998155035a1c1c15e810302222c220f1c547028a1c642c381ab09ea1bcc0dd81a3033e1c2c29b815503c61c1c1168b9482ab06ac37981bb09260b340cf82870e2a1b4c2198501197e27bc30b414589ea151c1f283f3028a089c24081ab033a067c0d0815504d6118c2d1830b03761582135c15509ea0f941f98145044e12040d5819d033e0684381873f0376077c5c68b9303fe2d420aac4f50a8e0f941f98145044e12040d5819d033e06840aa87030376152c0d584f5028a0f941f982270902151c0aa8703037606840ce819f0ae603841a88bb103f2200a0aac1a303420a94299854d02aa09ac0d58493033a067c2c3846304da0aac2b0cb5503e22e4a136c1ab059a068c0cf89fb17362f4c0dd826d0dfa199c352896489eb06ac2a3849307ca0fcc0a282270902068c0ce819f034213d40aa854d0ac21cc437486f90e6e1c2415f858708c62e6c5b781cf07d113d62a383e507e6051411384810ad61cdc38484f508c6168a2b5c1ab0a8e124c16681a3033e0dd42b586f30e321c2c38785870a6e0f4c142871509fe19a434b84331bf506fe0ce819f03422e340df8b568ad70f941f98145044e12040ce81a10bf21c0c2fb856a8bf30f941f98145044e12042a384630b4617de14081e28b4706ac0ce819f034205cc5cd8b6f177603840ef8a73039a1bea2a3c3e507e605141138481035606740d086ff0e921c4c2a381bb0e66158439d82b50ad705cc07082b08ac3068c0cf81a1054a0a8c2be8db28a8f068c0ce819f0342151c39d854d0dde0afc2a5cb8d16a607d45cd45478356067c0d081df056a2e321f4c3e912c913d639b82b50e5d0d460ce819f034228fc0f88a4c855706ac18582bf03761ba20d6c3f507ca0fcc1f686d4828b067400f81a100220514367871904de152c0d683cb01561bc404b8546835b2dcc1a882aa828b05141378e1c828b06ac0ce801f033e0684008830b028a02ac0d682bf057615cc37381bb05021ba20d6c1450dc20af438382870359051618581ab059a068c00c819f034200441e5854d16e60d440f183c505020a1c0358561056a1b0c38887090da61c5405b83d1028a06ec031819309ea08da2b0c6c70e161b6403182aa8617068c0d086f3057e0ad437d854d0db906b60ce830b035913d61468a4c8637078455842b1833a067c4a442af85620abc38582b90dd50abe15682af0dc10ac6383872b05661b9a0f1c1e30e0e1cac15a872c83c7078c15882bb0e15078e38c82ad0e7d06ae0d5822303c50aae0ce81a10b45078e0f181aa84ff0f0419241e383c609bc68c8a8284df0064008806a849f060c50d8a18845f0fcc1f2848309cd078e06884a7063507860cf81e1157a073c56c41e1833e06840f98b8d037f073c5dc41ab8e0a1bdc0d5856b050e158438e41ab8dae15ac00c819d002206ac137822705561b120d5c56b0032067c0d0801103562e340e68a5904fe01aa0d5c1a903561afc12787210ad613d438f81e303c217dc0e785f9046208bc0df45f983462f422fbc6d70ad600640cf801104fe1b14035806314a113d638282810e3a1bdc0d382850ad609fc27a456b849e1c842b586e505661c122b5c56b079a1ca22b5c24f0e420ad438245618dee069c127872103460674142871f045a2d8a27ac6f70d8a00640ce80110dae0aae0358063148509fe37b8727033a067c0d082270e4a09bc382843312922ee40f980e115b109be37b8727033a1c942198b6c849f068c0d0854d0dca093c15182a50dae067c0c3857d04fe1c7c2b08729050e1c9c6f38722849f068c0d0854d0dca0fd41f2871d19120a8c3948189057a093c15584f5034606741378b7085570044616424f8dca1c7415e81a30046067400886d70222040c1278afa82ab0554155456183460684644455f8ac215ac2af45f3820a041c42d45f1854e0a8c2f3c4531ac10e566fd8d3f0729175e29585828b8f0744586454b8e06019c36742ab834606842a582aa8ae315c453582fb17d115c617a82f314e10d06635817085af01a451c401b868228da009c01b00260b5c2b845a78ace121a2d1cd57195116461808bc880df0f44082806e8b1f2fac1948bf08b1730545788c0506662ba224ac3d5092915e62c484311b4515de08f8931195515ce6fb8aac8ae301c45414495892a33922aec0e11505156e14682350b4e316a2a6c14b054511b621f832f08d915262be85688307060c6ea4547943e2d8450c4543821213742ad450d899e0b6a27cc5650b050d3e57e834e89ef1114223858289df217c3e681090ff513b62768b7b06522e0a276c33506562dd2275c3df09dd05360a6854c89b30cd460b44c98a16145414444c583da07a423fc453054d119e1df846715ed112619a844888cf) (ReplayFast.packedGroup 6 0x90e07a82428e23021c05945f98bf23232342c0dd0d091c3e043870d842e37ca385c0c91b9d090607a82408e1336946c447079c562e5a192c3250099180630085b68e0b07f457b47039c362fca283c345076a141a380c91306c2247a37fc1fd03fe2bda11ccb0504711bf61ae83690f551bee01e816b0ff9042608481070f8d0ca619b83288df309345b646f7807206ba36cc0d90bb918fe36c8344893f061c0b843f586aa0c5c24f8d6a807700ec1fa463d8c7a18fc199833b16710eee1dd81c88de703d46ff463b8c760c8a378c91d0985114655c8316889b1134228861486f70ebc1bd46ef91520d7445246e585e22d0a01cc0390dc9067e0cf8abe8dd70d9446546e985ba0362373c3710b051b3e01986ce8dcb00c401a8aa08c9319241a246358c6a160a200c89111321f3c44b88891bce20aa126c24d04a6091c594424d97a2093459842b7908623dc15b88ea8563092c15840138022004a1f2c38907c901be0c7806e8387161c2004197832e070a24ac2cd0929150e15e8542846f0b2c11b4175802205d22fcc5dd04f50fce19385f8864b0c941a243319a0a11aa136c33307e5055e136815685330a64512832f14550a6619d83311515072607d82988347068c2c140f1808a03c202ac0550391131e26382688dc30cac53c412382462112358c18f0d6109fe13f83448dbb16144884211837609cc70282108a2735e428946db84d60bb2289c27b0a260b9a36cc4b90d3235da36bc1f314b11b561fb8a828da709ec54141839292378c40181f703051b4670e85a303e20b0a10dc1cf04350ca61948aec8d97132c1bb81f10d9607f417b8ac68d971b2c1788aeb03e62f222c0c04d0b011b3e01b8a968d972f140f98ae48c730c0c31c45a78d86169a31cc2ff0c711b0e70e81f905851afe35f8a4a8b4f169c35f83030d851b260058015187e06d2363c3dd07ce347c0da46c595ee2f340fb8bf28d872f340f88bf28d7f1afc53046c18d8229040fc8a428d8307fc0fa8a5887d306cc2f483dd07d10c961db83248d7f07c453946b783f22b122b5c4530b05016e02d856b03191ab610181f90d5228740e88aba8d53080c0fc8aca8d4b0b9c17483dd19e91a860d985e907be0034190469b8542160a341c4c3099a09a2334c11f19a632fa32fc0650ef50f4e1c483d289d71624293422f814a08ba265cd7d1b7a2dfa240c40f09d61202097c015025d0df6265837c8cbb217c277881c85db016c17645118a22288c1808e12839717a40d9800b0395144656f8ae505f628820d1cca50a22068a0b4c58502d10d3e5a282fd069d192e0218d8c8c6b0f9c31a4649875e34e2322c38507122bd2320caa115560e0c552463f9c022d2231ecaa115520cbc551463784d60baa31ac3ef0a2d18661ef8d68825f00740974617820e04e230ac52f0b0517fe6b0859187be31522b9cc8f021d0bce52382f30b222972179c2f305ea297a29dc4870a76068a2b8c5710ae62f922fdc51709f117e623784e68bef021c2f881e883970f740e545ef810a374a2d3ca4b06062e222d1c5a3148a0c0c5bc45a385fa0bfc524459982da06322c0c12f031915d620785a68ae72fb41808a6c8ad70e7c17440af9bea02ba2b0c0dd0319152e2a585610ea204243a54561820a041c3b2454b8eaa1e5408187688703005c1c0454799d209842cb451f899a08fa1dec3bd0a0f114419243bb8776160a106c44104190fce03e83f283c3078407144f59a6603f2269c2cb023e352a260c2511afd12862198524884716042118c6305d5107e2ee86b887ef016c17543f58d4202ba1f9cc45006216621f6c01d03dd0fa600581c880030a3400043e584a237621e9cc39006e344a1a8c00d003a045a18dc3ef07c2120a18ac573171a2af40f98b52861700ec3fe42b1897e100c2ab844109c61a24615860500090abe699824285570bb4541405b80b635c2012c0cf004909be13d85dd00b909b629f856884d7107c6b6401380260c52117c0130bf508b6009850683c7004c2694175802605d20f0c013198506fe00984a0835b004c43041a580262eba092c0130249049e0098126804b004c01241a380260fda0d0c5750a3d067e199833b173d067607384bf15dd06664018b7714810526267814882e700c40d24163859636720aac18f0cbd05161e98dba80d716145b34023833217ba00fc40508d100665ec833915a5004600883cd004500460088019033a067c5c089490db900660d181a10046322415781a30342008c64480110dd606ac0ce83e507e600641e482270dc238542418aaf03be055200cc0110d82068c0d0802319121bac0d5819f050209bc37486d103c61b72008c02300220f2470a80190026008c1e4870d07ea0f941f983ed044e0f0c0b1822e8033008c1e48e150032068c0d08c89035606740cf801f0e72027403582af0ae606ec140872e80d7067418d401f8356077c15981be8033068c0d08023191206741f283f300220f2411384831c2a1bec37982b302e5004600c81a30342008c64481ab003e004436186c7015601aa00cc01f0022034c00c8145015606b4379806b035506b613782b0828b006406981a30342008c644819d003e0044055870b012e2ac40d181a1004632240f0406b83be051200cc0230346068464482af032206ac05b80d3034606840118c89059a00640cf80110502)))) (q (q (q (ReplayFast.packedGroup 6 0x213c26b85351a86070c27e850109f6116422f88450b4204b42c98d6f027e0bb434e86930c4a16fc1d68ce7061e02e435e42ed8506214c1028849093621441b2884710960f2442a84d706250a0e3e282051092126c251885106d60d943b188470746032c1e483c1050621344258855109e0d54090836f05c20bb41c8813f0ca6196435a420586c60d84102438d80d220aa18ac697062712844154297852e2152141c49b10a20f2442a85870626213c29a884b0f8a0f442538841059a122c18a865b0c4a0e8c326866b109a14141b78845071a0a0c421431590960f2442a83a3109a0a5e1828313109e14d41d4420590a2089c3b141178f861f4c15987ce81e705bc34240ef8082089c0778d6301e6045408b83511846088c0658513050a14bc102854d07460f141e686eb07960a5a079c0411ac603bc367828704ce098c07980ed82de03b2079c2230022089c0f080e31c1203cc18a82a3019a387436882c31122102c445828d0a89144e66382891ac60e942898cbc8e93010445546cf8082120e5c0818387d6367c07781ac808b00440f04041830600f40208223008a00340058c5d077e1d2462e82eb0c6e0f741f383ef09060c421dfc227063322541b0888e830700f40208223008a0034367827b030600f402082230d9e09ec022800d0016089c3b0863705d60f741f382e90816120c1278507077e0c62241c22708a6120a3b0c03d008231720c1c24f1292060c1018c3517611b3e01e8a8283cf11040f3403980721b3a3a2c42909bd0d4e1f883528e7309446c0470984261c546584411844a10446a383c91a4909f6655895f04e1071e13e81c68daf1ce40fe86d68d0f15e448046358e260baa0b0c19101320582230c70908c10c8e36483228bf71aa4362421d84fa0872221c745181e300c59f8bd9178e0b4c221828d0339144e13d85128a8b2f5c1c18bde840b08142624453844e0f2462e8d0305d507a60f681e908a636521f7c45303d908f66f0823d0ad10aa6479836111dd08ee11d823f029615141f782a88bef021c35c449f92520d8448c434b86961a1a18fc49f063e127c65c408f84ee023c0c6458b825e1c3431a81ec87370e6c698438182be2b9a177c38105dd11fe18d8cf10bf500662c5863d0712006218acdcf08fe0c7a14cc299062915c621885248a3f2c3c5d683851745144670f8cb687df35842fb83ef047d0fee2b1858285e70bf463a83fb17b22e9460484191a790a6e1018a42848315c417981f70a21055e68b8156811f023c14d8d2b048103d607a851e843b08742c14757869a1d161fd8c0d0806302a1fdc3fb07fa303a38fc71f14ce0bf4532471f86060bfc5eb46f994b6316c53c451f847e247428f440b88161d1217bc2f705fa2b7c5fe81fb177d102e3f1871e849b093420586f8891f123c392475197e62d3412b8c1a8e931f4428881fd0ae1000622080008e8f080c55b47458fc6225a136cbef17e62db41368ad88e7f1cd4415418185920c4200cc2510031036e0c080da8d6f1adc573473d976206640fc89488dc31b8453f431594fe29e41998a208437086c18a45c791e21294443416982d21dda247c735057620fa0b4c169106d0ef660c8b6a86531e243b187810f1e0ca43c6416991a623540b488ce865b28dc2e383ec8653379c3a742b1859e0b445fc415186520cb2089ccf302a214ac27b400183e20002077c0ef022509b6100826c848f07e4158421f889e087a048c0910779070612881c0833b09440ce4001848e0002246c48d091e172a102c70d04091cee5db81f315ad1ce66f78a428e6f0ae415e89208e6b0af415c88988e6723c442e82bf12c11b6604c878885b70264446421b9c22086a102c2050b05034636c80d08473159428b84f883a70fb411c81d3146d086607e82db06fe0dd410c80fa843f087c6e7423b81ea08ea067c5dd04f6033a37ec7b306c21eaa372cc3905fa1b921ddc36506b60d9c3d6439987360e641dd4297918a22fc45e88af116a0a5c4514025804a0d62378c501023e3442289c3750a25033606682fd05fe2a521afc6fd0f660d7c4d244f3983a1c4a1a9c6f109e5033e1aa8353019e2a42398c18902e10a7e13b8279053e160a066ca8106063032012c0cd00491cbe0af8b028e53124c248889c8767052439486db0766385a129c25504a63702396c5891b1e13aa0e6ca87039a2eaa29fc2fd05fe2a22196cc01065a2b9214fc18d053e090216cc39705b1143629f850c85d30e8c17444cf9a6603f415282a3099e369a11ec54104791a3607e8d330d191cae48e86828c8b324c61080d089eb13d466844c781fa131c1bf43ed969e322c5a5838316790a765428c1317fe0bec606420588a60a741f682048c8319043228e2f15d10cae19a832b17cd1ca60c486da8d8f324c16446c185ce2a0a28bc39d0a2d08861108833012e1dca35fc6c10d7d017e09580cf00bd15ae2b58d6886471b1c175408d811a0c8a393c835057e2332392c8870e4a22b2037c11f00dd1c9615f882e8e47101c62581ae8e430cd4535471f886a24a2230c89511321184446471d8e3a027404d87688e3b21a404b87a080ab109402a423f81ea08fa38ccb15153e07ec59943bb87760632110c09d01361d82068c4a701a2088238ac281023b084c08e45178b0609ac28b4713801630da076cdd71ab603bc076856111e9) (ReplayFast.packedGroup 6 0x10411180c506f2104c54182c30d863874352839703ee0cb404281b118aa0a1c31c851115250216362830314550146111827b010a0144541408584460044042804103060c42042c227024e04741f7821c809b01346e5406f808602ca022c08500de031c62a83dd05d6005c1fb822704460fc41f083df036209141aa8a1506461a9413d804508260104161839d072e160c048814d02ae0ee4632828b077e1b0c31c82f3152505362a683cd0299031e0378085142a0114020822701c6031c31b850712ed0216022806f0082089c2ae8a83064a359c1ef832109ce2e44460404580de003400e8d9f036a01141ee80850da903162ff8cb101c631ac12d80c50989049e006801d1b3e049a037c22700de0f244bb4127810e0782077c1ed07de32d42b4406f830e07740778011044603d40ec8287050201bc0e480a702da03742f38087031a049c2c5406f844e01bc230818703ba088c07780f503b20a0414383bf0082086c18388de8437086c393835d118a0afc419406f830e077411180ef01ea07641408287077e003c02083c1079601bc18387290b0e0be439382bf105a20e441e8831059a328c29a85010af50c1e11387dd11a220ec46e8de711610be6231821a80df1f84466883f11aa228445988db059a0304037421b96660d843eb8835020a231a0ecc223044e22a437781d9115a229444d88a30b0e328c1e083cb0bfa229c3928dc681eb091407a8d07069d03d611380f5018a087c1f786150b0609e414440f5811e03d20ecc8ad08c6221a0e4c731063d061e0c383be835b02e40828890830f061c0c1c0e10da101061de83ad0082060c0c3c22703e20c620c1c227030e340c0c183ad064a388c17c404183060f240c181ad1a6e108c06f80410446089c6818313088a326c11f834f07820724252895d06c225620d6c3ad01c6089c0c38d031c45061e1e48183875a089c678818305f234dc7114183844e33c41d68e25044e0eb41de818307420a1c140830703b20d9444641838742088c1138cf11936037c6ef812900820eb41de8287050211fc2b38399043501061d680110082060c22980df07d6367c0d68071030e13ca229c22719e23892211c223044e060c3958281050e0eb41de842307d613441e483cb078233b41bf8d031b0a089c10d86cb0801086e25287010a22086c22c4423867a038c54180c7044e015c2118d7509f2340a0c1c041075a00440c180e3018e114c54143ad8686089c11183a105020a1c6ef8129063603841d643a1844e088c6ef812909f21594264845e83b3088c113889511d21fb449488ff023e14040dd82730c26178c205806903b1084644a891711d224a447f811f0a0208421a9c4f106a60fea1bac375025a1a341d044a38b7e183c05a429b94320a6c52544a191da0af44884125848a088c0208351024905ae1e684f0824b05ac0088245051204946b78512892b04942b04001880e0002086c0e7097e0432236c25701ce12fc2ad43f5873616620dbc40508d9014602881b685630b4c158418983120fd2240c08b03d90b6e11080b905b61dba22fc615074907160e28c7c8237046c13843bd84460ef2177c39705dd0ef6628844b1b9e07b46cf80e283e307c41de82fd08b10c1e1888cf10da2361436541f1860e30640f881fd05fa2b2a183c30705fa1cea22ccab716ba07dc1834445888a12a20c0c18106890c966b38d371b96367c1ef8324888f0914113828501ea14c41a7442594720bf451a4411965a0bf4598440f8946318c03943d581c201ca1e8c64908dd0eb611c8a8287572f5c606873916790b7e01b810f18d20b7a1d4cc09181e0e1c59f43938812138a1c8c4b1084d0e061c08b3e84db162409e423f899a08fa0f9c31105921bfc1364031806207cc67442338b9218341194147878a051a1c6c55705d9071e2be8425038d08de29783a4840b0f5408f8501092a03041488236824304840c78205020a16ea1b7c5670aea338c67b844519da103c2eb84470a750d5612d81b08397096c13a81ca862b0a046364313881e2ea46f285d709010c3e1cb85f8838b00342088c34836f071414081b6860b037c0c642ed99960a342f5862305890b8e0328772853f0e7436d4297964a0cbc590416982d22242141c6d9121508fe14f823e840b050c1d540b981721f120e1c4bf01ce15ca0bbccf70d31048e0908966817320ac0e1884d1096048c42980b90ec6064c27f8063192a16c42dc86510d3a0e4c6ee836f10aa0f0c42740b98246214c42581c3109a02e411388510b1220ac21983951bf60b8434e83170caa21241c9836f06ba213c1e0884682470e340918763044e21440e1884d10960a0c42080b902ee32542d88365040a195c423884907920a5c6314177844e21440bb8287050a20ac5f188450272180462c4123850621040c981c3109a20ac0318c950b62183c142812285070894428822306d61d8a0e1c1c30746214a0e1c205109202e442581c310a20dac1b28763108e0c5c0658c6307920f041718da1031a0c1442a884f027e135c1d683150cb5070e42582270ec60d9c0328193108e0f2442a858505061404422882b086e04f40e1428389ae16142918d110d3a047c2dc88450c2e070e140884281730a0c429848b0dc61b7c00782051092126c253885110820dac1b2858908620b343b1884707920e941e0884b10aa)) (q (ReplayFast.packedGroup 6 0x1b601f800302be3872029c40308122faa027cbfd177e0e3456f404d848e11b4601403f807e285403980450312013201fc3d5007e06d41f0802700e2005c027805300e60d141928305076e02bc18b837f00d9009e055800304b6099463e8c991a6e0714013809301be387416180ef00f607dc05c854d019a1c7c14687390f06182c1b38cda81df288417e8a2881bf098c00180ab193234dc5d38e1d02be0bf451040ab8156089c64c81c500c20b0c70e83b103ee0c0c060c2ff15c902be14383a4815702ac64c8061012502ae64c81c518fa002c0308229050219141d8824105d618dc2b28d02813f17bc2b080ae81273174020400384c6000c016403398ba0112016c7f506061092001c263000600fc63e8b4d05fa2cfa011c61918a9000e13282631b82024c055833b005a155c001802307ae19dc31786e5142a03ba011c26504c63704049802d0aae02ac019833b080612c417f836b013e28e4258824504ca098c6e0802d0aae037c04980ab01d603040118457142a0fb407b86c707a103ae20184e31622198a055c0930046098c17e8aa68127098c04980231541024e06f80c104ca098c6e0802d0aae000c12d824516422cf419c80ab012603ac59b8a15060628d2075c40309620f5c33a866f09be146c28e84e30ce2066c4f289e305a2105c623843b087a19ac327838b01d634ba07bc4b1163903d606c82dd18ed037e13282631b82096c25f8b2104ca098c6e0825b097e12f459384bb018233ac12c8397002e2c8c6e582f51461030613180c101be0bf45a340df8182098c06f80ef85fe109206fc26504c6370401685570006342c33b862f08ae008c31e8a150dc9030613182651b8200b42ab80230006100c5508b39184a053c1a48677166e16746248a15146902ae59080f5162d008e06f804304ca098c6e0802d0aae000c201825b048a03040558449052e066c25f8023010e192c62a80b3044e0f7c0ac8d69051625ac16288990e3624ac310845b0855008e25f85570806091419a8b39162e191c1468005004619c43448745084d02ae06080df04ca098c6e0802d0aae000c201825b048a03e407780f701ea02aa07bcb13163203dc58b40f98086096c62a85ef12220f7c63f8d6881830f2406040f7859e12fc0cd8557080610fc6858c470cea19bc21684de8157098c12d80ab165103d62ab840308820c3433880059856181400240ef96522d1c58e80e5851a0832060c32701be025413282631b8200b42ab80030806096c12280e508e219c4615860501de2ca459e8005163a0bfc06040ef800609941318dc1005a155c12d824501de12fc05540ef880611c433a866f0e361c5c62384df085e2262072c457087210fc2208b47163212c46b0849d1255001625f800481bf037c2c88cd881c7010c35d40df84b60cfc042808906e20a9406f804304ca098c6e0802d0aae000c071828d18aa02cc48383df078e315a071cdc1162e2c6c19a83831215037e131826504b60cfc0018b210112037c07b85d105e22c8a06fcb21066a242a055c2fd16410246201833109c5021622a86e91ad100b6131802d007e2cb4038805305e22cba016c263165a098c51983011661000e1318411010a09941318dc104b60914101870900062c2c5508b210bfe315425f8209167a0f7c1f08d6905160b740488a351aaa176c304823501f203941bf8b3a80070214101826504c6370412d8003097e00b2001c08504c6080c12d8003005b2a7462a8b2907be35a404883011461000e06f830104ca098c6e0824501be00b404287090aae100c12d80e318aa2c3c1ef83e11ad20a2c16e8003083a2d0c05584e30d121a3c302862f01f236a45a58cd9168d02ae1fc83ec800735a414580871b82100c00183ed19b202ac21f8b4681c7098c1018aa681bf080c04282fd0183098c51c8aa701c230ec62a80911a75000e0cd82cf0806138c344868f0b9634bc317845d00061982055c2cf040e2bba048c0e100ea052c185408584c602440218085018207e459680ab060228ca055c0e1187602ac0b687fc8183098c0488c5507ba02141328dc10806096c58a8b13162e155c0cd84bf059e030451780e11876310c18a8327160e106406f8b19087e353c33240df867e310a060c263162e0c04042409188ae1c640fc82031535021659881f91639014653581f914b501160228223044e014404880c1023a0212060c1b103661a4407183dd1c45024602880450082088c11380850122037c6cf811d0e920aa4060844701de03d208ec2870502127c10883610b1223941f188fa8183030404880df00a2089c11187490552111c2058289049a09e411f8b5b06ea0e92060c09100a2089c11181c709a23524140828504ea0aa41a9834e8123088c369804500a202140348227001e01041118bb11292024448b88e906b6030448683c107960f2449280b912561c040a1818f020a0af426988f3050223fa048c04500a20214034822704460d8425884b31b6a239452a83c107960f240dd89150172246c38088fb028614d40c78543050223ba042c2270fda0d843f44051808a0104028808501222ec4063c94903fe168a048c085008a010411180e11b3e0c440f6870d07de0f9c2c18d850a5e0c4411380d3099606041f981a7133607ca042c041044602140708dcb142a1b241bb82f70bf502161138051008a) (ReplayFast.packedGroup 6 0x7c0018245008e03040af8203005e0bb401483e519162f140498c00808f01c403a802700fe00dc00f8003048a011c0278301158a1adc22080050ce20e42027c55702be080c05182ed07ca2f0c0278bc100530ccc014404f803a0bec027401d872e0072023c02704ca1d5c0298245000601d403882030aae01fc0af804705160f9425f80370056039c0cd801f04b603d43848ccd041201e4024841903a22f7437a85d9032e173403b887480f3067c0148b9e80a701c403a802704ca1d5c03f84bf000600dc0cd801f04c6091402983890c82024c57082d3087e01e42e4819d0b2a0a2c01b8709199a361c55f4079882e106456f830f157d014e2ab84bf0056039c0cd81c3021a138c18081310d121a2c4ee89db0c0a19cc260873905220acc0298ae301262b84169843f084e172c257848d082a106468e40538c8612fc0cd82d5026e0dcc1d380d915c210fc21385cb095e123420c814480a307e41018ace807f0bfc01bc00300fe039c00f803f004e096c1328245018a014453a89d1139e014c535838900fa077401b8a1f010a02545378159065e0b7a01bc389006e0b3c25f80e7067603ac33183d305be154c2a886290c5a063c0ad86050cde130439c8cc5023e3284280861d0c3e186c30881850cda09cc03c843b038101f601f805114d603141328a75000600dc122807f097e0e24167802700a6273c4e880e703362964220807d18720f4c16f86290c5a18ac0c78c2b0c0a172c337867309821ce42718cc5023e0a541498553014205941308c4103ca02f424681628143140c2e085bd0c22199c20d827280fb0314028803f0e410146062800300fe00fc132807d00a22a0419a803f04ca098c001801f00fe031403e8051048a2a040738a6304b6028414681f9080a0b7c51b84cf12050286028815f145a0564531828d150207e402180aa80a3091425f855700a20e2467d839280a3155c25f80e714b60144146846d18e6011c53c8a2102b2038a03ec0c5003e000c03f80e7007e0994131824501762a0420280c3145a057c19d82df146e024c546833b040601f405085970b3e18cc33c84e106c206da061c03f04ca007c62a864b012a0f741ef870b0b32368414e40bb818a007c03f803f004e000c1328263048a12fc201855701861a242718389146e024c06b80bb004631543258b5907be1c2c1fa40d794f2288414c80288187031400f807f007e009c00182450c0a190c39c828b0046035c51080a3018629ea06bc557097e0e241c980eb07ca1a2c15986731a16289406c8093074e05fc51340c5804e00fc53f82fd1525030e0498299005229e205dc09514b6014423680e314f102be1468046815717bc35d82a3151a0cbc481409580861c42017c02f02be070a049c3af01b101fe12d803f0e3d01b66f084b8803b0dec00e85d0808f340439c4029840610fc03e8c5f194e028200fc03f04ca007c0148a810606007c0148265181900a6023806d00520ff400f803f004e000c12d8a6b14ca155c258807f0ce2181439c828b051a0b0c6c1803f003e00a41fe806d14d6155c258825b00fe19c453284bf0336025419f809314f210641698d5e80ff0c9c1eb8469040610fc510833f14f101b600f8027007e29fc023c3030053007c0138c0b003e00fc53e8403001e007c03683270006096c1328263048a00ac5f48a0317ae155c0cd80e7097e00a4572833f18020b4c21f80e5178a02ac26f86890d1e1a2c30285cb0b5a19cc1d584c10a06042c234828b05220a3c0988133095a12cc66486a70412035c05d804700fe030a055c0ab003e0914131826504b6000c193806d001e2fa40148ae508062f5c2ab833f180203945e2843f05a612fc073819b070e301c01380c5015e140427e8232818b0cfc600843f064e11a4338860507560a2c664849d07960f2444240af8086280c007825b095a12cc27586930cce06d429983df07c235a46d382a680532f5c25f85571406100c10180290b2e166c2cf86050cde19e41d584c109be317c1eb82910a021624293843b1a8102ae001802b0806007c036825b048a2f5c0e1855717d1007e0368327007e000c12d8075187218c42d78627018a096c001807500da0c9c61c86310b5e189c013803f003e0c04534401f80e2000c03a8327187218ac339862d0cde0e240138265069a09142ab84e307b212c400f407584ca00fc066406d807e099406680ab048a098c132825b0006009c01f806d00ea02543ab8327015e031617f8a66815f30e4316866f0c5218141c480e7097e130439c8cc507a60e4c2c2818f1b2e343410540ab85fa01b203ac2fd05fe2e9a036c03f04ca033401f825b0e3e01b4038802704ca096c13180750156302c1c08ba5067e09bc5fe84170e12110a055c06d00e201d401382650eae0c9c2ab80ab15ca2e8c19f8c0101ca1c245e240ab80da01c40cd84bf00ea0c0c049c02704ca1d5c193803f14fe29f45108a53067e12c42ab826f14f229dc158843f082e024a03ac4bf0336009c1328757064e00fc03a8a7f14fa288419f84b10aae106453c82d3087e024e2e5867108d101d6013807500f70c0c60540758006009c132875702b20c9c01f825b04c6155c1818ae5067e3004169843f01ca2f14043807518aa03141ee83df07c217740f7828b05ba0eac0ce8605083a1a245fd8b8505de301a038c03f1c39))) (q (q (ReplayFast.packedGroup 6 0x15bc2c28871044a215c05c80b7041e01e40ee81df027e142443240258016089c3b38da3086e20ca00bc22310ad002e4378091044e1d9c1b188670936024c34c800b0a560b9427b848680171f1c113876700ca0e8c1b18867093621a404986ed012a002c03982aa8017002c00b8713004a0df466a8a36812b089c3b3836302ee219a049c2270ece1bb41b1886709361a6423a8479045a13e2048c86f10da20cc3e3828710b621a42f980b9034e10d403481db12de04e2047c4310b12365c2b8886310d2136c140885a80ab033c1da83b700a901c65158a1903fe287a02bc2eb00ae04ac03840898a820a9410b8582810b097c04786f2810714a4016408181ba08ba03fc011034901f610481ab037d011e10b81ea801f003c0234005801e001203dc00f0c0501e6007858c80eb08fc1a740718b32337a020c6fb190900f62bf837106ad00e61008722801300e43f980090f2200f449c83c90782251c1e58941074621640a1893f024616cc29c8e1911cd00f600483670f2100e601c80090f22239c1b3893907960f2442c82bf128d00e60048073128a227c21b80090f22019c5384009844600e44a282271286002444f8433007a17a40d98c6f0d2206c400683df08ce317413f8938807b00f40048223125e227c47381a700722514113894308662db401c80090512088c473892f05720ab415d8859126e251c092814b12d60d0413b8560807b088c018889e8073088c44f8031007a03fc111803911ce0024142834101ba06c4052823b03d21b4201ec0390446227c004803d1ab206c41a0403d8012088c49788e7034e089c4a1803d079a251a01ec2bb08c610445b787490196010201cc009044624bc05688590206045447382b908210026004828700710026056822311ce089c4a1800908c611944a383c912710026111889f044e250c21985890502000c00489330a02046c239872d045606e42458491127a317463180ed067e010c00e8bb08073088c4a2402b80561bf2018c0730013002414082870006089c0708223008a032c6cf86b9007200c418881290636008411c8358806303841138009050e000c01e840b028e02e4038803d0012051c05c8227050e102c11180451b3e032c35c828109a203840698003048a01e403a87071a1e0cdc2ea859d006101e61138009050e102c01c8223008a367c06586b9050213441f580e10006091401e80110e0e01e4233815106360dbc1c782af008501e63f38105193d00e60048223008a367c06586b9050213441f580e1044e034c1438003048a00f4193807708160f041e580b90e0e00e40388c9f081a1bdc2ea859d0062131c03c851e806301d40188b1c80f30b3c082838502021f945798bcb037a151a038cab70e5e2db2004c07100e6088c0228d9f01961ae40048691007a01dc1e083cb079214a405c8d07082201e407e84cf069e0ada03cc4a50e6e171a03bc0e103e101c601e807301c201146cf86910446002406586b9044e01840a381f10a5210447168075066e24343f388ed121601c42b68531121d01d654c8a97039e2a9a038c8ed05fa094c581406f869e171a01ec03d0905016638f80538492092c6e040518a02013c61784ea809f063c6d7404d82061042025c36b06c21e7a024c1590092202c08487f68093040c082894e808f064c2bb4043800609a201fc069112900de0288bcf03ee2be2017c0650b7216a406d896680570d8c0bc40298322059c2e085c30b6a121406d8134804f000c63740238e3a0a0c05c401f800606c200ec5670225002613d8450800f019c0348752800b0b2c2808d90800701fc03a84bf00e2000c01b802b003e091401480090806155c00e8301000a008c0e184e302b21a2404a86050c861ce415984b1012210e43238c57011235ec1d3817f178500162ab8403097e07e414684410e72001430386710d12122423584df03ce10a4003819c8047008c0018075070e00dc038801d06022f0c2678027020a05640148043003e17bc058811718aa07441ee8b8f00b21582013c023000601d41c38245006e01fc0388009003a0c040148043003e009c5e1802f0bde02c4059808318aa0f841cd8560805f008c0018075070e00dc00e8301178600a4021801f005e062c04f402f8052010c1fa83e10369009e2ab81f9015d008e0018075070e00dc004801d060200a400f825b012a192c0118c55044e052c4b58b590be20f7423080c903a216641fa80591741007601f807100ea0024014804300fe007c001801d0e7218143448b85180e315404f83e103160e6a00ec02900e201fc145828d00462f12004c03705fe009c1328757005201fc03a84bf0336007c00182631816013439c860b0c1200bc1d480470012022400e8d7b17fa10e420b82d107b500260018037005601fc073819b004e300c16980090092012c5d2830f17f9011e1318265004e0ea401b801f00ee01bc0b6804705f62ff2023c01f004e096c00e83971806052404082a7008d00be001807500fe00a402687390c0a009c132875700e200dc00f8245005d0136038807f004e0a2c146804780462f1a017c043097e00ac07385ab0d12043c2718159057e02545e386bb009900a60138029048a000c03f803700e201d4132875700f600bc0af80e707120b7c1808466805f2bdc1808ae6805301c403a8557004e09943ab803700fe) (ReplayFast.packedGroup 6 0xb9c027400f80ee089405083c1067a0d0c01383cb08f611dc23e800108ae12dc034804f0b46033470e82d904aa003c0548061050e0a041d28401073e120436840a9819a009c2d18001049e006c0b981fd022a356c12e85cf076230d438f8c2b05860a3437c8d450a7d003e03280ad00121ccc166828705020e940b4839f049e120436b80b9065223f40ae80d5001d028619e826f009d01a6298836c80cf153c050404d857a0132025c90b00ee00043d0836306d625fc4c582250d321acc025406580ca01a4033875480cb1ddc03287d88107027c4464037810600dc56e4099976a07dc56a40898e1a12e2041c03702f90186392848f0e7d00a604187dd11a20184458811f011222a40008779032600a441d83cb1b8a2302030c285000202243ee88d11152041c04184dd0a9e13c46e08c830132018453a40998106022445482bb112902261408089050e01aa046c16f190d022645880830a9e1f74468858509ae379c280883b0a460f1434a88d70cf614d41e584610ab1020e46f83cd107600a6014806b007e00043bc88d101060acc15c82bf116e22a446f8281079222c43ee88c1023e041435885b10b66183c29c82711b720582041c8d1010600fa014c0010ef200fc14388a911a20ae4014408380021de4014c7dd020a00a202fc955007d013e03b8a828087010c144403f807e243400083670f1500fe1e583c9125602e41e08925123e1fb402789230a6a00fc090404f8fda013c1e683a300be00043c5405f923e24ac49484d70b0a064c03286f111fe0a04205805e809f02e4027892b010623cc15e80948107013c49580b905020a1c47f89291bce247a027c08d11e60a1c48f8929013202e40c78105015223fc334804f0b6216cc307853904e208ac44a81bb11d2088c044878b01062412054c08d050223ca041c0b9028232bc1e480828133145447f850b1252047c05c818f0792243448f8895020a1ac433485b30b6e06ec29c848511d2088c3c58063010632740b0408d848a045405c8103079202e4000878b016201cc0328a170107026404b890c8053025c032802881030cac2c7405380a609442084025804a12e203dc57d053d01de000807280e3090c021406f81321e3404e876c80d701ac461807100de2372038c06b06ca230a035c06b079620f2035c15900e201ac46e4071879223842c3889708c60afc46983c111b2050c4b286af0b8a05543ef406f844e0d9c3bd406b80d60f24470406b91a620f43ef8105044e1dec44b8097057e197c01440618fba01943bc405f89e2034c032807315290156405805f102a015440887e70faa10d4030881300de1a0434b806a80df015440887d5086a017c40a84630b0e01ba030c05510221f5421a805f102a1f9c231880b0b0e0a1c3fb84dd00c219fc037c4b506d6124c3a982230fe1018602f88150576015440884630cf6157a019c0330015017e3ea8055102210d40308813050e017a030c05f00aa20442c482810ffe140403082230fce1fc424984a30376177c33e869303ae12d429081f508ae135403d85330ad1018602a881106d61d4a02fc7f700be1f9a019c1150065017e1e6811500160ae40194055844a089c03982270ea60d8c40486990d661f9c025c0270da10116038829b040207f4539403d8f1e1fbc4958687125900ce02484108027003400a8351002500866b5863b011a04bc0c6401d809626041b187a4802f24341138784800300040018691036200ca000c077044e088c022801100420f54030840b02f603b400e80010f9e225c44a802d1506162417083951126017c04081ac80030084076807700c20f5400880010512005c041401d838e033c02a833f0c750006022802100ee089c030840b019602bc1ea8223050202cc4a4806f074a032c0bd803d044e03b4000825f09ea0fb448f8365121500064a48199044e010c152801d17621c7c2d18a83051a00041cb890309b2301a037c19902f6032c1a3832701520e94705833f00be2ec46fe81e3072e1c7c2d1828d000217b40e64061808a032c111828501660a1c0108077074614c4079806100de03ec1d9837b1bf901861ea823b0105008602280cb00ee00cc1f5802100c20a141438147074600c42268115017214a42c08887082235ac1e4873480c300cc03b8227081601841138147006202e43e78897112a063c2c48dad11120a04443813d112100860198061008a01dc1138dfd081e33541d1840b00420a0401887cf110e225c448826d11290086019804518c601dc1448021028e02aa03bc0770446011416480cb0bee107c6cf8032816709ec210835880ef01dc36840af844617dc02240ab80621002053c703014a1c145c440a583fe1d1a045c4f71902022c6a982170d36063204cc099013602e2051c0d104261912050c4f10a1e370204fc437121d001e00382e30fa9025642f81150821024e5b2877081230dac1b3898a811f10dc16b4075848a01d203cc0791a99009625b8174802f05b405380a50929002e00b8863001600943b3822710da1f1c218808f0d3e1794419806903b60a0405c81a710b5009606987c700ca002c3e3801710c620cc039843710d20a0408a85f31471005e3e3800b004a21b42bc8767002e002c012886d0a0210c427586930c1e16fc05a8832804b002c08f82cb044e1d9c655819304fa16c411585bf004a)) (q (ReplayFast.packedGroup 6 0x1c03c4015800e254a006c0071339002e067800780c2001c00583cb0792003405c80d1002a00641b180208033006405d40218fd2246448d8913086e16146e44015911e0d8c060400d874a01dc021800f001a0a2400180450606029a006c007078201a424b80410086003c140812d09020c442f4800d01a5002e0038043001e002c00a8069092e09fa005c2e9009d001e0268043001e139c03080070066002c01082250086003c028803100060de41f48cb11c3a1ab451d400b844a015c011800b079a0154021800f01fe0724025810700de000c01283110dba243a037c3cd0086003c0b583ff006e23b2012c0230016010c0b8813f044a072464b80570066018402a800f00060a041888025121e01cc471890911f2240c0c9820480af01dc030806909320e8c3604033817a01841b188b8804b00c470e40238046056401282870066128415f82b912ad0146021800f008a0c446cf8088804700940ac8043001e01dc0038e1d00a228a404182b900460afc001895680a301dc0038e1d004a056402a8043001e035c037815f086e023c5498379014a036a026c0610042013403080030d410136007804300c211bc18840178d06005a021c04f009a010c030826b00ad013603083cb00d2126402780bf05d500866e1807306b602a200cc0b3003202bc08281590182008414080d5015a009401f843300a1008606080b3003202bc0828159022a02d403380b7004a00fc068856c803302cc0ac8287022a02d402680b7050e01f400783c91bc201a41d1807d001e15a428683c30a7a026403b83cd022a15240088285146e08f401080930032001a024c049001501f606e84e509d201f403f80ce81bb158c2eb405389aa014a06cc16f0231034e007863e819b145c2c1402f832600ba02bc05705cd026e066802d04ae387202cc0591c39025e277836b01a5007606c801c80df01bc005890f012e026a06dc0550096243c48884d71b3102661e483cd016102361b3836501310006000808c8047000401140938002024a008c0010021036600083ba80bf000402f406f800201ba01ec0010079015e000805681af000416d401d8002007206ac0010651001e0008006817f000405f40d38002152a068c001076102c600080b0819f000411440cb80021d52064c0010eb503160008794818700043cd40c180021dba05ec0010ee502ee0008788816f00043c740b580021dfa059c0010e9d02be000878c815b00043c040ab80021dd2054c0010f0d0286000875e813f00043ce409b80021e9a04cc0010f2d0256000874c812300043c9408b80021d72042c0010e9501e600086cc80e700043c2407180021ea2036c0010eb1011e6b4844f0ad500e619c80388087003c5c540258086003c1128025082601b418884b9092e011c10f808502a5009611383b100e601c4012806d001e01a424d83c9079a0f0c18e80b9022a139c0418ba680e3010c29684e509d201fc1fd406d879a089c1e480b080d3003c25c406581c21a8a031c0771c39009e10981c7004d0096007802480c3003c34c4043801e01b2020c00f093900ee1018098805710c421a806a804f021c38783ef0b05008e058804480372e643704017850201c2008c0090022005c1b587b6802f005c1e58091002e1e241438795002200241e581290576118c032807314e5005e1438009002e045400880ad0822006c43d873712c1006e2088733009a0aec05c401180120f24008804b06d21e22008c00f0792012c1e68287022a002438e846501622aa41b4854a8013004443c800912ba207404a82b9007d002640e802900021ecc03182871376006c00489bd0b0a004443c81910a2236b200dc28112e5002640e828112e6047c165800100521ecc031801110f206441e483c3009626dc1af8143014601e405b8008802300fc1e583cd005200444ae81a7000208a43d9804b013626f41a582bb1bd617d42f0804b00021ecc40e806303aa06e41af83c501a100461e68129005200043d9804b013626f41a5801115b60ad44be8c97008220740318a2a8023000c000803b069600a43d980111496018c40e4011805206a40008cf906960914114804b02b21ecc3a08743050220740b7897300c60f1451d86bf136e131c06c8213151e2a2c52b80e9061206f467e400f80360f240078cf10002006c00883a3009e08a417382850786028a008c01b079a00040078cf10636009c00883c306de08a40118043022a0a04051802a808702c40398043146e19040e982210761010e10c80fd0085008e058807300ca14440118a288037003c00d81290746340c000833d04521774030401b8036003c67f401b801e340c094802700020e941e5834300d20a0400d84010452013c0f88da1073a022a00dc001001e04a41e5833d1a0608a42ee801b005718d4027401b801e04a4000833d074a01cc013804f045209bc1cb85dd003600aa034c073022a00b432e801786d6152a007c011096e003c23a84790aca13e40d18236801f005c0078cf7000200441b7802700e608940278e1d0b4603346d0825500d21b4404f83670edd027e1b3874f0efe1e3c3be8287050215543c683e30f01005e0078cf7000200441b7802700e608942558055000e013c70e85a3019a368412a80690da22234476801712220a1c14081930aaa243c04f8dad11f101a6225848080c3) (q (ReplayFast.packedGroup 5 0x4001803d06d602ba001c00700ee003c5498003152a00240218001050238742ab803280071354003800900ee099c12f8a6700ee00240008e1d000600441b5803c8007001c292869d00ee28e4000800b0006292451c8035048a003c5498407035e174c31185cf0c0a065414082c1058e14dc146858514be1c5452a80051b4600bc1b58d6507b200e2002c0ad000a08c421d84ad083600642e5400b8b72002c082815f027600bc08f8281013d002603b80430012004c00b8007002a387412a82570496292451c80f114cd005e0098043000224b403b8e1d00020094021800f00ee2a4c2ab801589e22a52009c00101a1002e0c8818f002100060058015001e001c03b80010b4e018c0078003003e104c1bc80090d521d42003c519005500060008077042e0854001841306f2002411f80588003003c00080a700ee0c0c0224001810e08540008217002a14640038013008e07bc2be8017050232d200bc4c3002a1464066804e802b003403b801506f2000c209809b0011005600a806b018e003c5d88015802e0054007800b04260c4200bc00f06f21c2400a84130396000c01b800900a6005c01d8bd303f62eca00bc05315a2095c54e4015803e009c0078c4f0b4d004e03a80170011001e00f800b000e052c1e58013094e324c2ee8dd100f61b9a009c00707960072003c0b1000e0cfc2ee40078052013c05f805d001e019431b80130e7a001a009c0130542016a009c215001500460598011010a004c036802300860034050804b0116161c15f89650d561a5c06584d70862068408840138782010c008808500aa02c4059804b001e0274011800d011602542198af68023008c1e5836500a900260068043002600240208015079604540084013802600342d2401386d6004c020809080270dac02180c30a3203141e5803f022a019a008c03100ce0082006c011050e00341e5811500ee00b2006c52f00860a1c6838077001a00440078049078a004c06c801f009a020400d84ed04a6024a026c44d18ad004e27380130c7501260078115079e02c427383af0099003603b828700863874006807101220aec039400d86d6005400682bb007900ae21b802a8087012403b8043079a0454016c03f00590126024836500110136320833706720ea2024c043079a045402480770059010e1e483c300860072014c02906d60d84055404b8142118c011404987920122015c02b0051010e00582810145001e003805e8083001c046403f800e025a008c0070021002600380088053001c014403d800e00fa019c007007900c6003865c803b001c00e4025800e102a011c0070191008600389688033) (ReplayFast.packedGroup 0 0xd0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18608 : (runProg 6 (evenMask 217) (s18608,get4 s18608 0) p18608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h76 h84 h86 h88 h94 h96 h98 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112) u128 128)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have good : Claims4 f s18608 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4984 u76 76) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,(R Z6547 u98 98),Z1095,Z1095⟩,⟨(R u49 Z2545 49),(R (R Z7745 u98 98) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3540⟩,⟨⟨(R u1 Z213 1),Z5184,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R Z6847 u98 98),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,(R Z2801 u86 86),Z3828⟩,⟨⟨Z466,(R Z5351 u86 86),Z466,Z466⟩,⟨(R u36 Z1834 36),Z7047,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u63 Z3025 63),(R Z4246 u84 84)⟩,⟨⟨(R u15 Z735 15),Z5793,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2135,Z7264,Z2135,Z2135⟩,(R u127 Z3257 127),(R Z4786 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5041 u76 76) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1181 u95 95),(R Z6721 u98 98),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u113 Z2633 113),Z3598⟩,⟨⟨Z272,(R Z5221 u84 84),Z272,Z272⟩,⟨Z1493,(R Z6891 u98 98),Z1493,Z1493⟩,(R u127 Z2847 127),Z3866⟩,⟨⟨(R u15 Z519 15),(R (R Z5402 u86 86) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1920,(R Z7097 u98 98),Z1920,Z1920⟩,(R Z3093 u28 28),Z4322⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2241 u111 111),(R Z7356 u98 98),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3385,(R Z4869 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5073 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1286,Z6749,Z1286,Z1286⟩,(R u49 Z2707 49),Z3694⟩,⟨⟨(R u15 Z320 15),(R Z5282 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1521 u32 32),(R Z6929 u116 116),(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u49 Z2932 49),Z3978⟩,⟨⟨(R u15 Z621 15),(R Z5489 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1960,(R Z7136 u98 98),Z1960,Z1960⟩,(R u127 Z3154 127),(R Z4661 u106 106)⟩,⟨⟨Z937,Z5855,Z937,Z937⟩,⟨(R u112 (R u110 Z2376 110) 112),(R Z7445 u98 98),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3454,Z4896⟩⟩,⟨⟨⟨Z141,Z5113,Z141,Z141⟩,⟨Z1322,Z6791,Z1322,Z1322⟩,Z2767,Z3756⟩,⟨⟨(R u88 Z391 88),(R Z5312 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1765,(R Z6993 u98 98),Z1765,Z1765⟩,Z2989,(R Z4126 u86 86)⟩,⟨⟨(R Z693 u46 46),(R Z5571 u106 106),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z7201,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R Z3203 u46 46),(R Z4751 u84 84)⟩,⟨⟨Z1031,Z6095,Z1031,Z1031⟩,⟨(R u113 Z2527 113),Z7622,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3510,(R (R Z4936 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5021 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R Z6567 u98 98),Z1129,Z1129⟩,⟨(R u49 Z2549 49),(R Z7757 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3559⟩,⟨⟨(R u65 Z227 65),(R (R Z5195 u84 84) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),(R Z6860 u116 116),(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,(R Z2805 u86 86),Z3842⟩,⟨⟨Z478,(R Z5382 u86 86),Z478,Z478⟩,⟨Z1880,(R Z7057 u94 94),Z1880,Z1880⟩,(R u127 Z3049 127),(R Z4262 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z5797 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2156,(R Z7290 u116 116),Z2156,Z2156⟩,(R u63 Z3269 63),(R (R Z4792 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5049 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6728 u116 116),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,Z2652,Z3632⟩,⟨⟨Z286,(R Z5232 u84 84),Z286,Z286⟩,⟨(R (R Z1497 u94 94) u95 95),Z6899,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,Z2855,Z3875⟩,⟨⟨(R u79 Z555 79),(R Z5415 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u40 Z1925 40),(R Z7104 u116 116),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R (R Z3097 u28 28) u44 44),Z4366⟩,⟨⟨Z876,Z5823,Z876,Z876⟩,⟨(R Z2316 u46 46),(R Z7367 u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3397,Z4875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5080 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1294,(R Z6761 u116 116),Z1294,Z1294⟩,(R u113 Z2732 113),Z3706⟩,⟨⟨(R u79 Z334 79),(R Z5287 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6940,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2947 113),Z4014⟩,⟨⟨(R u79 Z646 79),Z5506,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1978 40),Z7150,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3165 127),Z4726⟩,⟨⟨(R Z966 u84 84),Z5867,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z7458 u116 116),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3460,(R Z4913 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5158 u106 106),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1339 u94 94),Z6816,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2774,Z3769⟩,⟨⟨(R u1 Z415 1),(R Z5324 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1813 u100 100),(R Z7000 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3002,Z4138⟩,⟨⟨(R Z697 u46 46),Z5585,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u40 Z2046 40),(R Z7224 u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R (R Z3225 u94 94) u128 128),(R Z4761 u106 106)⟩,⟨⟨(R Z1070 u86 86),(R Z6159 u116 116),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u113 Z2531 113),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3521,(R (R Z4944 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5026 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),(R Z6663 u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2574 113),(R Z7773 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3575⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1454,Z6873,Z1454,Z1454⟩,(R u63 Z2814 63),Z3854⟩,⟨⟨(R Z506 u76 76),(R Z5389 u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1897,Z7067,Z1897,Z1897⟩,(R u127 Z3061 127),(R Z4294 u86 86)⟩,⟨⟨(R u15 Z760 15),Z5802,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2211 u44 44),(R Z7304 u116 116),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3325,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5060 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1248,Z6735,Z1248,Z1248⟩,(R u36 Z2664 36),Z3641⟩,⟨⟨(R Z297 u86 86),(R Z5244 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1507,(R Z6906 u94 94),Z1507,Z1507⟩,(R u40 Z2871 40),Z3879⟩,⟨⟨Z567,Z5429,Z567,Z567⟩,⟨Z1931,(R (R Z7125 u94 94) u116 116),Z1931,Z1931⟩,(R u108 (R u92 Z3113 92) 108),Z4450⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5831,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u110 Z2327 110),(R Z7395 u116 116),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3432,(R Z4884 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5085 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1298,(R Z6768 u94 94),Z1298,Z1298⟩,(R u113 Z2743 113),Z3716⟩,⟨⟨(R u79 Z346 79),(R (R Z5295 u84 84) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6960 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2956 113),(R Z4050 u76 76)⟩,⟨⟨(R u79 Z657 79),Z5553,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2022,Z7173,Z2022,Z2022⟩,Z3182,(R Z4737 u76 76)⟩,⟨⟨Z980,(R Z5987 u94 94),Z980,Z980⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7585 u94 94) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3491,(R (R Z4923 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5164,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1364 u28 28),(R (R Z6836 u94 94) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2778,Z3810⟩,⟨⟨(R u65 Z440 65),(R (R Z5333 u86 86) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z7015,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R Z3014 u106 106),Z4186⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5624,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z2104,(R Z7247 u94 94),Z2104,Z2104⟩,(R u63 Z3235 63),(R Z4770 u84 84)⟩,⟨⟨Z1081,(R Z6311 u98 98),Z1081,Z1081⟩,⟨(R u113 Z2535 113),(R Z7710 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3527,(R Z4957 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5031 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1161 88),Z6714,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u49 Z2598 49),(R Z7841 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3589⟩,⟨⟨Z262,(R (R Z5207 u84 84) u86 86),Z262,Z262⟩,⟨Z1471,Z6885,Z1471,Z1471⟩,(R u127 Z2837 127),Z3861⟩,⟨⟨(R Z510 u106 106),(R Z5395 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1911,Z7074,Z1911,Z1911⟩,Z3071,(R Z4310 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5809,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2218 108),(R (R Z7350 u94 94) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3375,Z4824⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5068 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1268,(R Z6745 u116 116),Z1268,Z1268⟩,Z2700,Z3668⟩,⟨⟨(R u15 Z314 15),(R Z5277 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1517,Z6916,Z1517,Z1517⟩,(R (R (R Z2906 u104 104) u116 116) u128 128),Z3883⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5474 u106 106),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u40 Z1940 40),(R Z7129 u98 98),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u63 Z3140 63),Z4478⟩,⟨⟨Z917,(R Z5845 u106 106),Z917,Z917⟩,⟨(R u110 Z2331 110),(R (R Z7441 u94 94) u116 116),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3437,Z4889⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5095 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1308,(R Z6782 u94 94),Z1308,Z1308⟩,Z2755,Z3735⟩,⟨⟨(R u40 Z366 40),(R Z5305 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6989 u94 94) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2978,(R Z4074 u76 76)⟩,⟨⟨Z671,(R Z5559 u106 106),Z671,Z671⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7192 u98 98),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R Z3198 u46 46),(R Z4746 u76 76)⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R Z6019 u116 116),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u49 Z2518 49),(R Z7595 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3500,(R (R (R Z4930 u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5175 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1371 92),(R Z6840 u98 98),(R u92 Z1371 92),(R u92 Z1371 92)⟩,Z2790,Z3817⟩,⟨⟨(R u65 Z449 65),(R Z5343 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z7036,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,Z3018,(R Z4202 u84 84)⟩,⟨⟨(R u15 Z730 15),Z5674,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2130 u106 106),(R (R Z7254 u98 98) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3244 63),(R Z4781 u84 84)⟩,⟨⟨Z1085,(R (R Z6495 u94 94) u98 98),Z1085,Z1085⟩,⟨Z2541,(R Z7733 u98 98),Z2541,Z2541⟩,Z3534,(R (R Z4972 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4988 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1096,(R (R Z6557 u98 98) u116 116),Z1096,Z1096⟩,⟨(R u49 Z2546 49),(R Z7746 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3543⟩,⟨⟨(R u65 Z221 65),Z5185,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1424 92),(R Z6853 u116 116),(R u92 Z1424 92),(R u92 Z1424 92)⟩,(R Z2802 u86 86),Z3829⟩,⟨⟨Z471,(R Z5354 u86 86),Z471,Z471⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z7050 u116 116),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u63 Z3036 63),(R Z4250 u84 84)⟩,⟨⟨(R u15 Z737 15),Z5794,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2144,Z7270,Z2144,Z2144⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z4787 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5042 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z6722,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,(R u113 Z2634 113),Z3602⟩,⟨⟨Z273,(R Z5226 u84 84),Z273,Z273⟩,⟨(R (R Z1494 u94 94) u95 95),Z6893,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u127 Z2849 127),Z3868⟩,⟨⟨(R u15 Z531 15),(R Z5405 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1922,Z7098,Z1922,Z1922⟩,(R (R Z3094 u28 28) u44 44),(R Z4342 u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5818 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z7359 u98 98) u116 116),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3393,Z4871⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5074 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1287,(R Z6753 u94 94),Z1287,Z1287⟩,(R u49 Z2719 49),Z3697⟩,⟨⟨Z323,(R Z5283 u84 84),Z323,Z323⟩,⟨(R Z1522 u32 32),(R Z6935 u94 94),(R Z1522 u32 32),(R Z1522 u32 32)⟩,(R u113 Z2940 113),(R Z3986 u86 86)⟩,⟨⟨(R u15 Z622 15),(R Z5491 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u110 Z1970 110),(R Z7142 u116 116),(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u127 Z3162 127),(R Z4663 u106 106)⟩,⟨⟨Z940,Z5856,Z940,Z940⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z7447 u98 98),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3455,(R (R Z4904 u76 76) u84 84)⟩⟩,⟨⟨⟨Z158,Z5118,Z158,Z158⟩,⟨(R u92 Z1328 92),Z6792,(R u92 Z1328 92),(R u92 Z1328 92)⟩,Z2768,Z3763⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5318 u86 86),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1808,(R Z6995 u98 98),Z1808,Z1808⟩,Z2990,(R Z4127 u86 86)⟩,⟨⟨(R Z694 u46 46),Z5572,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z7216 u94 94),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u110 Z3209 110),(R Z4752 u86 86)⟩,⟨⟨Z1032,(R Z6129 u98 98),Z1032,Z1032⟩,⟨(R u113 Z2528 113),(R Z7631 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3512,(R (R Z4938 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5022 u76 76) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1150 u24 24),(R Z6591 u116 116),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2550 49),(R (R Z7766 u98 98) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3560⟩,⟨⟨(R u65 Z232 65),(R (R Z5196 u84 84) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,Z6861,Z1447,Z1447⟩,Z2806,Z3845⟩,⟨⟨Z480,(R (R Z5383 u86 86) u106 106),Z480,Z480⟩,⟨Z1892,(R Z7058 u98 98),Z1892,Z1892⟩,(R u127 Z3050 127),(R Z4266 u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z5799 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z7291 u116 116),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3317,(R Z4796 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5057 u84 84) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,Z6729,Z1235,Z1235⟩,Z2654,Z3635⟩,⟨⟨(R Z294 u86 86),(R Z5233 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1499 u95 95),Z6900,(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2859,Z3876⟩,⟨⟨(R u79 Z556 79),(R Z5416 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 Z1927 40),Z7106,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u108 Z3100 108),Z4374⟩,⟨⟨Z877,Z5826,Z877,Z877⟩,⟨(R Z2318 u46 46),Z7371,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3412,(R Z4876 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5081 u86 86) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1295,Z6762,Z1295,Z1295⟩,(R u113 Z2733 113),Z3708⟩,⟨⟨(R u79 Z335 79),(R Z5289 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6943 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2952 113),(R Z4022 u106 106)⟩,⟨⟨(R u79 Z647 79),Z5523,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2015,(R Z7160 u116 116),Z2015,Z2015⟩,(R u127 Z3166 127),(R Z4733 u76 76)⟩,⟨⟨(R Z967 u84 84),Z5868,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u112 (R u110 Z2389 110) 112),(R Z7476 u116 116),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3463,(R (R Z4914 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5159,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1341,(R (R Z6829 u94 94) u98 98),Z1341,Z1341⟩,Z2775,Z3771⟩,⟨⟨(R u1 Z426 1),(R Z5328 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1814 u100 100),(R Z7006 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3009,Z4142⟩,⟨⟨(R u110 Z704 110),Z5586,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R Z7238 u94 94) u98 98),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u63 Z3232 63),Z4762⟩,⟨⟨(R Z1071 u86 86),Z6163,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u113 Z2532 113),(R (R Z7695 u94 94) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3522,(R (R (R Z4945 u76 76) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5027 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1156 88),(R Z6703 u116 116),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u113 Z2576 113),(R Z7795 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3577⟩,⟨⟨(R u65 Z239 65),(R (R Z5202 u84 84) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1464,(R Z6881 u116 116),Z1464,Z1464⟩,(R u63 Z2815 63),Z3858⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5390 u86 86) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1899,Z7069,Z1899,Z1899⟩,(R u127 Z3062 127),(R Z4302 u86 86)⟩,⟨⟨(R u15 Z763 15),Z5805,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2212 u44 44),Z7305,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3326,Z4817⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5064 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1259,(R Z6737 u94 94),Z1259,Z1259⟩,Z2665,Z3661⟩,⟨⟨(R Z298 u86 86),(R Z5246 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1508,(R Z6907 u98 98),Z1508,Z1508⟩,(R u40 Z2873 40),Z3880⟩,⟨⟨Z576,(R Z5436 u106 106),Z576,Z576⟩,⟨Z1934,(R Z7126 u94 94),Z1934,Z1934⟩,Z3124,Z4458⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5838 u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u110 Z2328 110),(R Z7412 u94 94),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3433,(R Z4886 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5086 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1305,(R Z6769 u98 98),Z1305,Z1305⟩,(R u113 Z2744 113),Z3718⟩,⟨⟨Z353,(R (R Z5296 u84 84) u106 106),Z353,Z353⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6961 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2958 113),(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u79 Z658 79),Z5556,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7177 u94 94),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3188,(R Z4742 u76 76)⟩,⟨⟨Z986,(R Z5991 u98 98),Z986,Z986⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7586 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3493,(R (R Z4925 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z5166,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1366 u28 28),(R Z6837 u94 94),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2779,Z3813⟩,⟨⟨(R u65 Z441 65),(R Z5337 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u36 Z1821 36),(R Z7024 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z3015 u106 106),(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u15 Z726 15),(R Z5635 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2107,(R Z7248 u98 98),Z2107,Z2107⟩,(R u63 Z3239 63),(R Z4775 u84 84)⟩,⟨⟨Z1082,(R Z6339 u116 116),Z1082,Z1082⟩,⟨(R u113 Z2536 113),(R (R Z7730 u94 94) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3528,(R (R Z4959 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5037 u76 76) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1162 88),Z6715,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u49 Z2607 49),(R Z7852 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3591⟩,⟨⟨Z263,(R Z5208 u84 84),Z263,Z263⟩,⟨Z1490,Z6886,Z1490,Z1490⟩,(R u127 Z2840 127),Z3862⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5396 u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1912,Z7076,Z1912,Z1912⟩,Z3073,(R Z4311 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5814,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2219 108),(R Z7351 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3376,Z4825⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5070 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1282,Z6746,Z1282,Z1282⟩,(R u49 Z2701 49),Z3689⟩,⟨⟨(R u15 Z315 15),(R (R Z5278 u84 84) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1518,Z6917,Z1518,Z1518⟩,Z2912,Z3885⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5480,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1943,(R Z7131 u98 98),Z1943,Z1943⟩,(R u127 Z3151 127),Z4502⟩,⟨⟨Z922,(R Z5850 u106 106),Z922,Z922⟩,⟨Z2340,(R Z7442 u94 94),Z2340,Z2340⟩,Z3439,Z4892⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5106,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1316 92),(R Z6783 u98 98),(R u92 Z1316 92),(R u92 Z1316 92)⟩,Z2756,Z3737⟩,⟨⟨(R Z374 u24 24),(R Z5306 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6990 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2981,(R Z4114 u76 76)⟩,⟨⟨Z676,Z5564,Z676,Z676⟩,⟨(R u40 (R u36 Z2031 36) 40),Z7196,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,(R Z3200 u46 46),(R Z4748 u76 76)⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R Z6061 u98 98),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u49 Z2524 49),(R Z7596 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3503,(R (R Z4932 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5177 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1375 92),(R Z6842 u98 98),(R u92 Z1375 92),(R u92 Z1375 92)⟩,Z2791,Z3823⟩,⟨⟨(R u65 Z450 65),(R Z5344 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u36 Z1828 36),(R Z7042 u94 94),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 Z3019 63),(R Z4206 u84 84)⟩,⟨⟨(R u15 Z731 15),Z5678,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2131 u106 106),(R Z7255 u98 98),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3247 63),(R Z4782 u84 84)⟩,⟨⟨Z1086,(R Z6527 u94 94),Z1086,Z1086⟩,⟨(R u49 Z2542 49),(R (R Z7738 u98 98) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536,(R Z4976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4993 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u24 24),(R (R Z6559 u98 98) u116 116),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u49 Z2547 49),(R Z7747 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3553⟩,⟨⟨(R u65 Z225 65),Z5191,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z6855,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,(R Z2803 u86 86),Z3830⟩,⟨⟨Z472,(R Z5360 u86 86),Z472,Z472⟩,⟨Z1871,Z7052,Z1871,Z1871⟩,(R u63 Z3037 63),(R Z4254 u86 86)⟩,⟨⟨(R u15 Z741 15),Z5795,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2145,(R Z7280 u116 116),Z2145,Z2145⟩,(R u63 Z3265 63),(R Z4790 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5044 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z6723,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,(R u113 Z2635 113),Z3613⟩,⟨⟨Z275,(R Z5227 u84 84),Z275,Z275⟩,⟨(R (R Z1495 u94 94) u95 95),Z6895,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u127 Z2850 127),Z3873⟩,⟨⟨(R u79 Z550 79),(R Z5409 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1923,Z7099,Z1923,Z1923⟩,(R (R Z3095 u28 28) u44 44),Z4358⟩,⟨⟨Z864,(R Z5820 u106 106),Z864,Z864⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R Z7360 u98 98),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,Z3394,Z4873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5075 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1288,(R Z6754 u98 98),Z1288,Z1288⟩,(R u113 Z2727 113),Z3701⟩,⟨⟨(R u79 Z328 79),(R Z5284 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1525,(R Z6936 u98 98),Z1525,Z1525⟩,(R u113 Z2943 113),Z3990⟩,⟨⟨(R u15 Z634 15),(R Z5492 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1973 u98 98) u104 104),Z7144,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u127 Z3163 127),Z4698⟩,⟨⟨(R Z964 u84 84),Z5861,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R (R Z7450 u98 98) u116 116),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3456,(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5129,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u92 Z1329 92),(R Z6808 u98 98),(R u92 Z1329 92),(R u92 Z1329 92)⟩,Z2769,Z3765⟩,⟨⟨Z406,(R Z5319 u86 86),Z406,Z406⟩,⟨Z1809,(R (R Z6998 u98 98) u116 116),Z1809,Z1809⟩,Z2992,Z4130⟩,⟨⟨(R Z695 u46 46),Z5579,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z7217 u98 98),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,(R u110 Z3211 110),Z4754⟩,⟨⟨Z1046,(R Z6131 u98 98),Z1046,Z1046⟩,⟨(R u113 Z2529 113),(R (R Z7688 u94 94) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3515,(R (R Z4939 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5023 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1151 u24 24),(R Z6619 u116 116),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u49 Z2551 49),(R (R Z7767 u98 98) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3561⟩,⟨⟨(R u65 Z233 65),(R (R Z5199 u84 84) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1452,Z6862,Z1452,Z1452⟩,(R u63 Z2808 63),Z3847⟩,⟨⟨Z483,(R Z5387 u86 86),Z483,Z483⟩,⟨Z1893,Z7062,Z1893,Z1893⟩,(R u127 Z3051 127),(R Z4278 u86 86)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z5800 u106 106),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7296 u94 94),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3319,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5058 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1236,Z6730,Z1236,Z1236⟩,(R u36 Z2655 36),Z3637⟩,⟨⟨Z295,(R Z5234 u84 84),Z295,Z295⟩,⟨Z1505,Z6901,Z1505,Z1505⟩,(R u40 Z2862 40),Z3877⟩,⟨⟨(R u79 Z557 79),(R Z5417 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u40 Z1928 40),(R (R Z7118 u94 94) u98 98),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u92 Z3101 92),Z4418⟩,⟨⟨Z888,Z5827,Z888,Z888⟩,⟨(R Z2319 u46 46),(R Z7385 u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3418,Z4880⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5082 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1296,Z6764,Z1296,Z1296⟩,(R u113 Z2738 113),Z3710⟩,⟨⟨(R u79 Z341 79),(R Z5291 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6944,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2953 113),Z4039⟩,⟨⟨(R u79 Z648 79),Z5551,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2016,(R Z7170 u116 116),Z2016,Z2016⟩,Z3175,(R (R Z4734 u76 76) u84 84)⟩,⟨⟨Z973,Z5967,Z973,Z973⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z7486 u116 116),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3465,(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5162,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1356,(R Z6830 u94 94),Z1356,Z1356⟩,Z2776,Z3773⟩,⟨⟨(R u65 Z434 65),(R Z5331 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1815 u100 100),(R Z7013 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3012 u106 106),Z4154⟩,⟨⟨(R u110 Z706 110),Z5589,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R u40 Z2054 40) u48 48),(R (R Z7245 u94 94) u116 116),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,(R u63 Z3233 63),Z4766⟩,⟨⟨(R Z1072 u86 86),(R Z6195 u98 98),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u113 Z2533 113),(R (R Z7702 u94 94) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3524,(R (R Z4949 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5028 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1158 88),(R Z6707 u116 116),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u49 Z2596 49),Z7817,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3578⟩,⟨⟨Z247,(R (R Z5205 u84 84) u86 86),Z247,Z247⟩,⟨Z1465,(R Z6882 u116 116),Z1465,Z1465⟩,(R u63 Z2826 63),Z3859⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5392 u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1900,(R Z7071 u94 94),Z1900,Z1900⟩,(R u127 Z3063 127),(R Z4306 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5806,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2214 u44 44),(R Z7321 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3328,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5065 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1260,(R Z6738 u98 98),Z1260,Z1260⟩,(R u36 Z2666 36),Z3663⟩,⟨⟨(R Z299 u86 86),(R Z5249 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1509,Z6911,Z1509,Z1509⟩,(R Z2881 u24 24),Z3881⟩,⟨⟨(R Z587 u44 44),Z5445,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u40 Z1936 40),(R Z7127 u94 94),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u63 Z3127 63),Z4462⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5840 u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u110 Z2329 110),Z7421,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3434,(R Z4887 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5087 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1306,(R Z6776 u116 116),Z1306,Z1306⟩,(R u113 Z2745 113),Z3722⟩,⟨⟨(R u40 Z357 40),(R (R Z5297 u84 84) u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6969,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2965,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u79 Z660 79),Z5557,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7186,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3190,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R (R Z991 u24 24) u28 28),Z5995,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7587 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3495,(R (R Z4928 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z5169,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u92 Z1369 92),(R Z6838 u94 94),(R u92 Z1369 92),(R u92 Z1369 92)⟩,Z2781,Z3814⟩,⟨⟨(R u65 Z446 65),(R Z5338 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u36 Z1822 36),Z7026,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z3016 u106 106),(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R u15 Z727 15),Z5644,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2108,(R Z7249 u98 98),Z2108,Z2108⟩,(R u63 Z3241 63),(R Z4776 u84 84)⟩,⟨⟨Z1083,(R Z6411 u98 98),Z1083,Z1083⟩,⟨(R u113 Z2538 113),(R (R Z7731 u94 94) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3530,(R Z4963 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5039 u76 76) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,Z6716,Z1168,Z1168⟩,(R u49 Z2610 49),Z3593⟩,⟨⟨Z267,(R Z5214 u84 84),Z267,Z267⟩,⟨Z1491,Z6888,Z1491,Z1491⟩,(R u127 Z2841 127),Z3863⟩,⟨⟨Z512,(R (R Z5398 u86 86) u106 106),Z512,Z512⟩,⟨Z1918,(R Z7079 u116 116),Z1918,Z1918⟩,Z3082,Z4314⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5815,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 Z2223 108),(R Z7352 u94 94),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3378,(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5071 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1283,Z6747,Z1283,Z1283⟩,(R u49 Z2705 49),Z3690⟩,⟨⟨(R u15 Z317 15),(R Z5279 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1519,(R Z6921 u94 94),Z1519,Z1519⟩,(R u49 Z2920 49),Z3886⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5481 u106 106),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u110 Z1958 110),(R (R Z7134 u98 98) u116 116),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u127 Z3152 127),Z4506⟩,⟨⟨Z925,(R Z5851 u106 106),Z925,Z925⟩,⟨Z2341,(R Z7443 u94 94),Z2341,Z2341⟩,Z3451,Z4893⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5108 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1317 92),Z6784,(R u92 Z1317 92),(R u92 Z1317 92)⟩,Z2763,Z3739⟩,⟨⟨(R u88 Z382 88),(R Z5310 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u36 Z1723 36),(R Z6991 u94 94),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2984,(R Z4122 u84 84)⟩,⟨⟨Z679,(R Z5569 u106 106),Z679,Z679⟩,⟨(R u40 Z2033 40),(R Z7199 u116 116),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R Z3201 u46 46),(R Z4749 u76 76)⟩,⟨⟨Z1023,(R Z6063 u98 98),Z1023,Z1023⟩,⟨(R u113 Z2525 113),Z7604,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3506,(R (R Z4934 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5178,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1376 92),(R (R Z6845 u98 98) u116 116),(R u92 Z1376 92),(R u92 Z1376 92)⟩,Z2793,Z3826⟩,⟨⟨(R u65 Z452 65),(R (R Z5345 u86 86) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z7043 u98 98),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R u63 Z3023 63),(R Z4234 u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z5690 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2133 u106 106),(R Z7256 u98 98),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3253 127),(R Z4784 u86 86)⟩,⟨⟨Z1093,(R Z6535 u98 98),Z1093,Z1093⟩,⟨(R u49 Z2543 49),(R Z7739 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3538,(R Z4977 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4995 u76 76) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1102 u24 24),(R Z6563 u98 98),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u49 Z2548 49),(R (R Z7756 u98 98) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3557⟩,⟨⟨(R u65 Z226 65),(R (R Z5194 u84 84) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z6857,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,(R Z2804 u86 86),Z3832⟩,⟨⟨Z475,(R Z5362 u86 86),Z475,Z475⟩,⟨Z1873,Z7053,Z1873,Z1873⟩,(R u127 Z3045 127),(R Z4258 u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z5796 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2146,Z7282,Z2146,Z2146⟩,(R u63 Z3266 63),(R Z4791 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z5048 u76 76),Z35,Z35⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6725,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,(R u113 Z2636 113),Z3620⟩,⟨⟨Z284,(R Z5230 u84 84),Z284,Z284⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6898 u116 116),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u127 Z2852 127),Z3874⟩,⟨⟨(R u79 Z551 79),(R Z5410 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1924,Z7101,Z1924,Z1924⟩,(R (R Z3096 u28 28) u44 44),Z4362⟩,⟨⟨Z875,(R Z5821 u106 106),Z875,Z875⟩,⟨Z2295,(R Z7361 u98 98),Z2295,Z2295⟩,Z3395,Z4874⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5079 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1293,Z6755,Z1293,Z1293⟩,(R u113 Z2731 113),Z3703⟩,⟨⟨(R u79 Z331 79),(R (R Z5285 u84 84) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1526 u32 32),Z6937,(R Z1526 u32 32),(R Z1526 u32 32)⟩,(R u113 Z2946 113),Z4002⟩,⟨⟨(R u79 Z645 79),(R Z5493 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1977,(R Z7149 u116 116),Z1977,Z1977⟩,(R u127 Z3164 127),Z4702⟩,⟨⟨(R Z965 u84 84),Z5866,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u110 Z2384 110),(R Z7451 u98 98),(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3458,(R Z4912 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5157,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u92 Z1330 92),(R Z6815 u116 116),(R u92 Z1330 92),(R u92 Z1330 92)⟩,Z2773,Z3767⟩,⟨⟨(R u1 Z414 1),(R (R Z5320 u86 86) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1812 u100 100),(R Z6999 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2998,Z4134⟩,⟨⟨(R Z696 u46 46),Z5584,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u40 (R u36 Z2043 36) 40),Z7218,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,(R u110 Z3220 110),Z4759⟩,⟨⟨Z1048,Z6147,Z1048,Z1048⟩,⟨(R u113 Z2530 113),(R (R Z7689 u94 94) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3517,(R (R Z4943 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5024 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),Z6623,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2572 113),(R Z7768 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3572⟩,⟨⟨(R u65 Z237 65),(R (R Z5200 u84 84) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1453,Z6872,Z1453,Z1453⟩,(R u63 Z2811 63),Z3848⟩,⟨⟨Z484,(R Z5388 u86 86),Z484,Z484⟩,⟨Z1894,(R Z7065 u116 116),Z1894,Z1894⟩,(R u127 Z3056 127),(R Z4290 u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z5801 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7297 u98 98),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3324,(R Z4798 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5059 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1247,Z6733,Z1247,Z1247⟩,Z2656,Z3639⟩,⟨⟨(R Z296 u86 86),(R Z5238 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1506,Z6902,Z1506,Z1506⟩,Z2870,Z3878⟩,⟨⟨(R Z562 u76 76),(R Z5424 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1930,(R Z7119 u94 94),Z1930,Z1930⟩,(R u108 (R u92 Z3107 92) 108),Z4422⟩,⟨⟨Z889,Z5830,Z889,Z889⟩,⟨(R u110 Z2326 110),Z7387,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3420,(R Z4883 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5083 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1297,Z6766,Z1297,Z1297⟩,(R u113 Z2739 113),Z3713⟩,⟨⟨(R u79 Z344 79),(R (R Z5293 u84 84) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6945,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2955 113),Z4046⟩,⟨⟨(R u79 Z656 79),(R Z5552 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2019,(R Z7171 u116 116),Z2019,Z2019⟩,Z3177,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨Z974,(R Z5985 u94 94),Z974,Z974⟩,⟨(R u110 (R Z2399 u106 106) 110),Z7488,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,Z3488,(R (R (R Z4921 u76 76) u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5163,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1363 u28 28),(R Z6831 u94 94),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2777,Z3774⟩,⟨⟨(R u65 Z437 65),(R Z5332 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1817,Z7014,Z1817,Z1817⟩,Z3013,Z4178⟩,⟨⟨(R u110 Z715 110),(R Z5618 u106 106),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z2084,(R Z7246 u94 94),Z2084,Z2084⟩,(R u63 Z3234 63),(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R Z1074 u86 86),(R Z6283 u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u113 Z2534 113),(R (R Z7709 u94 94) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3525,(R (R Z4951 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5029 u76 76) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1159 88),Z6713,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u49 Z2597 49),(R Z7840 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3579⟩,⟨⟨Z261,(R (R Z5206 u84 84) u86 86),Z261,Z261⟩,⟨Z1470,Z6884,Z1470,Z1470⟩,(R u127 Z2834 127),Z3860⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5394 u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1905,(R Z7072 u98 98),Z1905,Z1905⟩,Z3068,(R Z4309 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5808,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2217 108),(R (R Z7343 u94 94) u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3372,Z4823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5066 u84 84) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1262,Z6742,Z1262,Z1262⟩,(R u36 Z2667 36),Z3665⟩,⟨⟨(R u15 Z308 15),(R Z5255 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,(R Z6914 u116 116),Z1510,Z1510⟩,(R u88 Z2889 88),Z3882⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5447 u106 106),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u40 Z1937 40),(R Z7128 u98 98),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u63 Z3128 63),Z4466⟩,⟨⟨(R Z915 u86 86),(R Z5844 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u110 Z2330 110),(R (R Z7434 u94 94) u98 98),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3436,(R Z4888 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5093,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z6777,Z1307,Z1307⟩,Z2753,Z3733⟩,⟨⟨(R u40 Z360 40),(R Z5304 u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6982 u94 94) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2977,(R Z4062 u76 76)⟩,⟨⟨Z669,Z5558,Z669,Z669⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7191 u94 94),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3195,(R Z4745 u76 76)⟩,⟨⟨(R (R Z992 u24 24) u28 28),Z6007,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u49 Z2510 49),(R (R Z7594 u98 98) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3496,(R (R Z4929 u76 76) u84 84)⟩⟩,⟨⟨⟨Z194,Z5170,Z194,Z194⟩,⟨(R u92 Z1370 92),(R Z6839 u98 98),(R u92 Z1370 92),(R u92 Z1370 92)⟩,Z2782,Z3816⟩,⟨⟨(R u65 Z447 65),(R Z5339 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z7034 u116 116),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R Z3017 u106 106),(R Z4194 u84 84)⟩,⟨⟨(R u15 Z728 15),Z5650,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2109,(R Z7251 u98 98),Z2109,Z2109⟩,(R u63 Z3242 63),(R (R Z4777 u84 84) u106 106)⟩,⟨⟨Z1084,(R Z6439 u116 116),Z1084,Z1084⟩,⟨(R u113 Z2540 113),(R Z7732 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3531,(R Z4970 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5040 u76 76) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1171,(R Z6720 u94 94),Z1171,Z1171⟩,(R u113 Z2632 113),Z3595⟩,⟨⟨Z270,(R (R Z5215 u84 84) u106 106),Z270,Z270⟩,⟨Z1492,(R Z6890 u94 94),Z1492,Z1492⟩,(R u127 Z2846 127),Z3864⟩,⟨⟨(R u15 Z518 15),(R (R Z5400 u86 86) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1919,(R Z7096 u94 94),Z1919,Z1919⟩,(R Z3092 u44 44),Z4318⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5816,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2224 108),(R Z7354 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3380,Z4868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5072 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1285,Z6748,Z1285,Z1285⟩,(R u49 Z2706 49),Z3692⟩,⟨⟨(R u15 Z318 15),(R Z5280 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1520,(R Z6922 u98 98),Z1520,Z1520⟩,(R u49 Z2921 49),Z3915⟩,⟨⟨Z618,(R Z5488 u106 106),Z618,Z618⟩,⟨(R u110 Z1959 110),(R Z7135 u98 98),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u127 Z3153 127),Z4510⟩,⟨⟨Z926,Z5854,Z926,Z926⟩,⟨(R Z2347 u111 111),(R Z7444 u98 98),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3452,Z4895⟩⟩,⟨⟨⟨Z139,Z5112,Z139,Z139⟩,⟨(R u92 Z1318 92),(R Z6790 u116 116),(R u92 Z1318 92),(R u92 Z1318 92)⟩,Z2764,Z3741⟩,⟨⟨(R u88 Z385 88),(R Z5311 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1737,(R Z6992 u98 98),Z1737,Z1737⟩,Z2987,(R Z4125 u86 86)⟩,⟨⟨Z688,(R Z5570 u106 106),Z688,Z688⟩,⟨(R u40 Z2034 40),Z7200,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R Z3202 u46 46),(R Z4750 u76 76)⟩,⟨⟨Z1025,(R Z6091 u116 116),Z1025,Z1025⟩,⟨(R u113 Z2526 113),(R Z7620 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3508,(R (R Z4935 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5180,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1393 u95 95),(R Z6846 u98 98),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2800,Z3827⟩,⟨⟨Z459,(R Z5349 u86 86),Z459,Z459⟩,⟨(R u40 (R u36 Z1831 36) 40),Z7044,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R u63 Z3024 63),(R Z4242 u84 84)⟩,⟨⟨(R u15 Z734 15),(R Z5789 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2134 u106 106),(R Z7262 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3254 127),(R Z4785 u86 86)⟩,⟨⟨Z1094,(R Z6539 u98 98),Z1094,Z1094⟩,⟨(R u49 Z2544 49),(R Z7740 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3539,(R Z4982 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18608 ok18608)
