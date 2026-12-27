import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 8707854102468317904964) (lf 57349)) (node (lf 1269911) (lf 1080947480969510936) (lf 1269911) (lf 1269911)) (node (lf 128106595147913) (lf 14966423564) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 9003001976861882023948) (lf 1925227) (lf 1925227))) (node (node (lf 9740205143286557491204) (lf 3440975) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129205167022219) (lf 113261375242286) (lf 129205167022219) (lf 129205167022219)) (node (lf 131956429406352) (lf 1044942872669577284) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194345) (lf 9003056024455457079316) (lf 16175194345) (lf 16175194345))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299813) (lf 900822185156345914) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 8117306057544056471560) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515496) (lf 6936741474914936373286) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 981863889644191760) (lf 14429642899) (lf 14429642899)) (node (lf 1548474) (lf 981897974504865868) (lf 1548474) (lf 1548474)) (node (lf 1990891) (lf 8560027917512914272268) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 7231970454783723536440) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597579) (lf 3309861) (lf 129755928952906) (lf 1597579)) (node (lf 15100813465) (lf 100060658843676) (lf 15100813465) (lf 15100813465)) (node (lf 129207314800843) (lf 860288694903832612) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 7748380189865518874644) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3473751) (lf 2885804043) (lf 2885804043)) (node (lf 1351112876378849292) (lf 688180) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 120410953375891) (lf 1062960569982378058) (lf 120410953375891) (lf 120410953375891)) (node (lf 111830139851395719213236274) (lf 6936777502612443775012) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187981) (lf 123151745048604) (lf 1187981) (lf 1187981)) (node (lf 135801968418967) (lf 688204) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057741) (lf 7305757404690416893960) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056315) (lf 111061815083046) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349909) (lf 927820693310636048) (lf 101715631349909) (lf 101715631349909)) (node (lf 680003) (lf 1135030259721961548) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 8560054939110678544396) (lf 15906709733) (lf 15906709733)) (node (lf 2023663) (lf 8707773031077955321912) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 134156257230956) (lf 11074084997)) (node (lf 30239724199943) (lf 1135017065582231580) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551661581) (lf 11409285162) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957302051044) (lf 101165002326036) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42333143932939) (lf 3162467) (lf 42333143932939) (lf 42333143932939)) (node (lf 1974447) (lf 119852807847988) (lf 1974447) (lf 1974447)) (node (lf 12544308438262509879316) (lf 16375513183) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528305913909) (lf 7305757420083579682852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 16912449620) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 120955406614536) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 8707746001783609655338) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 83568521084952) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 105012756471820) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 7305757406889440149516) (lf 6912794663) (lf 6912794663)) (node (lf 17248952545) (lf 108864268189756) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 1908903) (lf 981902372551442460) (lf 1908903) (lf 1908903)) (node (lf 131405532717255) (lf 12819300408) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 9002902902068126203924) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973575) (lf 3506545) (lf 1140973575) (lf 1140973575)) (node (lf 31339638579237) (lf 113261912113206) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978123) (lf 8559919828922833928200) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147447) (lf 8707755005684329529380) (lf 8121147447) (lf 8121147447))) (node (node (lf 10201768082) (lf 8264825971336519286800) (lf 10201768082) (lf 10201768082)) (node (lf 7010609527555859234970) (lf 1135017065582264392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 7748299120674179547148) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 8707709977384637136946) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736230924) (lf 100065759117336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 1044940126038065160) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 7453376395475658784780) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326217) (lf 8117459212916736180292) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 9003074065242245660740) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 95661001654300) (lf 1237135) (lf 1237135)) (node (lf 15638012041) (lf 1062926485121916940) (lf 15638012041) (lf 15638012041)) (node (lf 8255266891) (lf 6567779561946705330196) (lf 8255266891) (lf 8255266891))) (node (node (lf 10268778631) (lf 3162451) (lf 10268778631) (lf 10268778631)) (node (lf 1053944578863022218) (lf 136351119769646) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63227757764691) (lf 1098986074036666436) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175177961) (lf 7231871364596804927524) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 3539325) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1499191) (lf 1008908577555447866) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 7231889363602151653384) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 6936804525309719674918) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7896026202252887867526) (lf 102264245534736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2064573) (lf 119852807913548) (lf 2064573) (lf 2064573)) (node (lf 8929278100447367282850) (lf 6789149493632830849036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007727) (lf 8560136028093227171896) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3309863) (lf 120960372670546) (lf 872488965)) (node (lf 319523) (lf 622620) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 1044940127917113380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722662989) (lf 8707628896098669903892) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 16107044916) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 14093639762) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 97867541135396) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 1597492) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 16107044940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995575837) (lf 8707709954294892953608) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255332411) (lf 134151559610406) (lf 8255332411) (lf 8255332411))) (node (node (lf 828750302635278484) (lf 7896134284241535614992) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1728707) (lf 8265105228598277226574) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 6936777489418304241676) (lf 16443613413) (lf 16443613413)) (node (lf 9445859000902036996286) (lf 120958627840056) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221601413) (lf 3178809) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 119852807847964) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601153036) (lf 1098983323848310826) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 7231970434992514236436) (lf 1957999) (lf 1957999))) (node (node (lf 5167521805) (lf 3342691) (lf 5167521805) (lf 5167521805)) (node (lf 32439284441139) (lf 113255335444532) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038389123694614) (lf 1099008064269221996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 112434676543674628493180980) (lf 8707709969688055742500) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46731190509587) (lf 16913031292) (lf 46731190509587) (lf 46731190509587)) (node (lf 67623924949035) (lf 136354072559706) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 8560280116893024223240) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 129753781469226) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 981886983751221386) (lf 1080947480969052184) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630151028807) (lf 630578720997998600) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257831) (lf 8117414146134136815628) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 115461338054716) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 1351817) (lf 1135030259721961500) (lf 1351817) (lf 1351817)) (node (lf 16174932169) (lf 1044940129259290680) (lf 16174932169) (lf 16174932169)) (node (lf 1974385) (lf 115458653700116) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3277173) (lf 5301723143) (lf 5301723143)) (node (lf 33538661834773) (lf 131953610063926) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 7231790284410349322248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 115459727441956) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 9663905808) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1008916274136907848) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 8707529812508821061644) (lf 942187) (lf 942187)) (node (lf 141304224522429) (lf 9002893911361545863218) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778273) (lf 10201235480) (lf 778273) (lf 778273)) (node (lf 8486430125394151096454) (lf 1098983321566609416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 111060070252556) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440913) (lf 8117477227315245695044) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 127556637229126) (lf 1335429)) (node (lf 1318945) (lf 426012) (lf 1318945) (lf 1318945)) (node (lf 58829174317131) (lf 860280997248581652) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726091) (lf 7305649324896429572116) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 3293523) (lf 13490004101) (lf 13490004101)) (node (lf 7315218469) (lf 963870381587218484) (lf 7315218469) (lf 7315218469)) (node (lf 63227623530515) (lf 1044943972181205062) (lf 63227623530515) (lf 63227623530515)) (node (lf 17248952553) (lf 6936741473815424745508) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 3473791) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 113263120072776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 8707628889501600137224) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283577) (lf 8117414160427787976742) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330320810210796666888) (lf 9664364560) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516143) (lf 981902372551442508) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 8560036924712169029644) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 7748515317645549535288) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 8560280157574954451026) (lf 1409392645)) (node (lf 1368227) (lf 14630469660) (lf 1368227) (lf 1368227)) (node (lf 51132458688581) (lf 860285396771553322) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194637) (lf 7305712375291212873748) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 109956800512052) (lf 11745452175) (lf 11745452175)) (node (lf 51132995624981) (lf 14764728412) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 6936804524210208047140) (lf 16846315699) (lf 16846315699))) (node (node (lf 82814444134824463330082835) (lf 13423370312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 123159127523406) (lf 31339772813337) (lf 31339772813337)) (node (lf 105180088500219139439820828) (lf 8707745983091911983112) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599003) (lf 8707691958588081111082) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 8265123208911926280208) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1008923970718318676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 7231952416195958210572) (lf 16443547813) (lf 16443547813)) (node (lf 8658034801) (lf 9003002001051137835064) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 963883575726948380) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339945998) (lf 945860937054306354) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 7453367392674450538516) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174300680324) (lf 3342697) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816619585683) (lf 119852807913524) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 6789032397843495747592) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 7748515306650433257508) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46731190509573) (lf 684626310076760080) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399648923) (lf 136355548954736) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585337444088922204) (lf 6124985642184786214924) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792886373586534460) (lf 9003074050948594499626) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237020685) (lf 7600842268271616311320) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 860290892048072712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 7305793435686459179020) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 134153036005436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908921) (lf 95662612316206) (lf 1908921) (lf 1908921)) (node (lf 16174932113) (lf 1044940129527726140) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 120956211920916) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3424633) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 900819986669961270) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 9002677715489687502856) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880247) (lf 127554355527716) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659603) (lf 1116971880478375952) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860085) (lf 8043744296414825070664) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 6567779557548658819084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104127525053) (lf 120958225186866) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 188431) (lf 136349643374616) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 882810539720867852) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 115458116829196) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522835) (lf 8117513256112264724548) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 8707854103567829532742) (lf 1335431)) (node (lf 2214797329) (lf 119852807651356) (lf 2214797329) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 12819005460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 8560027921910960783380) (lf 16846250187) (lf 16846250187))) (node (node (lf 7379382255801213173892) (lf 3539285) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4093943821) (lf 981886979388424244) (lf 4093943821) (lf 4093943821)) (node (lf 102158438020456222141603906) (lf 14966931530) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 8117333094534983532580) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 83565232750616) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 131954818023496) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 6936804508817045258248) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284664) (lf 107763280150566) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84122774184073) (lf 131951059927056) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 1117012562409111628) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 7231889365801174908940) (lf 7315693605) (lf 7315693605)) (node (lf 2056439) (lf 9002893914660080746552) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 129757136912476) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 16912449564) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688525) (lf 891817740988891178) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091627) (lf 9002812830075578630164) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1135017065582231604) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 15839256684) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306159701) (lf 8560118002699601379364) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161191059) (lf 1597516) (lf 14161191059) (lf 14161191059)) (node (lf 1405154423445291032) (lf 14630469716) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 138553499295962) (lf 111059801817096) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846250203) (lf 8707709972986590625834) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 10200776728) (lf 3959644179) (lf 3959644179)) (node (lf 125907571875973) (lf 9150593986731289870426) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 8560117989505461846028) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 8117450201319434911804) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 4764803079) (lf 4764803079)) (node (lf 12416508069) (lf 123151745450012) (lf 12416508069) (lf 12416508069)) (node (lf 13893197967) (lf 882810542673657912) (lf 13893197967) (lf 13893197967)) (node (lf 16175194319) (lf 8560172037099036901396) (lf 16175194319) (lf 16175194319))) (node (node (lf 9463480452) (lf 3408241) (lf 9463480452) (lf 9463480452)) (node (lf 1089971177395601554) (lf 1135030259721961524) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553853078) (lf 7453115184498247565320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 138554908754148) (lf 8707745998485074772004) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 83418980840614172431630340) (lf 83572547584016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001394393243) (lf 963880277192048712) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585337444088922144) (lf 6936642381429482881036) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105067180253) (lf 9002839868166017318962) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 927825091356950552) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 909832137216704520) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 8117450174931155845132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 8707908141265799938108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338245) (lf 3375437) (lf 40133315338245) (lf 40133315338245)) (node (lf 3959808043) (lf 1135002771930906670) (lf 3959808043) (lf 3959808043)) (node (lf 16175079569) (lf 945863686705791044) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200706664) (lf 8560280123490093989908) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892706439) (lf 3539321) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 12482871354) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 6936714436824497684488) (lf 138003407855819) (lf 138003407855819)) (node (lf 9150697582724241866934) (lf 8707854084876131860516) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893319) (lf 900799095143563280) (lf 10268893319) (lf 10268893319)) (node (lf 4094074909) (lf 9298239987019668127816) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 7305649320498383061004) (lf 1876163) (lf 1876163)) (node (lf 9445872513899808129212) (lf 8560280139982768406578) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319067) (lf 83568521478168) (lf 1319067) (lf 1319067)) (node (lf 1477237857281687620) (lf 1004413776973873164) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712081641) (lf 129751768203276) (lf 16712081641) (lf 16712081641)) (node (lf 3326229) (lf 127556503011396) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 9003002007648207601732) (lf 90117)) (node (lf 1269903) (lf 1116976278525345816) (lf 1269903) (lf 1269903)) (node (lf 15638012101) (lf 990868890211549196) (lf 15638012101) (lf 15638012101)) (node (lf 8255283307) (lf 8707908114877520871436) (lf 8255283307) (lf 8255283307))) (node (node (lf 9740205143287027277828) (lf 3457359) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 837765199679471754) (lf 11677630510) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131956429357200) (lf 1062957277017636932) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194345) (lf 9003074038853966594068) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143082815497) (lf 3441021) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299797) (lf 900822185693216826) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 8560027915313891016712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 93469628776486) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 1008885487811067920) (lf 12282159239) (lf 12282159239)) (node (lf 16912982202) (lf 1008919572671742028) (lf 16912982202) (lf 16912982202)) (node (lf 1925315) (lf 8707601870102859120652) (lf 1925315) (lf 1925315)) (node (lf 1056879) (lf 7748479288848530505784) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3326245) (lf 134153975529546) (lf 1597587)) (node (lf 15100813457) (lf 12482723868) (lf 15100813457) (lf 15100813457)) (node (lf 120410416439435) (lf 882810541331480612) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 91269397528596) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033287691) (lf 3490135) (lf 5033287691) (lf 5033287691)) (node (lf 1351139264657915916) (lf 14362001460) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1089990970954113218) (lf 1062972121162809418) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 7231925407792333471780) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715081) (lf 11678277678) (lf 10805715081) (lf 10805715081)) (node (lf 135801968320663) (lf 14362001484) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555702301) (lf 7748479262460251439112) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615731) (lf 9002956955159259398182) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715094446217) (lf 79170474967056) (lf 101715094446217) (lf 101715094446217)) (node (lf 1614019) (lf 1135043453861691468) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8707628891700623392780) (lf 16443580645) (lf 16443580645)) (node (lf 2023615) (lf 115461069619256) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 8707908158857985982556) (lf 13221568645)) (node (lf 56628540137479) (lf 113254932774940) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468941) (lf 990896932791222314) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554573168874) (lf 8117396136133673811988) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 15944059559941) (lf 3195235) (lf 15944059559941) (lf 15944059559941)) (node (lf 1974417) (lf 123151745384500) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 1062970465587028060) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 103365099356196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161436819) (lf 16107724912) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475160) (lf 123159664394326) (lf 136351858475160) (lf 136351858475160)) (node (lf 778327) (lf 127552476479496) (lf 778327) (lf 778327)) (node (lf 68727732084845) (lf 8560181056392919564330) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 963853888912588824) (lf 12550627467) (lf 12550627467)) (node (lf 125357547602052) (lf 107764958093380) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 7453331359479384997900) (lf 16040927463) (lf 16040927463)) (node (lf 1157563659344281824) (lf 8560181066288524214332) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 12416508041) (lf 1008923970718318620) (lf 12416508041) (lf 12416508041)) (node (lf 131405532717199) (lf 12348809272) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 111060607123476) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3539313) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 12214501430) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398212635) (lf 8707493781512778776584) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986896951) (lf 9002902910864219226148) (lf 7986896951) (lf 7986896951))) (node (node (lf 83572884127876) (lf 8855121781696298680336) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227824150620029098) (lf 7896134315027861192776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 81373255860236) (lf 942181) (lf 942181)) (node (lf 141304224719037) (lf 9002857882564526833714) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270363) (lf 109961363914776) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 1044909887320743944) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044872) (lf 108861046964236) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326221) (lf 8707755023276515573828) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 8707773038774536716358) (lf 1106053)) (node (lf 1564823) (lf 11677319196) (lf 1564823) (lf 1564823)) (node (lf 1044945627757707400) (lf 1062972117002059788) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 6789140490831622602772) (lf 7181262891) (lf 7181262891))) (node (node (lf 13490004103) (lf 3195219) (lf 13490004103) (lf 13490004103)) (node (lf 8633913991695749628042) (lf 138550143057966) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834460741651) (lf 13289119814) (lf 47834460741651) (lf 47834460741651)) (node (lf 17248952557) (lf 91270471270436) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 3359103) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 7896134307331279798330) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 7305676339897124077576) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554745) (lf 101166210285606) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1253401) (lf 109960827043856) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 123151745450060) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 6936723446222775697420) (lf 1876069) (lf 1876069)) (node (lf 1007711) (lf 8707709980683172020280) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 127557442535506) (lf 1409359877)) (node (lf 352291) (lf 13825064988) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 1098983323445657636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194661) (lf 6789203541226405904404) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 3539291) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 16643981364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 1062964968028889170) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 8560090981101837107236) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 5637570595) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 16643981388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 7748515291257270468616) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 6936777505910978658346) (lf 8255135803) (lf 8255135803))) (node (node (lf 828746454143238280) (lf 8043708236831480463376) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 9298122896727891165262) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 97865930522636) (lf 15906676933) (lf 15906676933)) (node (lf 8658067577) (lf 127555697705016) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 123151745384476) (lf 12282355879) (lf 12282355879)) (node (lf 12249124504285601103884) (lf 860288695843356722) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211051) (lf 103364025614356) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143932933) (lf 3178857) (lf 42333143932933) (lf 42333143932933)) (node (lf 63225878437907) (lf 981897974504865844) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 5460866824533992112136) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187076642734132) (lf 9002857874867945439268) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29139004497941) (lf 109956800512035) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 131956428636256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 9003001974662858768392) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 134151828045866) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 1116976278524887064) (lf 15944730714125) (lf 15944730714125)) (node (lf 43435608825863) (lf 860277697908342792) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040911047) (lf 8560136003903971360780) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 120958896275516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 11208417415) (lf 11208417415)) (node (lf 1908901) (lf 1135043453861691420) (lf 1908901) (lf 1908901)) (node (lf 13893181585) (lf 891817742196850748) (lf 13893181585) (lf 13893181585)) (node (lf 62129856946281) (lf 8117513229723985657876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 3309941) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 136351656640566) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357895706) (lf 7748299118475156291592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 8117513238520078680100) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 900799095143366672) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 1080973869248577608) (lf 1548349) (lf 1548349)) (node (lf 876579) (lf 9002677717688710758412) (lf 876579) (lf 876579)) (node (lf 139104664527069) (lf 108863597101106) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221207) (lf 119856968712216) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 860268902083624972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 8117477196528920117260) (lf 16712016103) (lf 16712016103)) (node (lf 3457297) (lf 8707773037675025088580) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 129755660517446) (lf 1597573)) (node (lf 2214830105) (lf 109955995041820) (lf 2214830105) (lf 2214830105)) (node (lf 58829979623499) (lf 860285395295158292) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726059) (lf 7748371182666264117268) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268844169) (lf 3342675) (lf 10268844169) (lf 10268844169)) (node (lf 4093992973) (lf 12482723892) (lf 4093992973) (lf 4093992973)) (node (lf 50033618214931) (lf 1062958370959122502) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974505) (lf 7231889378995314442276) (lf 1974505) (lf 1974505))) (node (node (lf 9731956873) (lf 3506559) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957927) (lf 13422461000) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294605) (lf 97865662087176) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956185273) (lf 8707709970787567370278) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345598996) (lf 117657408552976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564859) (lf 1008923970718318668) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 8707610877302113878028) (lf 7047258149) (lf 7047258149)) (node (lf 2105591) (lf 107764488110136) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3506477) (lf 9003002015344788996178) (lf 2483134469)) (node (lf 1400995) (lf 15033171996) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 860288695306485802) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501029) (lf 97866467393556) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476885643) (lf 3375457) (lf 11476885643) (lf 11476885643)) (node (lf 16040452267) (lf 963880277192015924) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158341) (lf 14967079004) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 7231952429390097743908) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 622627) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 136353267253326) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 9002893888271801679880) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 7231970447087142141994) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378251) (lf 783709901133414424) (lf 1946378251) (lf 1946378251)) (node (lf 97926681079912863791333380) (lf 1008926169741606996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 7305739392490930634764) (lf 15369543845) (lf 15369543845)) (node (lf 8658034785) (lf 7305793462074738245692) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 981897974504865820) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339913230) (lf 12819251250) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 7748515297854340235284) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174300680324) (lf 3244397) (lf 79174300680324) (lf 79174300680324)) (node (lf 133603213631667) (lf 131948912214068) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 6936606350433440595976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135043461982863588) (lf 107763145932836) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46732801187861) (lf 6420151563962208682000) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 138554572243056) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585320401457348640) (lf 6272559594774731063308) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245805) (lf 6936804531906789441586) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569877) (lf 10200973336) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 882810539452432392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 7453367388276404027404) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 8560280145480326545468) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (node (lf 1908873) (lf 927837185984856110) (lf 1908873) (lf 1908873)) (node (lf 16175079625) (lf 891820491177246788) (lf 16175079625) (lf 16175079625)) (node (lf 1657386792662171752) (lf 127553281785876) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 1008906378532192310) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139083) (lf 6272631650169745866760) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781975) (lf 129753378816036) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175943) (lf 95667175669776) (lf 3691175943) (lf 3691175943)) (node (lf 4094124061) (lf 8265105225299742343240) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 6789140486433576091660) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 127555295051826) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778263) (lf 138548666662936) (lf 778263) (lf 778263)) (node (lf 40136939708425) (lf 882782499154460684) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016101) (lf 9002956940865608237068) (lf 16712016101) (lf 16712016101)) (node (lf 3178773) (lf 8560235113882099269700) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 8707908146763358076998) (lf 1597575)) (node (lf 6509830169) (lf 123151745187868) (lf 6509830169) (lf 6509830169)) (node (lf 99740291179273090748661770) (lf 9932890132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 8707601874500905631764) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 7315365925) (lf 13422362676) (lf 7315365925) (lf 7315365925)) (node (lf 102157552558725185994768402) (lf 990902975072010314) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 8560054952304818077732) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 10939990040) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 136352864600136) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555767885) (lf 101164197019656) (lf 53332555767885) (lf 53332555767885)) (node (lf 1121531563521933496) (lf 9002893904764476096550) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715094462613) (lf 136349106503696) (lf 101715094462613) (lf 101715094462613)) (node (lf 565315) (lf 1135026961187029068) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 7305676342096147333132) (lf 7852564549) (lf 7852564549)) (node (lf 2056431) (lf 108863999754296) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 134155183489116) (lf 4630814725)) (node (lf 15369281669) (lf 109956800512028) (lf 15369281669) (lf 15369281669)) (node (lf 59928551710733) (lf 909832139498405930) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091621) (lf 6936804515414115024916) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 113254932774964) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 15838576735) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 8707691955289546227748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 15033172052) (lf 12416639129) (lf 12416639129)) (node (lf 16913244378) (lf 115457848393736) (lf 16913244378) (lf 16913244378)) (node (lf 16846250171) (lf 9002857878166480322602) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107127827) (lf 900803493189877784) (lf 6107127827) (lf 6107127827)) (node (lf 125357748953282) (lf 9298167939321234718810) (lf 125357748953282) (lf 125357748953282)) (node (lf 7047274535) (lf 8707691942095406694412) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 8560172059089269456956) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 15637733541) (lf 131948912214044) (lf 15637733541) (lf 15637733541)) (node (lf 16040714439) (lf 882806688410271800) (lf 16040714439) (lf 16040714439)) (node (lf 16175194287) (lf 8707745989688981749780) (lf 16175194287) (lf 16175194287))) (node (node (lf 9664831620) (lf 3441009) (lf 9664831620) (lf 9664831620)) (node (lf 1089973376418857106) (lf 1135039055815114804) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 7748263089678137262088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555110105316) (lf 9002893903664964468772) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 83418980840616371454885892) (lf 7600743184681767469072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 1008916274136842312) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821469) (lf 7231790286609372577804) (lf 17248821469) (lf 17248821469)) (node (lf 139105067180221) (lf 7231970451485188653106) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736280084) (lf 981868287690702872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113812943986823) (lf 945860934235734024) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642341) (lf 8560172032700990390284) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178761) (lf 9003074060844199149628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532267569981440010) (lf 100067235512366) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429406408) (lf 13154902084) (lf 131956429406408) (lf 131956429406408)) (node (lf 132507192107241) (lf 8707854076080038838292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 3187075) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 12482936890) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 7231862342004387381256) (lf 120410684874907) (lf 120410684874907)) (node (lf 2039929) (lf 8707908128071660404772) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 79169937899536) (lf 12282175639) (lf 12282175639)) (node (lf 8389107765) (lf 9298276015816687157320) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 7453223273088327909388) (lf 1876131) (lf 1876131)) (node (lf 9335178535360133824700) (lf 8707854092572713254962) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319063) (lf 1008889885857775640) (lf 1319063) (lf 1319063)) (node (lf 13490512069) (lf 945860934504169484) (lf 13490512069) (lf 13490512069)) (node (lf 16175145161) (lf 134149814779916) (lf 16175145161) (lf 16175145161)) (node (lf 3375385) (lf 129755526299716) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 8707908145663846449220) (lf 286725)) (node (lf 1564827) (lf 8265123213309972791320) (lf 1564827) (lf 1564827)) (node (lf 13490495625) (lf 1044940126306500620) (lf 13490495625) (lf 13490495625)) (node (lf 7315742795) (lf 9003074034455920082956) (lf 7315742795) (lf 7315742795))) (node (node (lf 84122371432583) (lf 3490127) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944579064422562) (lf 119858445107246) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728595) (lf 1062957271447494724) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 6272640672762163413028) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 3473789) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 927843783054819386) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 8707601867903835865096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515448) (lf 8707628905994274553894) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 100065222246416) (lf 14429642887) (lf 14429642887)) (node (lf 16912982202) (lf 1135020364117164108) (lf 16912982202) (lf 16912982202)) (node (lf 1925283) (lf 9002749775282748817420) (lf 1925283) (lf 1925283)) (node (lf 1056863) (lf 103366441533496) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 8707854105766852788298) (lf 7158066364012550996100)) (node (lf 123156108083344) (lf 1116994970222805020) (lf 123156108083344) (lf 123156108083344)) (node (lf 129206509461643) (lf 12819136548) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722712141) (lf 9002758786880050085908) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5033517067) (lf 3359067) (lf 5033517067) (lf 5033517067)) (node (lf 1351139265865924620) (lf 14630469684) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 981902380672499858) (lf 1098989372571549770) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 7305712384087305895972) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187977) (lf 13087653934) (lf 1187977) (lf 1187977)) (node (lf 7010591510958326464662) (lf 14630469708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 103363220307976) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 120957419880486) (lf 8389615707) (lf 8389615707))) (node (node (lf 6789122479188201341064) (lf 1008885487811264528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630403) (lf 963883575726997582) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 9002776796880513089548) (lf 15638241477) (lf 15638241477)) (node (lf 1958111) (lf 8117513249515194957880) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 9003056064037875679324) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 5637767196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124504285601153092) (lf 1044940128319766570) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 138554371817700) (lf 8560117993903508357140) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946296333) (lf 3260771) (lf 1946296333) (lf 1946296333)) (node (lf 16107552912) (lf 131948912148532) (lf 16107552912) (lf 16107552912)) (node (lf 12618104422856248672278) (lf 1062977068226936936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187077582258228) (lf 8117414159328276348964) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 7748434236364146507923) (lf 16644595832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 129751499767816) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 8707755008982864412714) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111115) (lf 981868287690506264) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 1564767) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 7748479264659274694668) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 111063291478076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 15637733513) (lf 1008926169741606940) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092016033906830) (lf 14966784056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 8117477200926966628372) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3424627) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 117659958689846) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694859) (lf 6051198663690790535176) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986667575) (lf 111061680865316) (lf 7986667575) (lf 7986667575))) (node (node (lf 10000416900) (lf 9150269686876188377104) (lf 10000416900) (lf 10000416900)) (node (lf 9224227824150620029082) (lf 963880277192114248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 8117234002149041668108) (lf 876647) (lf 876647)) (node (lf 141304224653533) (lf 107764085456946) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270359) (lf 10201169944) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 1062954524547579912) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860028488) (lf 8560181039900245147660) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3375377) (lf 7748542345840383574084) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 115462009143366) (lf 1138821)) (node (lf 1564815) (lf 95662612267036) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 1098983321835044876) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 6936714443421567451156) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907717) (lf 3227987) (lf 9731907717) (lf 9731907717)) (node (lf 4093992997) (lf 12214255668) (lf 4093992997) (lf 4093992997)) (node (lf 63228026200147) (lf 13288333382) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 8707610890496253411364) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 3383707) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772698647) (lf 9298276008120105762874) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817037) (lf 93467615510536) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775456441) (lf 7748479278952925855782) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13745439023113) (lf 9664299024) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 136347495596108) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 7231871351402665394188) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 9002857885863061717048) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 129756465823826) (lf 2483101701)) (node (lf 417827) (lf 688156) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 12819152934) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930637) (lf 6936777493816350752788) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 3244381) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 16912449588) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 1098993770618060882) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 8707664933691781955620) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 12483584058) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 16912449612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 107761266884616) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599027) (lf 6936804527508742930474) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278472) (lf 8265069165716397735952) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 46734412161093) (lf 8265123242996786741326) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 8117369110137863028748) (lf 15906676901) (lf 15906676901)) (node (lf 8658067569) (lf 129754720993336) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 136347495530524) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 860290894866645042) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 8707709960891962720276) (lf 7584211047) (lf 7584211047))) (node (node (lf 5167620109) (lf 3211625) (lf 5167620109) (lf 5167620109)) (node (lf 92487031301390908245950482) (lf 1080977167783411764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 6051162634893771505672) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 7305793448880598712356) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190542357) (lf 123156241842252) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 136354475212896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 8707908112678497615880) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 8707854088174666743850) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129505521677) (lf 783709901536215064) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990151) (lf 860280996443275272) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 8707709956493916209164) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 127555966140476) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 13355901063) (lf 13355901063)) (node (lf 15637880997) (lf 11677368366) (lf 15637880997) (lf 15637880997)) (node (lf 16175079631) (lf 12819333180) (lf 16175079631) (lf 16175079631)) (node (lf 70926084186217) (lf 8560235087493820203028) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956875) (lf 3342709) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 81372987424776) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130743) (lf 9002956954059747770404) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 79170474573840) (lf 5838675991) (lf 5838675991)) (node (lf 4094124085) (lf 1117002666804412488) (lf 4094124085) (lf 4094124085)) (node (lf 942147) (lf 6125057699778824273932) (lf 942147) (lf 942147)) (node (lf 139104664527037) (lf 9002902918560800620594) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221199) (lf 123155503644696) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 860277698176778252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 8707773006888699510796) (lf 15638257865) (lf 15638257865)) (node (lf 3490065) (lf 9002920942854914785348) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 134153707094086) (lf 1138823)) (node (lf 2214830097) (lf 113254932578332) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 882810540257738772) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 90169885884436) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490069641) (lf 3375445) (lf 13490069641) (lf 13490069641)) (node (lf 7315365931) (lf 900822184887795764) (lf 7315365931) (lf 7315365931)) (node (lf 63227757748243) (lf 13557555274) (lf 63227757748243) (lf 63227757748243)) (node (lf 2105585) (lf 7305676355290286866468) (lf 2105585) (lf 2105585))) (node (node (lf 1187983) (lf 1597475) (lf 1187983) (lf 1187983)) (node (lf 101717107957911) (lf 119860189937736) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 8117369107938839773192) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315284712) (lf 9002857875967457067046) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10330428900450345598984) (lf 119856431841296) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564855) (lf 1135024762163740748) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 6789167508031340363788) (lf 7852630117) (lf 7852630117)) (node (lf 2105583) (lf 8117450199120411656248) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 8707908153360427843666) (lf 4630618117)) (node (lf 1466531) (lf 16107044892) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 860290894329774122) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 8560090972305744085012) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 3408225) (lf 13624369291) (lf 13624369291)) (node (lf 11745419407) (lf 981894675969933364) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 15570821224) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 7305739405685070168100) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 1335372) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 138552290541646) (lf 66524279136281) (lf 66524279136281)) (node (lf 15034196186) (lf 108860778528776) (lf 15034196186) (lf 15034196186)) (node (lf 16846315739) (lf 103365502009386) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 83566373601304) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 1135030259721961556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 7453313345080875483148) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8657969249) (lf 7453367414664683094076) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1008919572671741980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 1062954527366152242) (lf 13893198023) (lf 13893198023)) (node (lf 16175194347) (lf 107762072190996) (lf 16175194347) (lf 16175194347))) (node (node (lf 79174300680324) (lf 3285391) (lf 79174300680324) (lf 79174300680324)) (node (lf 837769598262853778) (lf 1080983764853276724) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999917328870719638) (lf 7231754255613330292744) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 138555110105330) (lf 8117450188125295378468) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 83417800140907063963435012) (lf 684626311687372816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 6567707499954620760076) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245789) (lf 101167015591986) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569869) (lf 900803493190074392) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821732469624815622) (lf 891817738707189768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 7748515293456293724172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 8707854098070271393852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133315338247) (lf 3293515) (lf 40133315338247) (lf 40133315338247)) (node (lf 1044936279761125512) (lf 981880382318608430) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15101141137) (lf 909834889686761540) (lf 15101141137) (lf 15101141137)) (node (lf 1657395039200723052) (lf 129752305074196) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706443) (lf 3473785) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 1116992771199696950) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 6567779555349635563528) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781943) (lf 134151425392676) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 819734300642934800) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 8265123239698251857992) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 6936714439023520940044) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131196) (lf 129754318340146) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778255) (lf 900803493458673688) (lf 778255) (lf 778255)) (node (lf 57729259986953) (lf 1004410478438940684) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 120955675049996) (lf 15638241481) (lf 15638241481)) (node (lf 3277077) (lf 9002956971651933814852) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 120959835799626) (lf 1204363)) (node (lf 6509830161) (lf 131948911951900) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 1062930883168428052) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 9002749779680795328532) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3408215) (lf 2885787659) (lf 2885787659)) (node (lf 7315169293) (lf 622644) (lf 7315169293) (lf 7315169293)) (node (lf 102158438002440724053245970) (lf 1044946177043005514) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 8707628904894762926116) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 1335324) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 138551887888456) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 8707691939896383438856) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 108862791794726) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715094462601) (lf 138548129792016) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 1080987063388209228) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 93467883945996) (lf 7852564517) (lf 7852564517)) (node (lf 2056415) (lf 8707755016679445807160) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 129757942218856) (lf 9463472261)) (node (lf 125355399856260) (lf 981894675969933340) (lf 125355399856260) (lf 125355399856260)) (node (lf 59929625468997) (lf 945860936517435434) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416036) (lf 7231952420594004721684) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944059559947) (lf 3514795) (lf 15944059559947) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 5637767220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 15839518828) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867061) (lf 9002839860469435924516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 1597524) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 16107044948) (lf 16711622839) (lf 16711622839)) (node (lf 16913268957) (lf 8707809033486695284744) (lf 16913268957) (lf 16913268957)) (node (lf 16846119099) (lf 7305793452179133595690) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 83567984214040) (lf 6107389979) (lf 6107389979)) (node (lf 109964384813188) (lf 9298240000213807661152) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449927719) (lf 9002839847275296391180) (lf 7449927719) (lf 7449927719)) (node (lf 17249018097) (lf 8707746011679214305340) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 1515687) (lf 136347495596060) (lf 1515687) (lf 1515687)) (node (lf 13893165199) (lf 945860937456959544) (lf 13893165199) (lf 13893165199)) (node (lf 16040943823) (lf 9002893894868871446548) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 109963377180726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 76974940848136) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 108862657576996) (lf 2023543) (lf 2023543))) (node (node (lf 83572884127876) (lf 684626313834856464) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001260109995) (lf 1080973869248512072) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304993) (lf 7305577262904345001996) (lf 15101304993) (lf 15101304993)) (node (lf 139105067049149) (lf 103366038880306) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280076) (lf 1008889885857579032) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 12818907144) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 8707745985290935238668) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211529) (lf 7453376426261984362564) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9739988966106397196292) (lf 3359055) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082649227) (lf 109962840309806) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159128375440) (lf 13154115652) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175194349) (lf 9003001981259928535060) (lf 16175194349) (lf 16175194349))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 136351925076026) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 7305649318299359805448) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528440393833) (lf 9003056033251550101540) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429659287) (lf 927820693310439440) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810909) (lf 113255335444556) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351)) (node (lf 9445872510601273245884) (lf 9003056040948131495986) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319055) (lf 1080947480969445400) (lf 1319055) (lf 1319055)) (node (lf 15638012103) (lf 12818939916) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 8560280119092047478796) (lf 16712016073) (lf 16712016073)) (node (lf 3408153) (lf 134153572876356) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 9003056050843736145988) (lf 155655)) (node (lf 1826971) (lf 9298239960631389061144) (lf 1826971) (lf 1826971)) (node (lf 128106595131529) (lf 1062954524816015372) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 6272631656766815633428) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907719) (lf 3539279) (lf 9731907719) (lf 9731907719)) (node (lf 1053937981793255562) (lf 123156980039726) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618231379) (lf 1062972120760156228) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 6936723459416915230756) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593222676) (lf 963872580610654266) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956382669815962) (lf 9002749773083725561864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259417144) (lf 6936777503711955402790) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 9150404794865009737744) (lf 14429905047) (lf 14429905047)) (node (lf 16912982202) (lf 117653516222540) (lf 16912982202) (lf 16912982202)) (node (lf 1990819) (lf 6272640659568023879692) (lf 1990819) (lf 1990819)) (node (lf 1007735) (lf 8117414170323392626744) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3211559) (lf 9003074068540780544074) (lf 1089541)) (node (lf 303139) (lf 13422362652) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 11006631972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930661) (lf 93468420816916) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 15033172020) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 14094426194) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 7453286336677250744356) (lf 16443662547) (lf 16443662547))) (node (node (lf 1319057) (lf 1335348) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925158) (lf 15033172044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556749) (lf 8560136001704948105224) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615675) (lf 129753513033766) (lf 8389615675) (lf 8389615675))) (node (node (lf 720660063086346376) (lf 1116971880478769168) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663171) (lf 8043744299713359953998) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 6789203536828359393292) (lf 15638241445) (lf 15638241445)) (node (lf 1958079) (lf 9002956965054864048184) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 9003074085033454960744) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 117653516156956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249052438445024641036) (lf 1062954526829281322) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554573168868) (lf 9002839851673342902292) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 42333143965709) (lf 3309923) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 138546787221556) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 1062977062656868447) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 112434528969722038816768052) (lf 8560136017098110894116) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 123159932829786) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 134149546344456) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 120957688315946) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 1008889885857382424) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 860264503768612872) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 103363488743436) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 8707773033276978577468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 1515685) (lf 1117012562409111580) (lf 1515685) (lf 1515685)) (node (lf 15101190345) (lf 990896933730746424) (lf 15101190345) (lf 15101190345)) (node (lf 8855513644349823500462) (lf 8707773011286746021908) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723147) (lf 3178869) (lf 5301723147) (lf 5301723147)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (node (lf 104575551798932480008470554) (lf 6567707497755597504520) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130803) (lf 8707773020082839044132) (lf 16712130803) (lf 16712130803))) (node (node (lf 10201768068) (lf 79168327090192) (lf 10201768068) (lf 10201768068)) (node (lf 9224227824150619963546) (lf 981894675970031688) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 8559955859918876213260) (lf 942183) (lf 942183)) (node (lf 141304224653501) (lf 8117450195821876772914) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270351) (lf 113259898847256) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 1062924286098661384) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 8707754992490189996044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408145) (lf 111063828348996) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 120959567364166) (lf 1204357)) (node (lf 8191210140627507527822) (lf 102258474123292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 860277698713649172) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 7231862348601457147924) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268778629) (lf 3277139) (lf 10268778629) (lf 10268778629)) (node (lf 2885984269) (lf 100061195714612) (lf 2885984269) (lf 2885984269)) (node (lf 50033483997203) (lf 1044943978019749958) (lf 50033483997203) (lf 50033483997203)) (node (lf 1974509) (lf 6789167521225479897124) (lf 1974509) (lf 1974509))) (node (node (lf 79724190736521) (lf 3408255) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 13422395464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 8560054936911655288840) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 103365233573926) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31337759285257) (lf 113259361976336) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 138546787287116) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 91268860657676) (lf 7852597349) (lf 7852597349)) (node (lf 115457138689183988937637950) (lf 7453367412465659838520) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 134154512400466) (lf 4630585349)) (node (lf 1351843) (lf 14362001436) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 11140849702) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389533805) (lf 7231925398996240449556) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 3277149) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 109956263641140) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045651) (lf 14765514844) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 9002812838871671652388) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 13087752250) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 13825114190) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983244) (lf 8117450172732132589576) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599019) (lf 101166478721066) (lf 16980599019) (lf 16980599019))) (node (node (lf 828750302635262088) (lf 8043744265628499492880) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 97926681115943860034904130) (lf 981902372551442516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 6936804511016068513804) (lf 16443547845) (lf 16443547845)) (node (lf 8658067553) (lf 134152767569976) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 138546787221532) (lf 15503581351) (lf 15503581351)) (node (lf 12322848423038629232654) (lf 882810542271004722) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7584211023) (lf 9002857866071852417044) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 117653516222516) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164759) (lf 6272523563778688778248) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028069) (lf 7453367401470543560740) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46732801155093) (lf 131952334995532) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648939) (lf 138553498501216) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 6051198665889813790732) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 8707908131370195288106) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 95667712540696) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768226848834) (lf 860288693024784392) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 9002857861673805905932) (lf 16577781959) (lf 16577781959)) (node (lf 3260675) (lf 129754989428796) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 13356032135) (lf 13356032135)) (node (lf 1515657) (lf 900815587817979950) (lf 1515657) (lf 1515657)) (node (lf 15101190289) (lf 12617244732) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323242088) (lf 9002956945263654748180) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956871) (lf 3252619) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 900819986133090358) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139091) (lf 8707529810309797806088) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880279) (lf 120957285662756) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 1008885487810871312) (lf 3691175955) (lf 3691175955)) (node (lf 33539064504349) (lf 1135017065582329928) (lf 33539064504349) (lf 33539064504349)) (node (lf 942115) (lf 6272631652368769122316) (lf 942115) (lf 942115)) (node (lf 139104664395965) (lf 115460666966066) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778267) (lf 131951596797976) (lf 778267) (lf 778267)) (node (lf 1646665) (lf 860288693293219852) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 9002920912068589207564) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522833) (lf 115461874925636) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 8560280150977884684358) (lf 1204359)) (node (lf 6509830173) (lf 5637570588) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385855918146) (lf 9932627988) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 8117306064141126238228) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490135177) (lf 3424597) (lf 13490135177) (lf 13490135177)) (node (lf 7315218445) (lf 102260219002932) (lf 7315218445) (lf 7315218445)) (node (lf 63228026183699) (lf 13556768842) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 93469494558756) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 13087408144) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669491) (lf 123158724870216) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398229021) (lf 9002812823478508863496) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445854497302812360888) (lf 7748515307749944885286) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345582600) (lf 123154966773776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564847) (lf 1008926169741606988) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 6936741460621285212172) (lf 7315693637) (lf 7315693637)) (node (lf 2105535) (lf 8707746009480191049784) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 127558113624156) (lf 2483200005)) (node (lf 1351717) (lf 16643981340) (lf 1351717) (lf 1351717)) (node (lf 59929625469003) (lf 882810541734133802) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 8707664924895688933396) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 1080973869248479284) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158293) (lf 15570108511) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 101166076067876) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 622659) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 14362001492) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553499295962) (lf 8707754990291166740488) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846315707) (lf 8117414162626811232298) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 837753097467166744) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115943859833552900) (lf 8265123247394833252438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 107764756545596) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 1368229) (lf 119852807913500) (lf 1368229) (lf 1368229)) (node (lf 16040714443) (lf 1098983324385181746) (lf 16040714443) (lf 16040714443)) (node (lf 16175194343) (lf 8117450179329202356244) (lf 16175194343) (lf 16175194343))) (node (node (lf 9664831626) (lf 3375473) (lf 9664831626) (lf 9664831626)) (node (lf 1089973376620322978) (lf 1080987063388209204) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553951382) (lf 7305541231908302716936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136355885498596) (lf 8560172045895129923620) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 83418980732527781374738436) (lf 6862873421732043227152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001394393259) (lf 109956800544840) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 6789068428839538032652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245757) (lf 8560118010396182773810) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85835946946058649289785356) (lf 83567984410648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821735768159698950) (lf 891787499385962504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 107761535320076) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 9003002003250161090620) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852209159) (lf 3342667) (lf 40133852209159) (lf 40133852209159)) (node (lf 1400875) (lf 1008901980485484590) (lf 1400875) (lf 1400875)) (node (lf 16174882961) (lf 1004413780731969604) (lf 16174882961) (lf 16174882961)) (node (lf 1657395039200723048) (lf 134150351650836) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 3506553) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 109963645616186) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139035) (lf 6789140484234552836104) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577650871) (lf 8560280132286187012132) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893331) (lf 9664102416) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 9298167929425630068808) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 7231862344203410636812) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345000124) (lf 134152364916786) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614215221262) (lf 900803493995544600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 909832137485139980) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 127552744914956) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293461) (lf 120959433146436) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 127556905664586) (lf 1335435)) (node (lf 10805780625) (lf 12214255644) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 860285396368900132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 7231871355800711905300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 3424599) (lf 5033271307) (lf 5033271307)) (node (lf 7315365901) (lf 13825065012) (lf 7315365901) (lf 7315365901)) (node (lf 102158438020455122562727954) (lf 1062960575552520266) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 6789203550022498926628) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 1597468) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418983) (lf 13825065036) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 7231970428395444469768) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410180968632) (lf 8117459196424061763622) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88520954912905) (lf 900799095412162576) (lf 88520954912905) (lf 88520954912905)) (node (lf 614467) (lf 1117015860944044108) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 8117333081340843999244) (lf 6778560549) (lf 6778560549)) (node (lf 2056383) (lf 111063023042616) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 134155988795496) (lf 10000343173)) (node (lf 1368103) (lf 1008916274136809500) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 12819185706) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 7748461254658811691028) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42332338626571) (lf 3539297) (lf 42332338626571) (lf 42332338626571)) (node (lf 1433745) (lf 117653516156980) (lf 1433745) (lf 1433745)) (node (lf 64327135043605) (lf 16376127604) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 7231970443788607258660) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297241) (lf 16643981396) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 9002956938666584981512) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 8560172049193664806954) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 927825091356753944) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 9298276037806919712880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 7231970430594467725324) (lf 7986798631) (lf 7986798631)) (node (lf 17249018081) (lf 9002893916859104002108) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 1368201) (lf 138546787287068) (lf 1368201) (lf 1368201)) (node (lf 16040714383) (lf 12348547128) (lf 16040714383) (lf 16040714383)) (node (lf 16040943791) (lf 108861583835156) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973579) (lf 3482023) (lf 1140973579) (lf 1140973579)) (node (lf 33538930286643) (lf 12214435894) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 8117197971152999383048) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 8560181053094384680996) (lf 8121147479) (lf 8121147479))) (node (node (lf 83572884127876) (lf 8043465042451602014224) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001260109979) (lf 1117002666804346952) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 7453151215494289850380) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719085) (lf 8117414167024857743410) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 1080947480969248792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118210990497927) (lf 9127583752) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 9002893890470824935436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293449) (lf 108864805060676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205138888510980100) (lf 3408207) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 11677564974) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955221397648) (lf 1044942878508122180) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175194349) (lf 8707908119275567382548) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 138550948364346) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 90169080578056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077753) (lf 9003074047650059616292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 79170474770448) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 963883575726948428) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 8117306059743079727116) (lf 1990887) (lf 1990887)) (node (lf 1056891) (lf 9003074055346641010738) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 1134990677303197720) (lf 1564833) (lf 1564833)) (node (lf 13490512009) (lf 9396019212) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052579048063176) (lf 8707854071681992327180) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424537) (lf 8560280149878373056580) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p33312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc14855885d0faa208411c50e584d23adc01d8227010e43147d7858b0af615e4012908d10ba1f544108239060a0bbc72081371ea942361cd90ab076e390425981391f45045e2bc857307de0fc41f58f9a821f045c099810f01a1021e2bd85790016005c84690e50b663e4c01a8db7010e0342872d08d1d6e00cc8728db6a1cf16b42d58eb700763e4a868c355041d42ce47788d2a11b434484690b2a1cb002c8694117822e0342846c0631e1608a4030805f002e002c8628faf0b1615ec2bb8c6118ca08e4182830105de39047c28f5505b60d3c1a88f2f041e0a3c0cf908d1b6d437e11490c51f5e162c2bd85750b6616ac75b8fad04720a4486bc29b05de437c79750d180ca3e6c029801721ae3e4c86890e38b663ada868c01700a601947cd90d71f2616ac7d690d121c30a4479750d790421f5442e881b0f8e21842dc839d218a3ebc2c585790aee0fc41ea83b5098612cc2538fa2a1a315d42bd80651f3616e40318f0b10361f1c41280530452091c15382868e931d2436450c58b1616a42d885af1f5a3adc7c9839b0076431486b90e1103a208486887cb0faa1594466885d076618942ef50e1a18a16c475b85af1f2600ec11385a91f5a162c2bd85790aea3184632829d05220a6c6db8f2f1f0a0a1c14482b1069e3d5411c82ed1c82011484680d115d6087c08c81aca1af43142d88eb70b5e3e4c01d82270b523eb42c5857b0af215d42b983ef07e20fdc86b8f9b1a36390403283e908aa3e7c30290d105223cbc11c829b05da437e1448f85069e3d522b5c3ef0ad54376219844121b73e7c0568db6a1a320843ea885d10361f1c43085b11d6e16bc7c9803b0736168c7d5858b0af215d48688e4121ae0ecc21984411f3e36dc02280d30236346c86cc42b089a11547cd85b900b20f4a86bc5af1f26168c7d5857b0af215cc6308c6507de0fc41fb8f9b1a3601941f4803f08ba0094099819f02460262868c8210faa217440d87c710de16c475b85af1f2600ec1cd85a31f56162c2bc857321a23e7c21983b307de0fc41fb8f9b1a3601941f4844d0836027c6db90d5807a434e08d80d2a1a316bc7c985790aea434c868842ca1a716c475b85af1f2600ec1cd85a31f56162c2bc8573076a0fbc1f883f71f36346c22a806507d1434625a84bb219d223e44784bd096e433e7d484ed1f45223e44788e9214a1b243a38fa8a19b0a7475b50cb8b76432612b8f0aa18f1bdc0c38328a18715ec2bb90bf869e0b6a2b5c56b1f3e42c605b80ad1e5e36dc14b828f1f5a16b475b456ba17e42c4861885d0faa208442a87c710de0e6c2c585730136008400a800d18c231941f883f71f36346c1f483eb089a03d420d856b0c1618147978fad016616b42d48eb71f5e049404c817d0472083c182819f1c8142c66308c65006a00e40178db71c82346c05490b0a187430c7d790c58b5216c485e50c3873642ac72090c1803a00340b250bf9f56169c2d090bd9d6e42dc7d650bb9f4613b425450b990de23ec42a50b785220a7479780ab1b6d0ef6010800d077942d6010800d078142ce1348eb6a163005400680a7023642b404c50af873642ac720801d001a318463283b3006a00bc6db8d1b014e057c856c19f0332083a855c59b007212fc1db50a9896e04b40ad50a78dee061c26b50a589ba13b47d183a10d3204b424f50a3903e23543fa50a18e121c3c3d4509f80920efa84ec16d0dbe065484dc7072133200445e88f682cf1cc4281416182ce003c0b0509781560342849c3a72125425684a81a102b94256099820f03360572849c61d016e10aa848c73b06c5423e1578286a11b057400e813320f704740684133826a04cc1074fa189a21be26c6cd8d1049000607f907b00011df62a6866508c91dee3bd87910ef920ae11a8fa08fb31f6441550839052219e4588866a0f7009c06d4001a106038c83d8000a117243446b506591f621ba000c079005e00a40009064a1131f1c430508790c2363647d88ca800300046c650858b560f0a841c029005a35f2840c17d041d41fe3e8888ea0fb16e41e9507b804e001283cc7cb1199363612b8d8c90c71f2c431507787460ef2002c5b320d1000600080050b76091c41287c7119600bc014802704ce36c4834858b0b62178437f8ddea0eb0e8c1e05065805200bc0139064a0e70e8c1e1482791fa209a838c5a50746100c1df506f874616bc1e1506d826e059243ac7d510e941ae47d8824a0d308bc11e5065845e4192833c13902c9419611e85a70b66376a831c10d20c322e43f5c8df0fd5417e0c081850049191e32385750c8541760c1817f00492bae0bc817700491b6e071810a811b04dc16c4087810e023401246d58db615dc36a49e195d60cdc19989e095d72bac19889f0a0b70db457d50599f2612b47d14fa1826e1aa416c4f8fa0b23e842208f8ea0b310ec21a8f969f6b11047da4fd5a0b2373421f8fd4a0b3110421e8dc89a6b0fc41fb8d34a0af08c42bf82d304a9415682b905520b23b2c1708f62a0af415c17b82df05e63aba82cc2e505f63a8282ad05520af415c17583011d3d415e75e82e71eb141567588f5305de3e32829c06700d6083a828c33b02f606aa827c049078541360228164a097412c8268029005a353a826d04b19ca00cc665504b805600c401b8ccca09341246fc843f20714126220843d1be9) (ReplayFast.packedGroup 6 0x10ac213801f0e6a1622437c1ed021121860db84ea904b02b421647f58b42184432047dd917a22ea3eac72b037a0d2a3e8c6550f511f362a483930e7a1ea21dfc04d077d1f2e359814305b11f1e35185890dd21b5a0adc2f1097e04ac0ad45d98b2608e22d3c5c100ba0f522b6c21f03590ebe03f8117903a043e47e87dc810f045c41087d510ba021c7d585a51f2616847d683af08663e7c86e80871f56169c2d08fad219a36dc08790d51a350ebe0438fab0b4a3e4c2d385a30b423eb48668db707363adc01d8faf0b1642ac7208045211a0592087c0871f5616947c9839b0b4e3adc01d85a31f5e15e42ba810f07e615b208bc0871f5616947c985a71d6e00ec11385a31f5e16847d6858b0af615d411c8291216e435a043c5d7010e176413a85d91d6e045c2d583af1f591ade09082c48c87048406a43af8af615d414890b7211e3cba08bc0871a36176475b82270fa243147d7858b0af615dc321811704720c1418082ef1c823e147aa813705b60b641a781871e5e0a3c6db80450f8d045e32180871a363e4c1fb90c50fa20ebc7cf839f1f5e162c41087d510ba0ecc1da8435097e12cc35b8db71c823e8c0378045022e13343e3c15f035a087c06d4643810e346c7c983f70bae176486285b50fa20ebc7cf839f1f5e162c2bc85770ae61adc03783eb07da116c234864310421f5442e83b5097e12cc7208fa3022e129a321c0871a36176475b82270fa243147d7858b0af615dc2ba8c6118ca08e4182830105de190c7208f851eaa1d6c3b3813705b20c7c3d446b7810e346c7c983f70bb23adc11387d1075e3e7c1cf90c51f5e162c7cd85b900b21fd43e386b701fe01fc3ee87df0f961f5440e8857119e1f323fac2271036215446587cd84720ed436085e08d6f021c68d8f9b00b2175c2058f9307ee176486285b50fa20ebc7cf839f10c241f4226868f08fd17660438d1b0b663e4c1fb87d1075e3e7c1cf858b0b5a3eb421983b310b21f3446986050d6e176431b46b78b1643147d780871a361f441d78f9f0b5a3eb42d98f9307ee0e7c21983b310aa1f1c46088570f96233486482290b7643bc35b85e08e3f1ccc3d4471b8e3e1e4c38d45d990de16b47d680871a3616cc7c983f70fa20ebc7cf839f0b1610cc1d988550f8e230441290c51f5e15ec2bb82570fea3c2c2ec8057049243bc184869b21da0b647aa486f845243223fac58b010e346c3e883af1f3e0e7c2d98f9307ee16b47d684330766215c3e588cd219617823e8c02f005a438c7c943afa16215e42ba83af073a15b67cd8455085515ae3dc8772875f42c41d78f930b6616ac75b8fad053a36dc2b4c04901b10ef644d890d0ff50ebe8628faf2162021c68d83f7021e21543e388610af215d486c410f8b1615e42ba83b5097212cc867842c810f021c1d7810f1f250ebe8628faf077a1a647d1856d0ad2021c04d801d0b1615e42bb87f51f5212e485f856b075e21543e3886f0fa236dc05690c31f3d1f463fa8fa9010e42fc1d587d121491fd68628faf077a1a647d18087003a15e42bb87f51f3e02b485d84ed1b6e12ac01a84c3218a3ebc34c8fa309da15b42b3858b0af215d4213844d08aa3e6c1f883b5079e223e84488548feb021c00687f5111e36da861c41d09ba12a2852d0c50bae09a42da47f5a18a3ebc1de869b1eaa021c00e84350fa23eb43fa82971e5d1fd6861829f1f090ef604383bd1f5a16ac7c987f5214a3cbc05580b721d542fe21f843121b542963fa83bd1f5a16b475b85ab1f26021c852828d1f0942ee2bc8577096642ea852d0a51b6e10fc7d4868f215f1dc432350a5801a223e08c80da8feb0ef47d685ab1f260e6c2d68eb7044e021c8628faf0b1615ac3fa88550f8e23043e88db7015a02ac7cf8f2f0c1643923e8c58b218a3ebc04385ab1f2615ac3fa885d0faa20842d68eb7044e439c00e857b0aee1f44797823905320bbc7c290bf1ea91f462d6828f1d6d0ef604390c51f5e162c1de8eb70b663e4c86e856b0fea21543e387d11f3e02dc0568f2f052e36da3fac39b076600d46db80a9215d1f463028087077a3adc2d98f9321ba0e6c04d801d002a162c43788c1083611343fa8f9b0b7215c411587d11e5e3e14055829f1b6d1fd62bc857307fe0fa23e8c22b045a3cbc8618f54877b188404390c50bae08dc2da810f880a0ef2043d0c51f5e162c2bd85790aea021c1348eb7044e42943fa8f930b56010c7d68025021e390401b90ed04be3c2c2dd90df1036207c3e387d11182223c877c39f0c0a15c2447c88f1f3d43b634c869b1f46050c7aa50e98e8e12f4364488f911e10b2087c2691d6e43147d780870af615e485287f51f26010c01285ab021e3eb2872c5710b76097c785410f98c2319414e810f1b6d42962bd8579060a0bbc7208f55007e04dc01247f5a1ca43147d785790aea43a440d87c711121fd401e803f1b6e390421a843f097e3e7c7d490a508591fd687488210faa217440f87d10fea43941348eb700760e6c04390c51f5e162c2bd85790ae6009409481171c8212fc1da815907de0fc40c58f9b01320fa408d845521d736dc21a8f9e822f04a441087d510ba206c3e38889073643147d7858b026e04e47aa8fa30d3612cc24e83b50986045a874c2691d6e00ec113858b047143961348eb700760e6c11390c51f5e162c872803f1c82)) (q (ReplayFast.packedGroup 6 0x214c098483990a620e2401c85310051fbe42987ee83ef22f40fb480d917a2032442c8bd1109214645e88a88fdb22f43f64801917a2002004c8510011208e42888228fc721443f147e190a21f823e9c8b10fa52246458889091bb237c46e488391be220a418c8df10611a8647986a0912f23cc44b484191e6210244fc8f3113d21b6479886c91ab240447f48a79202229a43dc90110f52136480884c905f240441748c3921a230a3ebc90d0fad229648688a49137243444d487d921a21f2425c90d1095210e48688429193235447448af91aa22ba456c8ef115921c64778870903323ec40c47c591f61f12444c8fb11111e3e488878e918f243c3c748c592261e3a461c90b0f1d1a8647286a08ae323142b848c1918615c240cc8c10ae1205e4648570902b231c2b841f7902e07da409c81503ed204640c81f68fe3204c0fb47d7902207da098c7f1026100263eb80088fa71f4c00447cf8f9e00223e4c7c900111f163e28008885f11542175153809a41ca1a5c38d06950d361c6834c89d3150427444c58a861312264c5430991131e2a184c6889f151422744538a8a114a20cc39f083110761cf841c882f0e7c20b449f8742127a2aac53f0aa9154629f85508aa714fc2a951438466450a842c3a3210944fe2a4913ea25f0e4c89743c187460f020b3c54902cd44662a39118a09f0e8c82743c387460f0a879c54b21e5443e1c9910ea22f0ea488b5151843a155a85dc3a7217520961d38824a1570e6c85547d5871a1f52466c3a71199169e1ce85a6877f0e8c1df509f8746427a848c39321210af61cb82bc88cb1534232428384660a0a143c233050d0a16119828489ff152427f43bb87460eea217c3a7085d10a61d38428884f0e9c213408d846a0232193c395064d0cae1ca832a865b0e5419644a38752128a1b4c39306d10d8e1c9836286c30e4c1b0425584620952144c23305110b5611a82d485b308d416c44ab875212aa252c3a909490fae1d283ea89b7152c26d44d98a96136226bc54b09ad0c961ca832485bb08d416e42d7846a0b5a16dc23505b50a2e119828a87db0e941f643e9874a0fa21f2c3a507c90f9e1d283e688570e9c215442d874e10b2254c3a90951134e2a584d289ab152c26a455f8a8e157a283c5490a0d140e2a485028a03152428045058a92141289dc3a522750ca619f8328a20708cc88150a78a96429a3e5c2350f95431e1ca90c6a0e30124838514f809a41ba8a6c5a30da5452e0c99149916e1ffe47987fe9c433884794514780720ed28a2c57f0da5228e45e88a2908f23cc4234e25876a21744754e1f9c3e3892780cf131e020a5c6c55143856202bc1435141844206b289fc1c502cd44f6031806f081544ee03785d307d903de07b80f300490ed61cd83b486530e54376817b06513c5e78b84b70966395278bce69097e3fba253c3a9094d388678c84bf1c45387e70f8e21097e3c5a70fc4b70966387a78dc17d1e3544e60da81da9fe312dc7f840ed838a03b410751378f66147c8929135842e22fc0ed880f90a6203a899c1db053e0762898c1bd0e56121c274512f8e660d8a896c0c510de076270bce171da2383c2588ed48ab314fc2ac43c180860f02895c6570caa1622894c39502f60c92893c8b711e323cc47851258a7e085c28f85549bdf10cc2208deea06739f480184b52065448e3c987990ee53c8e1cd803902b243741da44a78d66129a57ecafd146d3c6e2a586f307ba1362712ce251e4612d478d44a78286129a890c40b08aa0fb26e2cdc51ab212d46df511f808a425a88ec54704421eec2af436587260d9288dc1f90402069288cc2210abd20b6428882c8787013c1e15117827212a288ac2dd004a09f40e183668b9b17442e687a8859b08b41665113896a34b257ec37315f944461d48139094d443e39983649dd735042588d3a9c2f3bac70984ad1c2d3bae25d84b51dd51f463dc87d0a21b0ea4253510b8b7201642f0908b8102233e46787df91621f7a41ad08b1069442607182aca20f15c412487d911910d9e1c98366a20b0e4c3998366a207187405b8288847b08bc2d8823ca20316442f050ff8cc6197c2c443b187360ec287ec40b08b60fb287dd0fb1ff20fd47ef50fb87ee0fcc8084ded9b6e063c6b14deb9bd637b46ec84331bfd37b66f58ded0862377287cc3f70b220ed26f6c4371bd737b46f5843d1ba52a364f090f9151a0cd455550f993c2274a87bc04b02b943d63cc87910e3943ce0be84d6a1e30e4c35286a906d143be21c8435200143b601a90e4a1d707e410081a6a1cf0e4c35286a906c5438e11790e2a1cb165c1db485d916221723fbc1f9040206b2348c8b10fed1a0e34886830f51438e023823ca1bf1dbc36a50dd90be1fe642887f8a1b7054c0ed50d98a8621f4441890d11be1f94450810903ca131a86bc6510722038c15550cf91fe240446c45578a7e1ed42ab471391a61edc3d4470d8e1a1c4c3d450cd857a02c407d842a907723ec41d50cb8c5e18c45d041af835e16742cc9008835f3b642ca8eda835706ac0fd81ae861f0e3c18750c5821e215a861c02f076542fe1d2806901f60fb285dc0ad085142de4868834a16314fc2ab81d9214b22d4403c901100d423e0be81aca11b19dc47ed08b10f9234e397872d0b11036e30a866681af035c00680da919b02b421548bb8c32) (ReplayFast.packedGroup 6 0x16bc95ec40507814aee3b78386a57316bc82752b794f60cd44e752b588060eea959c5a507754ac61c9839502861acc16e52af96a20cd457452ad872e4aae34982c4a5370e4c1cb929aa5530e4c1cb91bca54f1aa416b52a58b5a438a951c39307014a86025823ca53f1a9c905529d8d4e1dac36c438387260e0a94dc0ab05054a6637d8342a52f0fd42dc805907a94a562d783c0a527025c0d6529187e216e4880528f872e0b12946c5c707d54a2e3cb87a30e394a260928098a50b1e5c3d18718880f101c94252878eda0e0a942c5a507814a0e35391168d5b1ac4356474f8e4e1d3a940c5af213d49fe110817d0abe1e4c26c527d8dbe1c028edc0eb23b549ee2208e54a4f305f40d352778f0647aa93ac081022f045c11c5273843649c60c987ff116e1562937c1c70e7a140a936c7bf0e310d2e0da8727069549ae37a832ca4d30874902526782da1b7c26250cb909a231a5cec64f0ce907568658bbd0c6a2e720e9c1d303aa358a932c62f0ea1498e0c384daa04b1b7c3824fe99bd623a47f48441204949860a0813d041d497e8108df9086a3fea503c631140d41268248ff6a4bb101490c51f9807e057a52fc5210a46146c52f51b3843646ca8f9c07b23f1415e82b91f2a4b7092c15e52598156495e3098286a4ab1aa436b5253836e145486d51ff842a1eb406391fea3df230c8f75185842a1fb44069184a16342c4830d061021149461f584649027204c08451a9843a46a408551ed807a03420cbc215029601ec8f68196a2af455c0eb5241a482070416a524f8b521b4a926c0570491492e03d8194a4831f2c92082d6a493186c1445247842e42c2922c7250e9d490e91281daa4831ac4281523f807e026291ec17f0649220e44188b8a4770b243ea523985920d2a91bc13705a948d60c384d8a46705f426c512d8f5e44b2918c1c50a0948be00b815ca45b1eb410a862f018a43b28dbd1b7110148ae4088886a4530704107522792120772912c80d109d1fc63ff87f0a447015c2dd9108a44306dc27448c1a0f223028e6c45308a216e48e6841c837306e41a5521fa0f2215a842c049210947661c991d8a43b00fc8858024a4373f4472584bf1f6d44868908554a433010c83b52178b9e0faa90ac5750b021b5a8c9c287050618748c952138586191a908c5ad20d1483e44f88b6a41b4704228520b8b461b5a904c14d03b1481e83091bea40b039408452038b621b5a900d1ad076947fe31691c4a3fb226c4598558a3f718c433a51f982d606528fbc7bb0abd47d63539110a3e70c7416c48138fd6204a8f8c8a710fd47be46b8674a3db46bc08551eb843a15628f4c5af0dad47568f3855890731944071888710fa1fbc41c88d723a9479e32880e3116622e485b87eb11ba475686b91d5021147963c987990ef1478e3dd87330ef147863f2864f081e21f422851df8dde1ea28eec40f23b7194c22851d98e6e0d94356c6ad0f51475e32982aaa3ab0a5c33a51d3809641a28e8c5e1239f41e440e51cd90ea20528e5c73b06cd472639885330ef1471e37b87cca38b038c32890eca387080c88251c1a2b604228dfc0e3021146f63098284a37716bc83a50818a9642028dcc85109d146de44f84c6a36b01ec0855165a2ca19d28d9c559229206528d3c0c5234d46c60249076a35f1ffc3f451ad9046217a8d5c10d235341842ac51a781c609e408490d7234b42dc3f251a38e56103c27551a181d6114a8cfc62f21d946762929176a3371cf42835177842e03148a89177117207b43f58108a3331b940ba84c6a2e7193c8b951978aee0b628cac04501a545f631687ad0a5a06dc392840f0e9e45f42755193838e1412484c80f121146466ce829d1e91463e0ee918d901604228c5c2d1064946260fe8209034d461e0bd832aa30b21bc0ee51838b560eea8c0c64f08a145fe2e983eaa2fb21444835177842e45da8bdc1c70e7a1412455c7a109b119e640188aa8ce719e43c18672a2f31d3c3c48674a2ef454485281dca2eb1f7441b517381ca11428b8c7eb021545be05680d8a2db07748528554a2d71cc428251698c9e0f1c22951678f8a21528b2d15f0ab1458e24384e8a2c315548afc7dd11c14576874810aa2b721f43f251598ca60ab28abc10d10171fac4055155a0fe216a898c209035944b62aa874f2243235445a5115a2a241840855063843a03248318554a217017c030820ea2131f4c40a50f9a0c64542877c1f7118943b6084867521d31fbc47150e587b21362866c72510c1430e072810aa1631ebc2928554a0fb1f742aa491382861acc16d49118016005c0b2490f846a4452486c2152259242e1d3912092030fd488548ff842e42c247dc3a7219923ce2ca90e881db152407648ef8a8244c2474c43b21dd239622090ec91bf00bc87c47d18e5e1f4245ec391221122ee1cd90e491630e6c86148618a822182454c39d20f9176611385d890a70e9c45d415b8072056a155c391055509ee115827a883f0e7c20f43cf873a0f3a1eac39d07a90c461c78310849308a412442478452091a122c22904890ab61c882ac85530e44154441b873e106a11cc22704710b3e11682ce87670e6c1d943b787360eda24ec3a109390f461ce83d087a70e741e943d7873a0f5a24cc3a10931126e1d0849a89cf150427344eb8a8213aa228c54508a1204642988108263))) (q (q (ReplayFast.packedGroup 6 0x7dc3e280a309d52f4e07f803717e22f4c0314c75858e2f2a5e9c23910421f7c633811917a5319e02b818f00f92f361828bca8e9312dc34c874891bf0e4c1ca9236915315dc45446b78c5a43b233cc6930bfd06561c98395246e0652209c6ff0d8d065660c8c6700760e6c03185bb256208a435b85d91036208440f869110ba23245e684bf2156237c6538889025a1a6485481591032127424f86c70d92084c0b684130e4a145c43086ff0cf206525e6c03b0bb2208442e869107364ac41c98395179a2fec606812d096a1aa446f83b502b20b745e383ef031631ae007801725112f3601d85d910422174635929b07364ac41c98395187a312425a86a911be0b745e6800f003a434a635c03b0bb24ac41c9839518d64a9c6564c6b80c616ec1c98395025a12d46358c7385ba190e007801d0c8531ae34b86a918d51ade1c98395072e0c1416a82d7003a1604354828b181a312414886b7199131ae1cd80630452206c4448819093e181c30584dd19924b3c6524c67858e0e4c1ca8c67246e2f2c1828c1498cf4ac463c83a117e2018c2dd82c704520e4c1ca839705aa48dc16b8bcb0252007460a86970b0200dc25b828b0bb230dc40d88891032127c303860b09ba320c9678c7497cb0e4c1cb861317c9317641185d898b316e42ef4c398d4e4432616c239235a0eca031cc2d04c2018a61acadd066a2c6a618c581051530a601783b5218a01fa611c6870bfd018e616825700c5307e017885f10ae1f8483c8081066a440204ec7df17c1018e04e8063183e164c2c88c22983f31fc2cf8c2880c702740318c2c980f15f431e4bf78b5232725ecc5730afa19025ead099032522a62c08644878716a43b586d084c713b42514063984a0f0c60f8063180e2f5465a8bd904c62fdc37d803b115208e25fbc3f100760e541a1818b047220843ef8bdd17c301640404bd98f2e1e8c38b92d115552f563cb87a318fe32248e78bd304c6316438b86ff1555104601b818f24e9018e1e18c1f186a018c2088cb507e6016401d839b0b520e54662823917ee1dac410881d11be1f7c83c80812522062c37d83430dae2a343538c67095a3172208c0730d6a30c460f92d5191e0fdc9548c3925aa10446278c6a88230e4c1a3840b1529018e96a841100c6327a208c25f17c1018e61a83f117aa00ec1cd85a9044e1e7c1028395072e08e440d8821103a422442e907907664a4437d86d50dae1dac2bf86970b021a9c12a88190a06014c00a806307a610b42088bd8986b4b546398c7f186a473e2dc8395005a0fd402c8239104220743ef9079010217840c586fb151a0d0c62c4cc58b7216a41fa8239103a41e42ef85e10cd21bec64ec63d18af16043694c5583164a6260fcc1f1849313e3b68382983f307c61882e7197e313c1c18c6c989f1db46364c4b8eda1b62618cc4f18ae0e4c9548c31051a4a1c6264c1f989e0bbc17d825d189522a640e90792521046e01e811b015a034a1ead20104710f0e4548393072e313c60f8c5507aa15f414883c287ab0e4c1ca839704aa005414883d4989f0e4c1ca839705ae0b542bf8c45802e09525e5c393072a32249538c4e915322a463f8c29198a097c5f092d5191e0fcc01d8bcb193a10cc458885f1046097411c82e118d12f96055828a9797311c1488c44915322a45f28bca986b097c5e94be5986a097c5f24c35986a473c12f8bd8a39f311c12f91ce986b103461a4bd5a5aa0e541cb85b70b7209540318bd4986b1e7c1c987a7072a0e5c61a857d0c3e095400a8282993f097c5ea4c3587260e5c148828504be2f325e5c8a904be2f2a454c8a9180f4b5464548a9984a31ec5fb83f5115222c25fbc02d0b720fd402c839710be215c3f0907900fe177c07f8669058922a6016839317ee32e42208433115217641738291070230d2454c5b907ea016440d8821103a42243ef90791152020403f85df04320394335920c97ef2fdc6238c9f086a4a6c6034c4787260e5c61dc61d016e0a2a5fbc441086630ec05580b717ed30ee1c98397050530ae45188c4813b30b496a8393072a0e5c04e85730b1615d42bb85b30b4a16bc2d5825500a6005400b806305164b5c96f8c3b185633241488c4898770e4c1ca82dd072e0a2c61d8c1f18620a4462a4c3b991632d41ce869b045a0fbc1c98397051616e4971908910324b6c4548c47089a18142158c3aa5c7206c61292e1805a0bbc2ec52db8b720e7496d52df985a02741cb83950ae6095496ec00b20ed4b6e84488191152182c303844d0856327a96bcbe51796473e1488bcc918323042f04c51a39e177a04ec09d185a097c5ee409d813a30b40398c5122a6306412e8c61031e279257ad2d715e94b662be842aa5af0cd459551d184aa002c8394c51841607fc8a981a6813b02746164c0f8b2647442ec43d5850630c21e1c2851861027696a8393072a0e5c1e190730776002c006800f004e0134021804904aa15f42bf85b705162ff4645809d181e0a3c608409d987e0e7404e8bdd07de309402c8393072a0b7411392d721121f141ea812d0256130c8868c50a5af1f6c064807ea5ab0e541cb92d38ba601bc12a52d198c232fc37f8cb4a59f184441252cd8132005406946b7872e1a3c35b52cb904608e2964c5a522a54b1e22a9092879f16e41e752c589da2092961c06507d54b063448646a57f) (ReplayFast.packedGroup 6 0x29363548bd2892f1f1424b8818839b29342888b9e820748ac22840cf887e00d40e68103019d124e24983cd0f89138e07291a889c3138c27090eea1bb151c2a4851521b945fe3da9164a20f457c33a50dd8a3e2e5a869c13705b5432e2d8804120d10f4e02e85c107a51f3e83f87cea15311f484ec2c308f522368938706800710cc302888d20fe21c442d841d000622ea84cc57505113b062d591529d4f10d41db4e95826e35c635482da9a231dbc29b4cef8a8e152429a40e98a9215342148427001a15d483940e781ce03a43e24ce78b62438a672c34f0701337e196834282c704dc0b14cd98d521b62664c0eb23ad331610b8cad993e15520abd0dd02ad32963da9151193f457c33b4c8f8e56432c91d4c89826e43da641c139094931e62d691d298cf15242a68c5d8c22109a5abc7af0ea1252e39e81c706cd24ae037917e91e71ef438e471f8f721c7a475c33b0655234690f85de912701741234891851e3442426c84d05de0bc4672484d99ce0c1467a48458b8e0fa241fc58105111fce1a782888fb31cc427f47498c26190237ec68f0c8115c6308842a8773187421640778092010c027804d0b5e16ac1dc85a500ee0d142b884b71bf515c61a284b71dea0d1414e84b720810d161a28d62831b0abc14340778aea003c0068c5700ee06341a28d691a9e35ac2b8881b20d60a446a98287054e0abc6a886918b76015c12345718aee0a6c9708d591aaa0a4420d8d52868b0d1473a441b869e0b6a1a2c29d1c29072e04f860518cd06366778ce5053a332a03bc5750b1615cc013800f001a002c639807719fe1a6409683a1044e0c140c68ce30396127424f84c309ba0fac2168cd719b216e430284df0ae2337c46486c90e8214ea0e5c30518ba224a0c6c29d1a8901de34c812d0aee162c2b988f300ee063418282391036208440f88890d22232424f90a90d9213740e887410a760a7481c418d8d3204b42ba858b0ae60e8477981cb045a0bc40c68691112242a449583f500b22d5c06087d2839715d42b981cb111622344318871068a10ec753842b08aa1134752834d8b720fd402c83d2868b15cc5ab83f51d4a0fa4611844d1d4e027c302841a8397127424f84c309ba0fac2168ea519063a9a0c6c18d0fe62224647418d91d61a6436386fd0dfe3bcc36487430e9204b41d090a902b2072c0c68c8920fe3aa441f822d059a0b3c1a28829069a16ec02b82470ae20a9c303828b1d2d0d361888845109a0a5c1a6474986061d240e788eb0d2242a203bc5730b1631e434c812d0aee15d41d0807706060bf416c82db0fb221a444988d1093a127c26184dd07d610b464f85b907ea01641e985df12962d5c20788170c4a3b9a64fcec11dc20d3c64ec2971d291f6618487d918fe32741898ebb1d620a5c1a78e8e993b3a3414b8e87069e3a12495c49d09860fac76e40778ae6162c63c812d0aea0e8464788930ff242a40ac8c9d00ee2af449580c1001132760668b56991f1a640968c89893a127c26184dd07d610b47798ee51dba320e21d83f516ad31e634c812d060a08e440d882111121a4414e849d2152130c06683eb16ae310e1fa901291e71a6409683a111e6310c64182391036208440f88890d22232424f90a90d9213743a0851918f1320e1d086991886320c34c812d1126127426183eb1af20fd45584c8387421a64621812d0ff21f640ac818f1ae60b6418483131ada31fe2dd924c98870c1418182fd05b20b6c6c18d751ae60c24189834f1ada35bc11485bb00ae181c88348f391e60bc41828d7091e71a646fc8d7d1b56310c11c8be5103e137446486c911e61d0463cc53b1be931ce6398dfa98eb16e41fa85e098e7410414e8ef498cf10ec20d4c57a07a3126778829d1bed310e18292cb112530f622083b2986f1bdc9314c238aea15cc22a83e9182b00542154c13806600b466a4c11904e2072606c39325752fee35384ed222d2fb62cf803b0471028695180a097d7048406b4be5825e1a7c24f40a1814231b25e9c76b179716a436c40a197fa309405180a1051a4a6c61b4a978b52184432240a187262f2c5e98c1305ce2a5c1a380a097a70bfc5504bcb851a028425a84bf09762f2c14d8cb897972f946248c3d188616a494e4bc78aea1b5a050d29b1821016e11480a100b600225e0c57518ad065609c904c8147028c0ca8bed07260e5432182d490a30ff42ff419587260e5416a82d7001e15dc83440a3858e028c2cf859d1795028e5e380d717a6214446f8195178e035c5f592b117f612d40968bc100760c1434c82390146208440f8691119230325f8c03d25992fa600e80d297b7007400780d4978f237c5e3812117d52f1e0318bf101fe214401d819505f208e4410881f0d221f7c4648c67178e2f6c031803b01fe0be411c88210fbe319c08c8393072a2fa43548c7297b74ac425f811917b604b434c8c0d82b21b1c1ca8c05866a2b8a5e3c063007603fc17c823910421f7c6338c0504e62f1a5f8c8510076237c0ca92b102422f045fd8beb01462f4e5e18c0c81470c140514bcd8b42308a5e1c393072a4a9a428c8df032a4ac41638c7f178631e460a8037179a4ab463a8bd3014708e434c84b7025a0e8403182290716206c410881f11121a44464849d093e42a40ac86c70d921b7c0b687250a3206dc10987ab0e0e427447b805710a2)) (q (ReplayFast.packedGroup 6 0x490e1188235064d261e1098555116e22d43ff8807130e064a463c8a7118d0d2e1a58377036a490a9d1c5c30bfd4c563068640a5cf19849735149a29206427e3cfc7262a3ef29d0c013004203629cfc5dd075a39629cecfad1f2611046db527182d6086c1989270a737092c19e934ea7330d043ca87a127254e5e26b84d3030a0fa29cac3a9074a134a9c9c5fd0e394e461818ef4a2970bc47545125843605348a591249dbf3b7c1f98ed6a0bf417c26c538f8d4e1b5a93dce7524f6358a9c6c34111e515463d785508e9b1aec3a6538b842e25a29aec0cd26b9154629085508207103c08152cda59a154a9c4c4850a0d4db62218dd696f713649b684d296df02bc1434ab996f62dbc3608ab897472e8c3608ac6837b06f49c3d1f1234546de0ba91b692131d3448481daa70b1b0c55547518a4e1b0c3a84117819a045a9bbc6bd26ed46de1e386e5236d4e0e29383ad08954e0606683790296148c0ef4bd597aa1c129bfc34f0509323e2a08c8ea6fb1ecc2ac537b803a005c07e50a5a14a154a890c18706592d5e8908b56a6f3398470883f503c14dd60ba84c494b74dd452d8a1ca6eb052c0a68ad294b7053c52d53418f2a1e8438a4c8f871e323a89ad1350aa93df628481de9cc33df473093751df94b3685292cc90d3016494b886900fd07860f09340a6ef1d2c3c38704a63b177498e537585e20c1475553738316052c4e551b7a36e114a9b8c48709891e063c0932aa6df201c0ef536d830212a26ecc3ad0a5237629b5ce551cbe0fc473947c984020cb2087c10f0f914da628284ff038244329b3c6df098d4d963da8558a6c705ac0c953618a262d1a9afc7b50aa139867be8e189c233984708535d842e148c1bc916ca6b714cc28250fb83e2114a69ad0fb1a694d661bc8a349d9b0fdc1fa8ecc822f052c0ef407d822e01f29abc5b9181d4d563d387a50f420cb41ad820e9f1f0f6433347f18fe2064a6dacf8f1b7636c42198db487af17041eb5353886622ea9a8c1c7037e12a29a7c187065521ae229887d10d5026600b8098a67b3fec1f89012a037380c67183f51bcd35366a6900507e6406a449c5c11125491609f933ca44f40f46fb84411ff13b8e93084a8909b06dc913924483c735147fd83f32025078611b884d19e20bb468b41df83be078c0f0498783d6076a4bac985066625da4b2c96512b20cd419b897492cb261c555833112c93a964f7833716a138467718e1105e23a929a6c0a901a1010e02180989dcf3b646c184351dcd4d2e3d9888ca69318bc59651f38c5e18c45b050c5838e0da2041d0c50105426e370909b23e54d1e02b9320a68b16ec34893439b1a177a9a0c84d1a0d4cfe360814f1ced34d66a18d351a594cf61a882daa6771f6c03f53398c6203346b44e819cb23db47404307829e1b0418353379b1a092299ac7ab0dc205ac8774eb58f663ace10d855899ef3acc75a8cf697d301145f453339052219c2d35027801a409a998cd0707e63b8a997ccff1da60fcc76e532d80b230a275ac3f31d694c763d8931ca4e3052c938532b878e131a7f1c3f507ee3f8a994c6ff20812fa65f4815c911b22342ac532784960caa992c24b11d54c8e3708706a64300bc990440188020194422532180fe4c7e86288b0a24f449c2ac531d8dc219bc38388f111b54c6e45c931991ba19ba98bc85d239d370e6e184331b7d35ee6bd8ecf087635da6bdc441086635ea98ac4351b99409e00a8098a013402481384351c094c4e09d82d8a62300bc1fb80570d224a1c03f530f80ca0fa2468c8d107654bf605982868827163c209441185f2104282bc06b20ad49963d69264a3e708648f948fb872e23ea972c5c325f9297610b8a5ca5a3087497252ad8a224b42753c0351d4d47762c892ac8e3f0e4c38f51a381d647720dec1bd234546761bf919ca1bb14a486e48eb82f623aa609c03b18250d2e1bb834aa61b088484748e5873623928e7c591239d4c2e024916ea61313b4216530780960592982c13302c948d637b9234a607170c2e287a8a60315544418452a0f70074007907aa5ff01b41f352fd8c1a16842c452fb8b960fa297cc7a70f42152c0c284d925ef01a410752f5a5ea38cc1738e14a5eb0bfc1748ea89edb12e425f8e78848f16ec1234e619eda0bbc1768e609edb38c41828f6c9efb4bd47be83051c694bd617782ed1d014bce35682daa5e31534078820ea5df08c41d285d311a5297628885549397272c0a78a5ca5d74bac9768aa1029627a2976c153029a274a975c9b91422053c51652e999fe344c1738d24a5cf19742c452e581c641848a852e38c5e1eb433a52e181ca193c22952df816a13d421652db81560a2296bc7950f361dca96ac7b70e2948a62a49228a5a306dc96652cf842e076a966c21703b94b2e3d99024a5771a6c16651fd8f66086c8fe9266a55b0fc48a3529d8d521b4a94cc34f05054a462c0863ea23f0d344338820800b013c00250b38242447a628cc51047118de42c90b30c6d4a1e83587da87ab00ec1ea526380ae17846c68246989716a46254c01a4c63002434c7e110d149d62d486d6a4c7151c2a6868f246f048424050f9843a43e28cbc137232e474a915c2d906d1487e3478646a203487c880520d80522402900c01d02b9475e162825d0579473e1fb88b0983f0fdc60f51ad8b76177a8d4c6130511) (q (ReplayFast.packedGroup 6 0x52262d29074a90f15cc2bb939716f612a400b83e8a90b0f949f094838b9e1ea2a40d3030bfd4fee2ba858127f551fe2d590748b6716cc83a547d8f7e157a9fdc72f27f551ee11882bca8f3440c15e547780d20f9aa3ac651285520d632882ad106a50ae3d8942aa1f7193c3d885dd0cee236c470889f21f5428e0bd81a482ab00dc11c90a302a93fce7ff84b11fe551ce2d185ff0afe482a87dc88521f551c635384a2a8df15fc2ff505ba0b62a82a36c5dd0e0d51ae54d837b163951a613781a8980f15cc603484d842a0dfc062884ca8cf013483b54658c32109aa16c60f0c7d17be3d8942c8bcf17bc2f388d2a8c733248ed9461910a20da662c7b51989517e81f83f5202945261d29148a8bb1ed43d78b52a8b7147c2858a30a0af04ec82b4fa78cfa3e9a695c59f1a5550e63109438a8071ecca01541584325052501c7b114054d6e398935aa7af19ec9eb539b8dda4e6a8d0c6532341516601685d8a69f1bdc9a744e18a82138224bc3a1092d124e1ce8492a1fb508c87e5437a86e4d92a2bc45b25f545262e585889d1f0a747474f399fee37d421a901c9733086c8a441cd839a2e62749ccf31e7135be6b7829d052e3a4a6b7cd99052235da679cd6f19e53d3e30a84269b2f3bec7a78e029adf0a7c14a829b1add33ce6798d750522365a679c29d19e5515603292faa6bf2cec5168511167122b62d583c090b322b442c4e138a2e148c5d94c2d8b3e00ec6164dd5896e37525f2ce1317ca3872709c4b3097e384a8c8d19128a9441e3da910726bd45863da91610ce94c6e3da931b0aa90ebe2c983f500b20eba748cebb1b760a3c7984cf3852e0a7c7484ccf99e6333a8c8d1911d2e0a5c6be4cf3852e0a7467954559e9237e41478ef2a8a7172c22d8666a8a34f4c98a4cd799ae0fc4670544f9b8e3b0c1478f34a89b44fc2b84fa78b564c52791c05d22113bb62cd8efc9c7f38f472384b31c7d34fe09684b51e4534ce2c990469a57165c2c88efa99e3164c2cc859f200933ae67584bf096a3e9a675cf99096e3e42674cd2b19d233ac2598cf09a5734ac25f84b51a7d34ae69984b71a552f9625a8eec8007000c5f2543d8d321b22a14ced11c1e12dc76d52cd842e4b3297cc3e525f650a4a1e84f125f1333e667829119993d3e1478f4e9123338c4488d04a897015c1d7519185224642a24c58d0b2e3fe2a23c5990b1a3bc2a22ce15031e3ada1d7c02d075e08e2a21c46101b5020e458802f010551061468fcea87f3fec82084b3205950f697d9429002e12a2a09c6b3282550ee2cc8238a873165c0d74af7944e0dcc57b54378f6a327a656c7b519594fc619a8ae097ab0cd45ea51658f6a45929edd3f127b5372e6e5829d1d8d3ce66e68f39051e3b22a1ac37315f150ce3d387a52863498425251658c624592a17c279199150b69b285dd193d50ae2ee8676a8531e842e5939727c139ae73584b31cad4b3e0db8511259d457e8af86729bcb0fcc6f2520984264822a13c5bb181d4eb689793ad221d50961478eeea8470e941d1840a8e4b1c940db851909d13e3e2e58f8ea44b0dbc3ea922524a54e260d89388a5971ecc89392caa8430fcc6eb40b98402082405c8aeaa2db185422b84269fd308748b64deb9bf610ec81148e99bd63fa44748443087e3faa8b6c0c70a4645b2a0fc05d04915076316874ea83707ec2af541986de0dc451c5417890e39a2434c1e11cc238449bc8868a82b084c4b44f53955a0ccc576480b9c763d4c1768eb0820b202c082488d8f661b7c446540ba816278aa09c143095150462998772a81f25dc4cd833712b125d64ba899a87af01741eb540d8022007c069540b866e2a6aa04cde307ea37da081c5450205501e1f88c5886970b241a554059c2a00cc6b154038f562d3aa00cf9b1f560fc47c953ff807600dc72a53fd8a222c927e2cdc71f8a10d47db53fb8dae1dca9fcc4351cb53ab670d82f11d594fde35482d894071ecc5a549cb9406272a71bc2ef1c6d03be0778070a7eb00a40158d629e3b016402b8f1ca7e718b459553f1842e086c4dc53ef9ffa0bbc7b253ed951a021a9f5c37d16a94fa67e68fb707ee34929f3c61705154f96288851f16cd4e8e2d193a2a7c7007416d4ea59d4a2aa29f0c5cb07c94f7e111855ea7a715cc9e9401980320054005825120ba01c27acc2e91eb14f767c68e3b05e23d4a9b9c9d313720df44f94a03a6e6054c5015395a01e40dc1fa8d40a0bf4e5482f53db93da084c51953d98b224c8287ed0fd0b96102a9ebc5a127454f563d3879b0f4a1e5498193a327a715d433353d18a5a14645cb4a918dbe2a429e7c5972641405e30a842a9a9317746a4901707e63ffa054c0a9014e083a868c7a70f4a4eec5b790d0a79b002c00680fca79701a41f450fb8dbe0f1c87d84c6a793185c14353c78166083a9e2c00b002a03629e1c3f719b94f06022920101b14ee619a93b8a77f14842aa53b1a7621fea9dec01507d14eee30b8284a7731eac9dc4ac78c5e18c456353b98426053435d8bd4a26f0e241b25125a24a07ac0a69136a76f08d419653b5812605ec19d856ca767252c29a53b1836e1f5a9d7c57f0b02199a5eac16b0dc22f5297ec36325fa0d929d6c1c3050d4eae3cd87a105a64e9e9d3832c921314ac48453a9829a0eb472a50db836a0dbc86d53a784020da29d2c60d0c7d) (ReplayFast.packedGroup 6 0x56c9548c3f000631ec147908517f908365089419144506ee001800518f5056e0028c2480b716ec460400380b630640ad83ab254631b400181cf18a62f0c9588cbf1e2e0c0c50b4003800632e49518c6d255230fc1a3805b1832056c1c994e918d9016e0018cb918f2016a0adc0031972016c9528bfc81471a9c36c405b984a000c65c839700b62ff492c8c3f25460a34636405b800632e4954828f187d000e1c9839500b632fc00192a718a5000e051805b197e000c6738c248007000c0acc291187d028e0018c3f052e2ff2001c00318da4a6c14f8bfc80070e5c1c98c3b192a10cc02d8cbf0b2e0e6c0318229072a4a6c5fe8035013e000c60c812b07061dbc65781d1097628345108ea70482459a001cc9500b632fc3cf8205181a14146579283194e137c256800280b7016c61280a3187e4a6c14e8bfc8147016c1488c2480b7016c25f8c190966329c09c930680b7165c1cd8393072a0e5c02d8c3f18763254302843325362ff401a88e5013e215442f885b20ca1fe4464841d039611340518c1902b20bc41818c5318da0b5c2c0937e82b32224302806304522f141c5815b18a64ac46538699025a1274a1e84e50926206436381590dbe21bc3a285bd1855056e41d82290d3604ac40c87c504864aea051c06304522f141c5829d184a237c629869b103217042dd85bf0b7a322c65a840117ba015c004812f0376028c36386c90f561d0c3a391b91189028e105820d03fe0814172826d18c1016e02d9505088210cc5fe8c95014301148b7405b8c0e165c5e280630716306405088e500b6477c62940a19832181c2cb83ab178a018c1c58bfd0142028c0238c5300b6541c855405b85e204ac34d8039073608a442a885f10b620ec40c87f900b6232495d82cf0b7a056c0ac86c70d9206d41a482132669541e219916f192954161488c2523be314c34d85972a0a0edc017826917b9541630385970736018c1148855103216ec1358cb4a3bf0eac14b80a28a97152c8ef55038d5a0b7235bc7ad0d6d436e29490daaa0315dc31e54af830e1bdc125832c83cf13441f6410d807e52ba083c10703ce0432a7fc38f02d62042a7eceef097a3bd2a7dc1ff0416069aa0ec7ad283953e62b9857f0db1457e8af91509e773f6c14b8f3aa0fb1ed483e4ee381f6529c77153c7850602bc9e351d58dda1c7264fc6510f6a327c8f551a78f6a475271fc215234d33ae27784a2974733ac71f4b8d971a1aec5d14935927224d4012524d825e4932a7bc9e515be0cc454e51b78c9e46daa7ac5eb0be61622a79c5850af619126d1cd83051a368aa78c29f1ae553be11b8f3d1ed20bb472e4eed8b223bb2a76cf931f4612d472045798b0615e431e54eb8afa15d42ff547b846651ea7a0c5f90f7a0cf438e4ddd812e06aa6b7cd6f1e823b641478ddca9d30ba40e78a0ea05b00fc9824b8f9cea3fec25a902c859b29145c785251715001e2dd830b0bc2232c835883b0492001c16645b3809e16ca791c2291e45539e05590d4a9cb04848ca54e38ed61db46e44b578f5e2d5aa70c221035119c63a587890ce1537e03d8190a443145491054dd81c6204a9d8c6eb09a5227627488a71139064e9d88192a9b70e5c33187a8a9b3171c1f254d78d4e43caa6ac53302cd53260e294c8a96300f4a5854d3816210aaa68c5a90c79291e2a18a46a99b071c8cd84a72999533e0e394cd8e7a0d92642ccab096a3212872c6eb21c9532e2d783baa9770e9c2d494baa9930704012509b866a426aa63c2030a0d53163988506a337071c8cd54c38e6a1ce42c444998b361262a60c2c301ad52fe25c8cb097af0f3c5eb54bd8c1e184427f54bb8c221622a5cc035083242e41d9460b8cfe1ea2052c5450a820294305841ea96f1bac38a54b5815a4652a59c30528b1455698484ed003a12a220cc5450a821062297c5410a7e14ba24cc4b3076a45542a085430d321262a58c0ad004922ee2a0854309661a64a5888ba8a5f1d1c29754b1a2aa126220bc5450a82181420b43cf8a8a150c1e74419813e10621d8c039096a0ec48aa849a8a630744298449b8a82150c096849aa95f04e401254ab80b20f42926c69f059915b627884a9094a1bbc9194085810a15b2907c6050839307e2dd805710aa307c835924c898f4d9490784c6a0a71b3436792e69a070e5437687a8877302dc1dc406f80de340a79fd05304a93cf6a55830505de38ba684cf3d1e7e0fd46844edf9bae378c1f88df69d9b35fc1778dac99fb33f47668ede9a07174c1f44cfd9a0633ec1f88cfca95b1bcc26c524986ae4922a55ce0f05e23a8aa54c6ad05ad2ae655c86bb15621af45b653859cf6396c2188e668d771aec9c254a78d5e1aac3d454a58dde1ea435784da971b2e3c55e86bd1719489621f91ce85930b2491254a38d4a1a8c3d454a1842a0dfc06281dca93f16c436c51598e660da2632c0eb22b131866328c61041d1c1e3c68706a93b16842ff43bd829a064c1de84c4a9371ba43738588a9333e8c7d784b31f254d9e19f9186a4971bb4992486f82da4d9a2f8c219249517a62f485f087bb1cc4396879925aa1b3c5bd83dd11a5075e43781d6a3d71ed48f55497884611922f8c5f111a552563db8772a9271ec48f588b7117223c446e87010f1a19daa48c6cd25a9523e7aa8faf05de3adaa46c4cd00da0faaa45c6eb09b1))))) (q (q (q (ReplayFast.packedGroup 6 0x24c60788464925f0d046ee4929881e4602132c383035a099438e4925836e44d248fc6ed24d9081e10387a8922f0a7476149159916375a41ec29d1b6d209e37683268e9f0c2c926883d104e0302337cfc107e23f32082c1df042a0412314c00910ee107a312c30105fe39da23cd25f08f23f9c21d8dd689273ce42498fe70872375a2c1cf5505de3eba23cc43308f1124e218843f1bd111e62208de888e3363c14f8f0e8797307c8e743a98dda3d021d3c76f0db10e8e98f808081971e643c8871881831704a0f40239e2e3ff473b84b5205d008638b801b8f321dd2009c91f0196251449280210b060e8c00983a707520a1c00d893f233624bc49e893901b209e41d680cd1b31006e4a2892508e224ec0608941123e085c011801b0042004c2888553116621f41e544718182250448f8217092625144928471128624e4222c65122c9056e28681bc8197124c011801b0042004c498846b126a03044a0815b12920e9c1d480cb127e466ca36892f123e142449e82170aa622d440390db1251032e060893b12822514492850d081e468c43f887d114e22cc48f88610efe2972060c4930c4a4e840ad8949019624fc2498939128a249423c846f128624ec20791a310fe21ec48f85170182188487c84448c4b11d44984493928a0b14011801b0042004c49a815b1292124c312862912764ca41018535074e0ea4a6246298c4a250448b821d128a24941d383a9019246fc8d287e504f221f449791a326cd1896249815b129211b499a893a89274b6434784928af3087408443cba34624d21e4c5f90e2d0e9610e90610aa90e66328916082b7247c3a0815b0d1e15e20adc3990792056c1d284711285056e4a082170f5e24e42968945124a0e9c1d4893b0aaa22cc45a887d100e23548d191db127e466c497815b08761d3a1e4c3991282085c3d789390a5a1d0401083a300260e9c1d4891701a623a42aa8539116a466c40391fb125d0e961cc8941042e1ebc49c852d0e82251449283a3074a0e9c1d4865123fe18b42ab8917263622d423588d512621d3c497919b0a7240641f89000873324e44a28925074e0ea41cc8377125e466c1e4893b08da250c8ff846f122d0f2649f89390a5a2514492840f270e43321ccc9390732250c49c80210746004c23c8473122e034c49880c7127a0eb46eb4399928a24948ff8917073211bc49d4399928a24948ff89170c5a19443d6852d07460e9c1d4917d127e466c497941d120e241444288dd234219bc23a893107e23fea065c53328d9030648a839907460e941d383a9092614cc49e893f075a103c7ee8feb1fca374c1e583c90c4a18a4246848f019603048844945857e2512249c3a3074e23a449c440189261002766c21d22c138067668e00a8db0e9c1d487d8a847193c8bf51f1a30247c44305335922e24e401083a300260e9c2998473123e034c49f893d1262031c20783ad1ba547ee063815a928b0b044a251e182a61b0c4844945a66a251423f50f9875a24f24a2c939266a24ec4a1864f122e251487c91e111c247ea8f0c0e50fda0424063891ea1f3085448f494581ca1ec43d68945129217f4a11891f00e6085487c810b23c224faa0cc22128f94df63f588b923d51d3e1bb874ea1f30e9c1d48731123e13fc28485331272250406390f8a66b199499a5367a33624fa99ac3a5074e03ec2325031a06212d473c5329874a0e9c32c8464a63b40a47fb84b320753f860be84d49a5f3ffc69783f51fc1469693491a519914b66010801301a91df607d877ca5770b0414352b586023aa2773c6af094535ee6bd8ee6a56314ac525529b8b521902949cedb1f320be472e4e4d9c9a3b241828fda9d5f3abc18084009d5f3abc70e82eb1c113abe17483031d5d4a263b287590f5149662e786f7258544d610b85112269477e28685230a36295a896c525042e44b279ec5cf0dd64b0a5e1cf3d178546e6306860f0f512d5e3618b56a2cf39dc70a82ef1c65448617d82f31fa12d5e28e8b56a203296c4e4815313bd42ae3db871c9c7353f470a4e2595d227bc1988aa89a573b4c77484b51c2933c605780b10c3d32fe3d087950e3932e66788d2b1db2163476b4cb58d9a1b3c2c44caf9de21bfc77a4ca7a65240f264ace75097e4102645cdf1096637ea636c2870506186c1b24c618b9e1bac1f64c53a5421c6a364ce250d9130fe01c83b2987700d4615c5910b7623421eac59f07a930963b594d0983341dc03b83ba981b05f437584d69107220c8f54bfd843a4df2003c69b05ca001a5eec6f722412f161fb9101239d2f0ea778eda89cb11042728f64892b01641d090890f8a125494b4a2188aa4bfa506c015001a4a22467c8cf0bc1237e1a690830d21230630c84f3085920ee22a806e8ff302dc30e82868f3f529c25447478162116421447458aea19e23a1c57f0aee17fa363c4f328c9181e611845520ea002c00692d907d116fe22a83e88b7b16bc36c44e5800a0a74754409d813a208226fc6a7093b13b4254449385de0c041828e2c8803100417682ff1ec5100672782e71c710e2e110817b06764a4a1c1c6ed26cd0d2607282cf818a0422121c6df28d9077610a80c7238906ee19a931c82b706d41bb81dc82b315d42c086d8800706ec0018cb9184a056c5fe929b02b109062d292b482b7000c65c81bb053a3092001c00318f6) (ReplayFast.packedGroup 6 0x3a4a2b474d8a561d328a3c22102fa06a207bc0f7057939f615787f880d701ac033820e895713742554e6fa2524d3c2534e6b8b36451a729ce6b1cfa39bc25c8e529cfb12b42578e5c9cd739ac73e4b798166083a5aed1f316ba18d45bc5445868206aaa18c42b085218642814bcb8b522f2c0ac86a30d4a182c31f541f8dd61c72a0ec1c3041d50361ff84d8a7fb511467f46838da2213435186a50d052136a3786d081d303a4426531b81d24c6a305c0e90c1541f6074907ca78f03a4a5451b981d246e23cfc0e90f3d4a260749288a6eb03a49e3530581d2540a981c0e929b540b6074902ca5e703a4a18527381d25292930c0e925e548de0749480815303a4054522f81d2529a90ec0e92945476607494849e7f03a479f4d0381d2340a8cfc0e9260942b607490aca21703a4981468381d21a0a38fc0e90e3d1ab607486aca1bb03a493050a181d2487284ac0e923b133be074910a8fa303a43e845cd81d21732386c0e90e191c4e0748712997b03a48504cb381d24252099c0e902651ea607487a8841f03a4107474d8f561d32651c14d17a9326693e8718990f3aa41858e8a98ef03a442683e898cf1efca5b4c0b8ff245ea600c5910bbd106e354841a8d931a643644bf98bda16225fac57f0dad2e6e00e8288928f002c917487985b2003c83447a5807e025c0b140e981d233bc659479d807e05922a6c33115cd1526072864f233d151e59589e5066e2a72289c16d24e514462888525173503a607485490a26142e9fe8a490a16291223bc5810aee1902074c47701d2326421c8c0088ef11dc074cc6701d111de23b85470a9a48dc43c44778a92153423b842719321a3c21b8cbc88ef1a3c3d2879d01d2187c43c8477128e328c2188c86928f10f421b8c7688ef01242ba909f08ee425a43cc879181610e46514879888610dc5fc40e98a92153485d80e910f2321c2218bf490f310f421f8c0a8a27151c2a4887914b2292c2898a6490f3151c2a490dd128e2e2a275d0770776002c2b983e8888f06dc207844710f221f445284510f1213aa771c6650a9a0e5c7714ead8dca4dd2305c68d0c1538de75683051c6d4e866b483051b0525164a292968d93167c01d84b30d911bbe377818109a94e4e0e3873d12960d943fc87cb233542c606290b0a71b17e438d5387860a38aa88ac6eb0e31178683c8c7f0612178262ac0e3222917862f08c5501014dde40394a0803f249c008801f01a208bc9b3c23323214cd657581a6a5ef168c36c484d80da4bda28cc519109946160639184a6673b2c1788ea0a34b1c9c8d2532b8ede1a9c9a8910ea22b087488a46ef89a648d437782d8893f04b424f532981de009298fc7310ee945763d087950e2d179610c807b22ba50aa2f1d333018115862f285610bc54c6e2e59482a107420c4494cb584c20af2009c01319690436009810ca5f3004ca7a52e7802652c2972c01329854b6600994c88bd3004c2f443dd80260f722f3c0130bcd49f6009949aa0a7004c82940b9802602e200cc0130031497e00992e6a49b004c97250ff802643fa90ec013243944ae009912a921f004c487471380261c4a3e3c0130f8d234e00988d2a0bb004c82e4aeb80262baa012c013004916260098588a443177493e4d8785220a746c34e859ada0a5c7424f059e0a0a3c6c945f78bee47fe37588f2840f08141034eaf86d63aba121c7b10485434621a94b89c270acc8684ceb8436384a0f3c5cf03cd1abe3578cea9ddb167c776408582f202128fdc6e72921181e1fd860681ef004c153892301ed47c62e592f8a34f1eac9bb50d18c2e4342892c7b32249384e28d8552860f0cdc18349478a52384a496c5f927192476119891d125a08bc3478946925b2474119822f234e15ec2c2864102423a4a493c57b0b0a1bf248ec91d06da249a48ec23504662474897892ca393032431890ec999f1ed466751c58f7647228d3c923054e0b1248ec91d045e08cca7989479d260484a06491d928e0dfc48e51a5836a47828bec3ed081544d60be948a929f0e248ac83809247248c4a782c1057e44d42c2857b0c82503400f842b0af600448398478929f248c15f8923281a45f4160894ea2fb08bc2bd8585046619a43209190a26b03ec332947aa1f3103c8f850e18586190286dc68f058943363988776a1371eb4317874aa003071c80050878cbe0af283ec0130bce1a0a830c3c710fa226c229878d265518de33290168acb159431b4b7796ee28fc28c8b749f4b12ec25a8fa482af00e409681570769034e0699195007a49e2791c5c11e45402610b8215132d400611a82330e7a0da2280c5070a021cc429e40f98026082407a80f9035a04340d44fed8b4218f2693cd271a3e0fd47dd4d2787e60fc46934feb8b360ed27f2ceb721c23eb2667c21d23892526372894887931ef41e44891999e22427eec79b0eed3d0e1fb8f429e831efc9c94f398dda0caa78bc28706cd064e2a081929bdf00bc1d14193829a064a6e9c0c924d136663cc877691df40246f78fed0876377a0b8c171021f043c04048c78dbe231c4774c8b8f62177484d41dd8f62077252ec21d17fa03249034949890e4dd24a2d08718e9250e0638dd6928312cc910492981ca24a208bc379022d24fe10e91a6927b0a3c6db493b86ee44e20edc377036a051c0ed4939a0fa238249ac47b0906)) (q (ReplayFast.packedGroup 6 0x52b61c387cd0a7549ce93994ad0b11509601c8d4e927b3cbc49e8eb68de71bcc2ea53e59e8e50946fa4b778726083a520c91d00261dd2022c045233d01f6016807c8a1f2ddc28793e51481567e036817d07d94d0e2dd934318fd3c167828e8c9d3b15f41f64e93807630aa6d0c291053a36826d1ce931b460a4c14c8e9ca96335f4a588dc69b2b365414a8daea28b15cc8a2559d838e14d20c4c31b03115106a208f48ab3708347494aeb95d6009409981a8ab33186c1424f23873a3c8aa54cfcf29523bca83ac2991b753cc614d829d1b5d370e7988dc29d37360414b8e9a9f6b54a4143857520ea002c00781889e6310ec7da4f2d9e5a0a7c1498f309e5b3e2c14b8f2cab2f335468482971a1555ae7c58daf08823e02ab4d569072a0d5c1aa956aab2b2f740379234aad30e5414293750c3655a2ac9ccff053a3372748cd45207a3bcc1d790129d1f3a44ac982971d1d564e6b982911b2920f67d6883d1d6d42d614282830aea42d2ac8c17d0df14ef61ab93bd07264c6c9de835518ed563e67e8d0b053a3352ac6d077001a0a1c2ba83ba8d7b2d7c35e8b60841b083457fc37f06e62bfa9dec285050615f49de558b8f721dd26c6cd8d018130d661a89e2ab130de41bd8a3899af18e431d88d319ad561e3ad860f0c893ec6375818890df27b45a6886f16852bd64f28fb115e9561610c896eab070134a3f5581aa7e0cb2abfc4cb0f5106960ff820b034955f60598288aaf716843205579a48a083a5dec7b30f562ef2a1cc59b0b3e50e477f5549a43a1b5a91bc5a30eae48da39bc3690e6e5522996ce11178607849968e1117860fcc0f05577946e28441998a1ea8433374a108de2886310c48104f9d815a187a7cbc7a10f2a1c6268ecf971a3a0fcc7ce5523aa464dd2abad27d0e294cf699e903c86af186c1ab55738276366a862c73d218955c60c3820eaadf06fc107813b06d154a600a9528aadb3bb45e1556b841e55a618d87a8a20303a41f6435786ae0a1252dd22f2219280652d91011401559e6fb86ff1bf5559607483eaaac7007407e5561a43a1b5c2b986f8a8cb1d74398946511d1557e2e68f3eaabb50c44744c45988a0b629fcc75d27f137969b484a282ab164c0aa4cd7aa7e1ea2178cebd1d3e0bc47054cd599aa335c1fb8de4aab703a41f355598afe4432aabcd451ff60fdc81e4dd18f6e340a66acdd11bb60fd466a46ef8f961bbaaaac4bb1ca5554e72984bf2065111e28b84468a9b2a9c2a689eca987152c3798588a2cf375c1ea8d7ca297530c5a64f55a2ce3d548a58ef4aaa312fc6fd5511aa222d525abc21b16ad553e3cf8022a50f4a1c0405409a8123372a84c3f51bc52b9e573950916995536234913aaa971334107515d802645724a2c6ff1289552639d8588aa8f0e5c98d90beaa6b15f4a9a550baa1635126f6cded19b937ce25a84bf1be535ae86e910c9ac3356c6b584b31ac14fe63b487a89ccf4fe47334d5f9ab635a42198d5e9f630cd456f4a078c6a281a7cccfb1097612f47cc4fb19f2a12fc7d855458972390aaa1c4bf097a3fda1f4d31b07d155061c083890ece366c8ac553f8dea1bc42c4553d854e248c1cb827d06aa2bac107553b8b020b72a9cc6190f5154de837871a97332e6475944139192104a64acc951ff554d62c086f8aa671c2c38887a8aa633bc476983f11db954be67f8ef107ee3b4aa96cbc303c20fdc730552b8df21ea2a94c01d0311549e7698e1509763bbaa92c3550701548e1aa820eaa4337ec6b184bf1bad547e3ad87670f51547656e83331635542619a89eca42f54246924db399a236c41f98db29fc701b490b4f43815e03f26a6cf851f9a1bfc7e84d378dfe3efa698cc7b17a20fdc6384d0f9f9612ec7254d0b9a9a3f8c69883f11a6d34266848d0f1e86342a687c3f107e6343aa8dc6450e5a16227d9d27d0e2d25ae06680c912d5349e0628a269a43349c6908fb2a78737dc9e18dd6800f1bfc2c78006aa3346e49448644aa2f1be49445515a12611e2a89d10d171d5446576833513e5543e629892eaa1b0314514550b831e39d2a84c18f1c95541e11f80630d5a0c7c8dc8588aa0b140429a55038f6e1dd2a7ec7990f221c5aa7acb4106fe28b27e1c049212d3e360c4820e9a433f0c1fb8d209c773e341828e3aa9e749f438954ef88ca1202a74c5ab0c81536e90e858891a3164446854c9860a373a765c2fd1d95531e2e68254823b23cc38d85a924f9044608e8111041d028e2d780a292bb2574a63895502a62542a63c14d029e259a4aec95d12fe052c4b64d83a98e360c2c68d80a98f164c2cc8e02a98b234c3b954c386662b9aa5cd2d90a0552de17c82fd1de94abe95789eea72f1bac9cb53a1816a02c48564f45a74238126f3c3051fa1366e35682d8993b32746cd8de7051e3d126cdc291053a366a27ec4fd040d52c614d94a9853237e27aad167060a3b861768f769af30bb417c8f54993b35e464e8ee0947b3a646bf82971df1143e292850f1479529e0e181bf0049529638c86e705b1485e26892169f8334941f98fc0a94706640cf9480a93702d421654918df61aec28e903aa6670e540bd820e84cb0d043df82210dda05ec132440188024ccc706548588421ce4a638464a9070d3c489548181524652a3dc7bb0a66157aa37c4cb09de13c48f9546da432519c0d351f38f52) (q (ReplayFast.packedGroup 6 0x535e0379610a2933fd416c48ab82fa530c45587a129ae452287ed0fd2c3d57e6026919e9d633ac4afc561f9e5a102ab0ed5610f51567eacf840aac373f8c2324eefa0723bbc14e8df4a26308ccafe420b83fe082c0d643df83fa44c2038c3df00e158662e39564924b1ed44925615a2a606aaa3cc6650efa03eca3c5613a2161622b08d34f07ca4bfc2e7832aac1f495ca2754498e924c5415e4c1f8b22307a98bccff1da63a2c988c691262220a4064931688e351246ce961508e2583cb089613054e0fdc60f96178ff211e2b0ad6152c1e58441fb9612ac2b5124b0784712c224d14348882910ba584c31888b0ac27375c14f8fb6ac23337414f8d24983f307c458560f9bee0a7c7e64c119de651646088690ac1b0a746eb54b18cca52c2aa6c6eb07d551061938fe3064930ee68d8fab1f260fdc9ce8f0b1f5636dc61d8f929e9310cc80e4d9d9b3a51047a482931f9d510614f82971e6936766ce8df9052a371a686cd4519ba0a5c6864f039e063c9c14b8d8e9d2f3a5ca20829b05223cd274bce971de5310e81e8c431a89542667f83f51db953c6a848cdca96303ec15e5489a396162283ad54d08153f0e205846907d93cb63d4931b0df13aeea9f832693ff04847e149fd93fa18bc4ff4dbb8c2e186c65e4d959e5a36546dd46c58d8a52c483a8ebaa6934d245944f3186b6072206cc0ab01b11b2e02694888d8b52c479894f08ac71b2c2b186c491fb2e7447e92e08a3318bc3d68518ac1744ec20556098b5211dc36b56078b762f12b02d2e1238303948e0560385c20bec7bb560185664f2249cc9390ce53a5e74b82951d8533163288cc4abfb1c3c38495fcabff07b42bc55fd8e26487497b509ba5c61e2484d55fb8ca245fa956c0c52559448609f83669d63448476182f71de938ee71d8eb0abf33adc7c283011f5d57de7fa82daa96336bc758829d1f1552a63a4944e9edf04ac0968f6e9fbf3f7c1e98f189ee33dc473882ed1ddd395672a8e69095a39c2687cd0f1f6d3f6614c8e029b97372c7ec5047a952411ca5854299de639d41768f7497cb2f94a144c518b2616ec62855f5a1fe0af29f7d3ef1da53d9e7b38ed4abe73ba470a84b71de9411e14f8916a0073ba434f8ea89b4716748234cf399e6368a7b3d00305de3d9a4dec153029e26f2af8d5f115393da618a8351041d3abe757830105ce3da2757cedb05d63a8a200ceaf080157c6596837d145157be06682a4abdb4b6428347978f461e5c38a523d872a3fd491e55eb85b64ebc93055b5804a3fd609d95b49fe357143234e539fe2394c25e8ff4abd31efc3dd86d4a3ab1efc8ea4f578dda1c5275ccd6b004539167228eb905da3d5a733c1f926b5357e6af8e670876110472855e78b5246e43a9863ea6131854213449da612160424e55e589fa293aaf1d3f70d522dde09f813b16ee0b5aae3c61508592f06612876b17813db63db87169d033a047b695c6abc327dc558814b1475577e0098536abab1b64a9cd3af2439185630a9538a02f405caea55dd82b25342aedc7572b9957663aa95cca4e70dfc55648ab915649ca019c03b00653db67408f6d09764112aebc7bf0e29575642987a8aba737d40e78e70aba344340114c3186b630c416e48c191821192ae7cff91ce612fc81f5425806a5092019c033006e356aae6c7990f221c52ae5c4d909a6060426f55c9895a40ba807d0371fee0fc480755c7a00e12f47ff55c58b521d7c8dc8640aa031604a8051a5a80a00c46be4ca38426328a1b8c3712349055e25a815681f307f407c43bd84260ef25dac52317693e862e78fa0aae7082cab945118a46144265ac665196948863d8922087bb17a41ee4bbd8f622ef2a42c65d2909462e0bf918a915b101445641e780da079a9f1c4ed0aea10b400e8577095147861a785770aea4f8c14445cd847e1732314c39f0c51064e10981928adf0df48f044958ade12521dec16d077933162918cc48adb05042b655c385de3ca2534c52714d1570628e8bb514b13d2e17f83011c8d389e71384bf1e9556fe7fb8ffd097a3952aaad5bf169d4fae9f58a369feb12c4aaa8ff4ab7f2a9c1be8a32ab7b1acc9a889129bd737ac82055bb864a0cac11a953e82b729b45498aa5154e056c54f55b9866e2cfaadbca9f23b629b2a79ca9d16560ccc56f5285a9e6004c94255a1ab42083aadac13f041d48ae00e81c324552ed6294852d176956ce97a8e4b1d860bb47ae55539afa10ec772531fa63e14d2819c21b13c93fc681995531fe2394a28ec54f14be1472527d0dd0f3d1476166851d0a3e293aad8c6eb2155048e0918113041d530ea6187a8816b02d421455afa43a482aad6c7332b1556ae3cd8778ab5349bc25390c48b9b018c2e6507d872a1bb483e92d523f61d5c367912b1ba13c9698d95649d273c9481b8eef1d263fda68fcd1f1f02063c7244e999afe0a4c74c428d85320a346cf545ba8b64d7aad3cf851d6e0a646db55a5ab1228427c6c01d016a3e327d9c37314213cde25380228d1b18ec31c868d0d1249f47d987530c1506fe1b381bf1b360d8a6e4cf371b920a3c76255a3872a4174012820f027e0cb2a27d44f2b4636741468d7cab470a4c14c8e968da316a436855a1a5b2526aac3c01d0ae1313e2d48c4f2b0e54ca7c6ccef1f19477e2858b9717161454525450ba3be142a368d21d0da1) (ReplayFast.packedGroup 6 0xb5c7fa845f275d3e6e91791109b734c747cd84b91b713e6eae48ffc9f334d848ef4f89a9621202166d5c105993d7604682d902ee069a683d4131296244a67acd0705d633d27a9c39129b93c262d495e90abe2f4c3b592909e07031c08346b78c9e1ada737c4a3275e58926f9cdf31cde0bac95a4e6f9eee0b9c77a4df39fa23d741778ec29bab1e643d087a329852dde308949a8a6f2ddc16c450f95721b54a35850f0a6e3f5a6dcc4af1fdd314e30884592b412e6e98d85888bf33b1470681d11ae90d765368a89066e273a0d2c61b06ba2e6c98240ad834a02b42fc8db918a606aa6dcc2750bf317e40d24d898d3e3c8a1d1c02f00ae0e8a6b0cf5316a9177e2ef8d609a5f2a845718333167d177e6f98dd51bbd069634982c3034a53049e1963d1e0511c60629576834b1a4c13a80ad034a11c41c0918b1b1111c6347869308e202b40d291870f321bc4ac5920304e906960d28bd10bbd069634781a499a350d451441a5815a11c43dc869304ea33446dc8d2f223606941c087330ad608f42d886d7001a4874b0090f09b7333441b58693058209d42388469015a11cca6082c30a121d743b785351b7244a48c386f11cde49142838381081a462c98390a304223e24b1e8f9914662cec7848aa69f33154c45988b5117221f440387eb2b6e3e6451b8a0b14ba25a27ccd2cd03be07b40a9857913213e264c68a29153a2c840628f0982a635826dcc50919a20dac23985df058625d468c821d2aee154c0628f0899a31a4c13a8471015a3344349827508e611c43dc80ad263e06aa6c4d3070355177ea608693015a062c16186690bbe58f434982c3298219a4056818b1e06177a668cd2f0355177e6dc8db119a236242c8802f00ae16ec2ef4d2fa54234ba238c68f0d26530484582c1071211c27b1c9a5018a292a784c8b9259a1facaff4e2d843a42c2698c51d25622e82697d63b0ef50dce4c4837312d134668a58aa69a1b1ecc89387b30e0131ee63d82fd05ca38b263dce4f05c63d8a634c4210a6931364698774983f54fc8c34c158726296c8cd4bd1aa3a2a6a5bcc0af16f1219e84a94888d1b43143fc919a8cab003c52d40ad8d2602b4346865507de4a2c2368c1e8cab02b4b1b868d08e61952346d4c12c6e1a4c05682c30d1a11b44334bcf9a16335422184411a5d23461f283e70afa3052433c3ef11a24f0c43380c912c923461f78af510cf535c69a468d815a58dc23980d48cab0ea456e45f79a36219c7c940ad8caa17dc68680ad0f7a209c79c86ed02fe1c5c4688d708bef3434056871b015a34343468275047a002c5e8823d001617da32ac0ad179e1bb43de88271a1a19525e7c68f18d21a3468680ad179e31343679069001602b468685f717a331ec56e4bcf815a343438d80ad1a1a1a3463486fb0cd216c4834800f27ee2f3c1c9820d17a12f3e0568685179d31ee4798d3518e31ba4aa64bcf8f7a31c256eca9b13c60cc456e48d186a61a1468146558e2e3ce40bf8d710caa1aa4a4f82748cab195438f468d815a0b0c00f8bcf11a24a8c34683889877116410748d19a1a23425e7c68f179e0b0c16080d71b6a1fe46ca4bcf9a1a02b437d82c3003e19a46348bcf18f61a346268ce7187531ee3348d0d2be234625e7cbcf18f531c690e949e98d3343413a46558586007c32a865722b93136a7e958a97a3018c5e88d3118e2313402b85610b760c2c99b4bcf80c62f3cb038c689e0754344c64d279a4e262a6ced0d92341307e3de88f321ea34d437591d888e311c4aab84711b3a3fec7938d45207a1fe423c8c1e8bef17dc47986e91f8534667c48f811a320fdc7844e3d8c2a2092686c5f9015930d667684bf1a8d3006aa88d6290cf0fcc7cd43d3a1060f4a2fdcf991c7a551472340ad8d1e02b223ec0c5066b287c4dc8335146d02b6b19826b08fa34d405696370bf62a34b08845508f2151a23ec0ad2c6e58cc2fd82c30cd230d4160826b06122c3c23c922708fa1fe422684551a1a3c0c2dd8c7f105241ac43388cb18023f7a06ad40b163502b60569633008e09ac2fd82c31a6a035400a9643269e438ab21ca8d2c6d02b6b1980472c6e17ec1618c35269e1a1423e80d5002a02b4053846521c70fac2b990e2ac6f1a3c845d63304d623463348c3b2c6609ac845963304d6011c46856338d2609d22fdc68f2c6e17ec23482c1058658f4a07963f2c66148cb20c9b914220cdc51b563f954e27b419b8b4cac7b0324066896884f329fc13c8af8ac7715acb1cc733070158de2a385faac5b0b043fc5175999245d475a4f339b7e3ccc14b8fbc8bf758b42fd8669187558d6882894b01693f567ea8dbf1f7a110c7dc531fa5424c7a715c2eb060638aab16c5fb04ea011c161962d01aa0054b1790e30ae63f0ab19c21d0aa622e43f591bf24d22a02b18c9f3066e2d52b17d34f151958b62fd8275008e0fbc468c2c30cd203540568fab1a363c2c7c98fad1f3e00bc2dd843311a13c267c48d191f023c240178c2a8acb0ecc2b288d0ac5705ac0c95629842a2582586c21d042e2542512c37316190dd61bf83751449422e7d58d1b07ee3e4a2efd08b0bbd589e839800f0f3d589691784a2a29b48748a656239fa23edc2598fc89f833f047db56218a6a296c280561f8ed6191a4d1c47501ad25b64d180cd019225b24d1ca45018a268a98bd3171de1)))) (q (q (ReplayFast.packedGroup 6 0x392a762c7bf0e3928c67628f5f05c23e1a08ec689023917e691b85f903a24932286ca330a1a28c2926c2ed1b5148de76282ed1ebd2c1e1bb8b06a38717f438d4cd7872a335a561d3f1166515263d685488a2314445614c31a12658d2379c0b31861198633086f2977b153c5de51bd8f7e507a65ac0fb1969463e3c9954ea2431e4cab05101842a463a66bc7b919ad43363b19236a18f1d6ca3246838b461a0a520c7b714813f16a80942d0f8654aa7ddc64b0c9a206274cd60103493726a938c2d2b7d288e15d8558851b0a3474c8dc886db0de41b68a229f674c9c104925a9f1349ccad24f4b84ba3b2ea5882c49c7758043d44d9985b2448416b4d3786f228ca5d1d41d00491e9669b8fba89a3184c9d691bc8417134410741a5834a1ea20eed40b058905066cc809703ba050463c8bd908ee191c00f87a50f7644741c586c91d8224443ac808d222e082c138864708ce1b2462e8aa104420e2c04b80d717b211dca7790f30f462e8c2ef912f161a0a9c12e891505324c5a5d1cfc51539082ea44930d04164934a9547a59b321e9419d81410342025c0ee8bd908ee191c1628271072e3b04550840b0902480433283d91ad61be49448db88f4b07746cc80971556050423b8647003e1e9404687f707be443c2ef8d4d249a1fd4aa647a59b32025c0a08c7907be2e8a0eecd99028231e423b81dd067602346f941dd98f211dc323905521a604dc04687a510ce16843a481dd220a1e4c1009327058936660b081409a0f43ac2059279220105060a080970356099c0a0809729f641448c490eb17b211dc3238de71a0e16ac32093150c223efc3dd935f2b2246e2683caa10046486c3e5910f0bbd2e8e162824b04ea1684a244b6f8816120422d83d91e592c3630991bd16de45249d648ff91fe2a4e0f683a48577086c586413f85b20b5c09f9104828311dc32381410b5a41a40028749001e2a4c55082bb151a0d0c5d184a9058a095c3648f88857705040028a93154216b4834800f0c8e1d2423b82bb1b32341c16d93b31ca52a4e0a085ad0c8241a4007874908ee38ec13385ad20d2003c3a484770c8e095c1628a932892470c16d4e3b951a0d0c16c93dd21222bf482d86c12869366613393db0c423834549c24b064a0824a244141828216ac06b94a890cf09d43bbc24b058907763a4931517b211dc00f82db2a0e219c1018e3a828311dc32383ef1bce077455086c905762a341a18ba30f9612a40a0910f256a177e7d98a9285771b242ef82ba8d931eec29990cc8577035c15d8023094609745ee45df8f76177c72987770e62504a2efc5330d910aee86384a30bbe0aec5d146c9a826008a15dc547019a28420eec0d703ba2a341a195a683bb2a8411284770c8e0e540ee8d991ca60b1412582bb295e0cb41048d6a85770e5468384a72b7a0ac4ab841dd872a2a849ed822501ae11dc31081dd1c1a52bc0118d6b0562513a0eec22501ae191c3a0847703ba0aec9a784a70d9136c6064896688c736c41ea8d7283bb14241ca93db0c420c7c12592890c92077215dc317062a0e5429a876525124d8415d8d0712960b6cafb801d027e1404231842a85770e5415d93552bed0aee15d8b6e9d7b0cec16c428d851a3722727c24b269d1b2675886c91542151ca0780c9122938eea2482c49c3b12cca1e4e0d94da4a8c5534e0b9c16393c70e8ecb1c19387617b82f51c39382e71d8f4b1d7a0c0c7054dd58f263752aa8c21d12ed553624083fd08c94e2e10e938a94cf148c2868a669c9f0be417982fb1c9d552e89e82548d933adc7d78f930d923e8aaa2c25504e931ee63d93dcaa3b0c9c192941b8f26506aa77c40b08ce0fb2a6ec261269d522611084672911526e6a68aaaa913567c0d6545f880a5852a2bc3df04165136025919ea86b4bac72353d1880609d29c8cff505a9379e6f38625272238527c7cf8f09a52b0e9e88ac2a7d74fac55550ed842a031c876540ba17e44ec15e49d18c9e19444e841bf8c1e0e4c84881bf26c30e5418b91b89bcf392c6f38ec29f7f3efc24141dd83ba4584554535f8442069a814ce71207612dc8144fdfa8be351a7dfc3fb29dd19be3378fb68133003c04c4eed9fbe3bb476d858f1dad0d4e18b83530f51392672483051f7d4cde1c982d4a63f01941ff9456a00f43748034f65ac4a008a77ed2f12ab53b1e6898f6507e63daa548c6e115213aae2af81fb29152eee0fe855e95872e8428b8bba80d302bc03480fc8f9354fc16987c9221d0bae7558ec705d63bf253bc4a3004507765558a7714362b5c56181dd13054c763d98704a60b1e4c87952cd9222467cab181649f3748bc7cd52b582c2486a958c3b90ef94a8eafd8aa882b7056c54e5291aa721b5a7ccc50b1f324d7a945d56d2659480622e840a840f0c5418b835f040e083a5dfc4672c152ef65de87af0f6a2efa84ad0950f51477e8dc94530f51462e92f847e9fbb1e547ee4d998f263662893c47f27be11ea878d44d18b91bce1f086f2a1c7128c886958726d130ee96f8c3aa1633ba42598ef49cbb0bfc1808e5ca147003490050958b9a199a845c5c525113e6e88b84ef2afe3e6a841c4931641401e80387a10996296a803d1b928a6296caf2954a9eb73afc7ad82ef1f7d0d7e107835f2bed3fbe50b8abd0a2e2b42773c7311dcd3f7e776859d0b26401a7e1c2d5278e) (ReplayFast.packedGroup 6 0x87c161842315a7191c23b8b0d289d108e049846b02ce0afc08a826706824ed410f842315a604cc0cd919f041e003449280b5039223a45908cf3050e15d42c086d726a236e2492d39312492b4e93c81a71a0e05dc2bf8bf5221a3d746dc8be48847099c0b382bf276a024c10f85352726108c0cd8925a6ea33ca211c40b08d6087c93c8fff19e5059e15f811504ce0d049da8093043e0b0c1b5838107121ccc0b3835b215e2f6423b89270ece3d742118ad3028e066c10781c726a23e646dc8aa11a022492569ceed043e49e40d390eb00a235acab2817929722b4a211c2c308ee087c235840b1f22401c8bd8db91f3228b45508b21019a38020b3c2bf022a099c9da8093043e108c0b38ce903363f1c8c84ce98712069c875817716d233a48b588e9266e3e6454e8f5b1ee133a63fc933696d32c3c54d8b6924f5059e211826719720e0415f81150126087c0c580ff07de11ac0b3819b041e3f1c0e380b511d24c5a0b3c46b07de32e41c083890e664ed4049821f031603fc93c90eb19d2341c3b1857f1eba35ac1b080230ff22a84474816688470e041c48733022a099c1a08093043e0b0c5b585352002071c840820f0336014499a8ce908f63c942118e0299d3087c235840b2636341a5b5c7690f852da65138153162524965b48b6b147624945b34ad3858603fc729932d15562ac45698fef1a912f962008aa095733e2455c8b5d1fb501f610f818b01fe4bcc5508ce917ca387c02b807c9c6f38dc7bf8eff05da3a0a0d7d439035d001e7c38f5f1e223f5c0038fd299eb3e24200912f0bbd03be0778cf4a76716bc1df4f958b02434a1b0c94f06c1390e7ca8fa51c854eb63b4916aa6c316b43a44cf9853e33e29afc7732c721dea9aad0f1251e0a3284ac7670eb6547c15b9094a66f22446b783f71b2d2f1e7298bc6a64f35ac9d78a5aa62f22440418d6e97eb15cc5fa52c78eda5772947c73126d11fd62d0847b0fea4c542324d2197b2527241fc83f1a41342610f82c32512253a05cc051017120fe684829319a90d6e1619608816702cc1ad883f2bed2f1e4748b2087270e4c9d69539178d4a2623b8536a4a30eec83b91830aea00341438cf2a17f3fd485f51678ec654e48f44d179d1e420c5e84cf5a76e568a173c2e719f10c061ad939085cf33d417383011a2d452657b910f28d53d9ead985de9d5f0de45134d019d5e3d9c1fb8d00886310f421846c5a7de020c92641679786020c0f0415b82ce443c362815b06da28c2362c50b1a321b127bcc08d0aee474c7bc50bfa2924ebc6cd5083912235bc1f98c9ca08b11e4a79948f153933f667e8d09051e3352821c4f5016940169f48dc3161d3ffe14182851d3b005474e4fc787020e4ca914e0388f234d45874dfd92560af4a5893e09b87370c7e34ddb9ffe376c701843d1bf93ffe7ff9005087e410a7ffc44308823ffa7e2c20504063f12810c7990f22579a7e2cff527ed0db61b685de9e630e549998ff51e613dee6cb889107ea32727bcc57f0aee17fcaa24f73ac323d9649582749eb70d3ca9d937e9d73164c2c7858d1dfd344e7ef8d131d723bc2689d50905de344c1fa8f6a9e6302cc7984ef7a4de440c144873909fd3ae61778f729d5f3bdc82282ef1ef13a6e2218439204133165538a9d14da28446628aa89b4316ac320931517b251fc308800b24a1360614f8d809b2f365c6d08e9a9cf718d4af74da19b42365a71cd1671c71368e11c943b1b4539963fc960108c91bce1078ff50de538e69d28c071f89299e77c8e7b05da3dea0e6c54f14ce0732713ce270432265a535c2132c512896158953c8e6f07e439b437586ea28945354e27857627b26efc7af0ab1372621e84331cc91bbe91a86ee96df09bc5b74b9ba1c643c25b7c68f003e09c49478b6f0b522f2c3af87531b921c2c3668b9b081537265b78ce18d1e58225b7c271243e2dbc6708dc91bbe119cae692d523f636e437590e29bbf3724670868f16de487c138840b2b9a4b548fd8db90dd6128c9b4845509013726670868f16de0b1490f87b704e24a3c12e840b2682573496a931b0dd642fc15e92c701ae420a670d21f16de1edc1a0868f251e09c46708dc92682575c29981610dd63d926e4cce10d1e11dc90f8b6f058a0d04947827125121204375920102c2089475c4ce1a43e1a3c5b7833d04ce11dc3b88eaf15412dbe90f868f251e09c49518ce1067644745b74d419a8e12e46a04b6f828211dc3b3875b16dd3386138840b0d1e0b14153921f2546099c12e83ef02820d0c18480d702c233846dc95bf1c7237247aa8c012906389a670c16120963bb45508b21145a033467083b51aee356c1828dde99c32154835931719c13abe6f9808d1bcd36467578f5a99c333846c8805704894c5e6c7869119b9459e5ec8477262a1be4a8f4dc9a62e37248b3531789264b1c8b395bf1c723004713c28f1c4d459e4b691669f1356247c449a198ca22f44d04d9ba66e366a5cdd1b917354c0e2398646a5134a243328480851b3e6414652a38ee20502939c6f526053e463089093084e15c439e922a9a97031c4da4d1589623e42680cd011a960bbc68a524d9a8e344c1778cfe9bf737ec6d582ef1af947468e8954a975314fc2a18545175148de2e6825495db0cc45764fd1aaa22a9a7a1c7a90baa4b9215cc2b91e853f267e88fc9096e)) (q (ReplayFast.packedGroup 6 0x3e649f2435580da099c161822308ea11bc1aa864708ee2f643dd82bf28a2048412e81150ba2081c2008bdd09a22a6c1f29183107d1746161864717b211dc1118011161a14dc1a1840118ce2a6c1f2918319f90d5603682c30c8e42bc3b393de80db099c090806d208d02e6237847509d501b62e8812702420afc08a826706aa01b41c487b7119d01b62e883550172049c09082bf022a099c3e183fb058646443fc952300da08045b593ad178e133497947c385861f0c467d19100db0fec23582c306ae548c98d806d03ce1da43d484cd0c2e3e3a1aac0b90ba2049c09082bf022a099c1aa88ce95a72a84a968b1286ab0e243db83552139233e05c812702420afc08a82670586233c8c8869b1eaa2aac54d8cc50bba2aa2467c01106850d5622d919106ae548c7f187a885a70d5ca9183551fc647ca05cc5d1024e11d423780b90f7e319c1f392ff1dfa476400a801707120d6439881c8817311bc23a85d1024e0afc08a825d00220d0c1698bdd07ca4bfc05c8efc8ba317440908267208d1a6e18a80b3041d17461338121024e0afc08a825d0ba21a6c4678f548d371a6c467c3152a46464234dc0ff0d350b4e16182d30f760e22169c3151fea57ac16995788ba3099c090904b024e0afc08a8011058603fc1a186fb16d2233c2e8835715a62f942848aa9181618c454e4c0b80222a9c4e98a6d04360e625f2d4950711233e7bd8c9d1b2e233c4484b6980220d0c37d904b058603fc23a846f0f7e42fc5698b692b1e2a6a5b4c01106861efc23a87150dd646447da952295a738440f08e6126f2233e2dc805900fe3ae4467469b9d221a6c6249509053a53c2503cc0b21891a6e8258e912322511c3fc8a07053a3a2c7548ef51c2a3b74772869b0256027c3028f22940f363c66e944b1af927f600882c3140e004416189fc95731bac96a47f586ca1e64ae68cde8ed311ac8be46c5a6821c546cd801718c11aae26585cf0d561be2358c7950f361dd22e8c34f2721087e23b8bd92a2d056e8588ed2810b09c40d5407d8f0e1c0a022c5b52ae900460018125024201f40d580452592087c84787f704d600441fe8f728023011404285a3043e01f40d6817b035620ac0ad826b057e1fdc1ef82c3233e003400885d10d6211bcaf48f092a724a4497c8dbb19e51ac63fa90468ba3168c16183890ec6253c866875722164f2489844238e661eec3ba408582b6011403e826b043e0afc0d6817b0fee06ac1ef82c3233e0034008808508461ac482a8a9b0ba2191c88785df1f8117462e887bf0bd617cc0658c4d06ca0a0cacd45d1a9d60a1c68b4423810a11bc03e83df043e06ac8cf800d02b6011413582bf035a05ec161838928f61eec214855f217e42bc211850183c64cbc14e94208847062c07f86c50a01021603e83df043e06ac8cf8011001a056c022826b057e06b40bd87f7010a0b0c23d87f508461ac455c442384d60b0c1c483810e66108c2f585f31f2e52542328c692509108e7bc85d082b7011403e847508d617d42fe8769043e06b40bb908f187205ec0d5882b04d60afc3fb82c30daa4a441ad84230ec6056a3b4c26b043e0afc0d6817b0fee06ac1ef82c3233e00343b486b129522ae2358d391011a1ac42c08f16957331b4679476987be087c0d5919f001a09ac15f81ad02f6423c3fb82c3071238e42e887cb217e1da4aae89259b722c822e8c94f0ff24112022c07d043e06b40bd81770fee06ac1ef95f9233e5134022800d04ea0afc79f85730afa15fc2e8828705b2253c2b6827525a6102c69a8bd12b4d15b638d90ab0db1143e97b875519790e4e93f856d1fc106be3dd93de82cf4c6c1f540b98afe4914935407d824201f2049c91d0b6a313203ed3b50126087c0b3847500fa0014a3690770776080400685750aee0afc1438f5d129e494203ec16708de11d41a093b50126087c161807d04ce09c408a82bf01723d7485f84770f76143a05cc91d035e191c268947b225e317405c81a7041e04cc8cf800d039102e60cd80b8835f143ca3d87bb035e43ac09a919f001a072439983930ee906be2879081035e33ca287cf890daa4fa455c41afa21e4eecacc961d0ee901f60b3846f08ea0d049da8093043e0b0c07f838928f61eec2af90af21be099c0d7827104ba045415f90bf0a1e548c9de817702fa066c993807d00464a2a287d0df07120e04399818b01fe253c87580b512220fa42878d130d8b06bc23c86c48a1f34d4280c479155d059e049821f0586059c0028115057e57e493c81a721d605dc280925108d60014492850f0c8e11dc2d587491ad64d52492c53d0a1e53a42d593150eca1844b10450f800a411a280c093043e059c08a95f9034e05dc87582bf000a4ed42808f5b1a124642280c167057e04544a7958d129e1fe410f820f033605dc8408389070200141a082c308d6459c280917b1f324bcc7aa9029154114065b58535264e14020b3c27102cd108e90587612a71059e1a093b50126087c1618267022a0afc0b3842308f62b4c5f28b690266066c488919f041e003449281c90a1e1dec8f287331f8a2fd494190f306c60fac7324b6997ca069c875817719d22da4287877b27ee443a287cf8927d2143a5b4d39116d133a69c9924116d12f9629a939327222da40cd820f09ea401423c8cd096d33d9c9f48b688847059c15f8267276a) (q (ReplayFast.packedGroup 6 0x6840cd94809737351c7fe83f7207d2e46ae3801d0f3d2dde63d8e2b1eb2391a569c455081529de7a49038947727a4adc8aa093ef43fc9f34889801e41da42cc91d0f6e17ac2f98c4c90671b3497c401b8f26006a40cc7610eaa4874b0947f596f629da0f0ce5d03c117964c68a7f16562ca42f289e48f4f2fd42d894da8eb715f42ba9215298915c69c28dc91cae10dc728449f8a8615045c842b5858a0ad413a421f8ee6087c1a64415845e0b1412b95f4872f21641db43959c2211fa1b0c6871a410d36a7e8772843f1cbc39692f884231e843d38fdd2b8a3122073c12d005616e484488891f7620641a6849f082a039c22841ff8412586a00cc395072e16ac00c81ff16de035c34785ad0b5216842bb82110c8e120c23f82210f76199407d947b0abe081c77190af043e10040118aa0843f068c5698d27122a37cc550421182c21a3c00c81ff04ba0e542d58b6f0b5a16a42d085770c8e120c23f87bb0cca0844364821f1c1a379c550421fa9620ee43be84011542008c95a8ee3094613342ef81f90fe90846347801903fe09741ca85ab16de11fca5882770b52058432384830f7609bc06b85a10c420dac857855f0422087cadf8e811a8230041fb8d26843f25b49e189f7156228ec0a58d27054a20cc40687ed144e075c4c541ff80321a3c16281ff00321a3c23f821f06c216a42d0871b27d90d861b0868f0c8e1eec07d8665043e0e5c0ff80190b5a16842b9824b1c9e496c13a902701324b0c8d48b9b0a66296c937421f872e0d840ff85a90b421c6c00c868f0442191c23f87bb28f6199407d855f0ae2354c10f45718442451c816930c86c31a3c0ff8019090507fe1b093030b52168438d80190d1e4a8c23380d703fe1eec88c85ab0b4215d421385a90e3638ea0ffc36126061eec2d485a10e36006434792a30abe07fc0fc814108ce16b42ba857329aa4d6c2b880150eb60ffc1f68275099642523adc36126061eec2d485a10e36006434792a30abe07e40ff81fb028216ac2bb840b08ce4c0c9ad8571003a424ca6a875b21c648d4a0687a12a810d862d485a10e36006434785ab0b5a15dc1ca8397243e4a8c24081410eb61d9c5bb840b1736025c0458091044a0d825cdc77d0772097ca584b7789020e5c70183db07b2387c13a4797842a03148ab44cf8bbe35321cac01921b50d863ad857b0aee4b64a5c850508b2115c6298d6b099e547a18ed10d1b71036e5938063819a28ca00cc1250b4216a400c801101b601b200cc0190d1e191c3ac90af002216ac2d685a90b4215ec2bb8575024a048408a8127057e058413a823f00c61c6c7058051155635342ef92fd0a6e3fd418e82511745036e1ca879706850066008812117de04942d4806d002205840908bef024e04542d685a90b4215dc2ba871b057e00641c095f7050a382c67a949a803316b42d0812504ea048409382bf0b5600440b0805117de0454347857b0aee15cc72487f90c8e1ccc06d8c2306c214dc82b86ef0032314c5cd436186c243145bb40db88d644f4485954b01b630c437b951e9c9316a42d0871b024200442d58e3b810e124c2a34bef8b5a16a42d083950f2e4aa4546834317dd38e63d0925908c91b6e10e86da9c3f092c87e4e11a8f20b12706c0231e6e1f2c48991c72825081e10385368da31dac3684e0387fe120a700c1b722c53786343957a9b77340c7d84d7589de293a6acc55f0f8211fa6a9c24b24b63cc48944d49a8321dbc38d4d17917207c48b845e581c619442f24d138dda3d02684c0e5218641843f24d078c224a6a680d60f208d21161fe884499fb490c19386a90b1133a69248e3a99bf32f48a64cc59aa635a41488d4e986700cca124c21a0662c9a5f7cbef18420a3c6194be597ca4122426c5a3109931b622084331bc131a67c98c2d1d6d317682c8fa898931e54ad54c29a51a3d92605d3d325212f965f2936d1ff52f9621f843d1bf12f1e2e383fd0b7d2f0e86e84de96d71ea418b93c696d30e1429d919b21264312586c0890fed03f602f80fc95a74fa49e1896d0532056a493d3e927860a64a9748cf842a031c0ec40efa69218d407748699e264c447de483f84ce33ca3e1c01105861f0a169c2d3154d01b6036801102c1174630d82868b971ea418c94c689433564a648d7483a712840e995d28943392c6e381d11f9501b6138806c86bf128429d43558f1a4d2a189c4371fcd07867248ebe8387172ca2140ef8c622d4a036c26700da0d540f085d1107e21a41898315062e045415f8121024e1a6c10780510586191c23b95f706be252c0e180ef23be1d941464869907e01b41618115024e4a2241fc1e106aa01b4310826700220b0c20082bf0f874f6c70645d180da0b0c2d5874903c2099c23dc121289d0b4e10d89d283c3049c08a82bf00da0d5413381e10c42004416193db07023da47aa8e0c83c301b416186470ece249c5ec8477024e045412e8121057e42bc1aa8267002203fc1a1853705a60fbc23594512a3e1bac23d8eed08161da480380531ca62a840f08c29178511ee1618477215e16ac3a485370702431426842d3a096460c02882c30c8e1d9c23d918308ee14dc3ad90af070217448ef845b08aa0b4c8bd956f231e2b4a2e8c01127b614dc31082c301fe174492b95232a52130c4348e0c8ba30e0429b894f2ade48ac100932889a3) (ReplayFast.packedGroup 6 0x589271ec0031c793d7e0018f5e9157000c4554f2d80063cb23e4c0030f91296e0018a5aa1bb000cb0c48618006218286dc0032b8d3fd60018ff4a043000c8104d6b800635aa80bc003202d18560018614a19b000c98450bf800654e27f8c0031fe1293e0018a4ea163000ca8f50ad8006530a575c00315d5428600193f8a13b000c8665095800655921f4c00307d14246001955ea11f000ca99508b800651ba035c00300d5420600195188223000c0884bcb80062f2a341c0030d0531de0018c7681d3000c074507b80064c6a305c0030c15419e00193c6a0c3000c8dc479f80061e7a2a5c0030a9540b6001902ca0b3000c97950578006498282ac003245d4126001921ca08b000c8ec4f3f80063cfa81fc00325e140ce0019228a057000c8cf4fe7800642027b6c00321593bae001910a8d5b000c3564e3f80064372076c00301d933be0018cee8fa3000c3e8470d80061c32389c0030e2532f60018cbc8267000c09947a980061ea2107c003041d38d672a94ed031e3baa718c4bb1fcd38be8868ab780064ebc9174a6f85c20be471a8e2f07e238c24bcc2e105f238d246bc2fb1ced22064bc8ab714262a5471f8a6e8f03193c8b490611102235c44f87810ce9399610c91b499670d0485543c9827e44ba19fccb300060f2419f86ed203e3db436783290d52004400f87d11cc90f2619483c90d5240ac36c502f807e41b2815c5a307060cfc376801111e61dda80fc261070532ce1c180110eed0f263768383067e00441e4877682bf000c01f90a1033e057a2f7c21326c50a16ac98d4481e7000c14482852afa003400e80f319650d562f785dd06a926f64de81611c95401e10a89e500222632036c003012a01b24fcc00316f22baa4ebc161137a2e3436a8e76937b2af44fc89bd13ad2af60a5814d15790d7e1af84d6a00b000caea48d188aa2342800c76f07113ffe96990a722753fbe00195ae9fcf12e473b4fe3a2da115c29990a89fbb006437e41198232035a7edc00300d93d4600c864093eb349c00889bb019a27d2757ceaf153536960268162852736947a882931c093d260018f488e970bcc16f82f51c1101f603e874a9faf2c845a0862d16793f4e48b8fce9f97145c87c4fc78d0a514a657ccaf1d6d3f16044808f294d203e4078898980b2cfc60289e89f7b1bfc73b4fb5813e18149114ac39586279a792cf25282a26e27d9c6c10dc24c727d8c089011e00927c8ca8d002225d26d3c6111849355e18282ef1aae02346d34f8fa2161c7263ac6ff18e9137e0a184de9b4b0a5414f8da4985713b41dc46af87ee30aa25ec6af004512c681484bd096240ba7c3d5bf2a8612ec81d46fd8c221bf25c8c4ed22da2e427c1c85d0c62473a682c21b286d33e66668cf91a090ab632882ac80fb1dfc03e4f7f8b12234c8dc8778874f1aa41d34f7981a6181c808449da7c641cc006800f0939034e80f843b17d637da054c17d0152034a7b9c55b0ec214f2701c68509051e8e3d087a2974724747014205840608124fbc003174508ce11989f69ee31644a034e018a2a380273dc37f1cf53d662fe8f589c4f000ca5145d18ba2464a3d5c7bb0f551cae3d0872a83ff1e840ff4c33875630ca07ac0f5292d29ae15d8e268573085c535406780ce0ae27b3c2c31e453d962a793db00224e2a2b2c58d0ac91f262d195fc837f18340df45878b0e1f227afc5af2a911e8e3d1912081a700440694f5b800652027acc3412a1d313648e8c4c90c3168c898463f85863c8c848912f0c7d1eae39894108f1f0e3c3d586e10f1d201607281b7081e233c402887d114a11443c488609e932de41434f3786821c6a798c04d20cd2fe62fa8bf89e4b084c10a89589e4700643a44f17a42209d249ec6890bfa168498a8749127a3c8c15f8cb524b63ecc0fe87931e2d3c8e34482c504c224f49a7826b0b421a243a48477080604540938121247a513c3b68771063a2c8249ec26b0bfa1a242d087491e461d9c3af8141057e24f2791cf230d1217f413585a10e9224f6162801102422bd449e4f2384c21a242fe85a1262a1d2415f8cb5057a07f478bc4810abe3c4eb0f92a29e1b0bcc6164f098c1a199a77ecb1b0f662c5a068c02701a2412a698cd3105993bb659487ad16593afe87a8cbf0c3d3ae696284ed0b021d1c254907b21b93a0e023916e810b09cc0424e8184de451a735d00d1a760fd48154c078876398a2ffc5a127ae17fc8458c06899f133c5554dfd925652c4a3b8dfc90af3c341e58f828fc303941d2472983060c922f0c85510be215c83587e10bc106e639482cb037139962c48c1f84a6307a6bac2231aea4f7a730c01108fd397613981aa9ca300441624e4980220f7c05780fc9c8f20aca524e3b858a38ae15782748d9716cc36582749c3f02b4708c00504e90b1e1638328840b080410295228417082c3d442078d5a081a6c9cd93053a0a6c6c54d939e260a646c94e0d8c2253a2623c235188e02dcada4e03a94e44126e4c76f1ed92db60118b6c9b371e843cc87930016003c6dd48c7aa522de2395c793062e366a1c6c38d0a2a1cac2a088c68cab19548394d538c1e546a6a0c1fd041206a2690c01d001a09f407b4c7b897e39aa629c5a9285a4e94a998bf698471bb47b64bef80222f6a5f4c26704d2095c00280ac814f00f49a69195014e42b48134ba397d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7465d4563818e26c2118c5c904621a1ca4e861110663fb2297c5410a86298424f80c7135d12ce2a2854308ea119c5288b7f018e26a220bc41718f9126634792c6882f105c5ff849909662ffc14c8c6e896700146134499800a309c14e8cbb00720f449634417a99600e21f9c55d22150f3e54b8038876f0fc41cbc88f23b90656363855b0f5100e61db8bff032a00e483880491982497483b800507f6151460d8cb717be309c2b18c8c832b048401c925d20e20654844946707de0fec1cb8bd717c50e5e01c81952112519c1fd83ef20e20f3c1cb8c90879f15142a194aa872f0f3c646419580720124839858b28ce0fec465925d20e233045ef8cb7191a31d44fb8c628073165401c80d6823f09ac6134039807204841db8bc8814b41e47b8403980720edc08f802f198252fc052411f82422fca052c1211982166c1db80a51812300c21e83970a5d00e663e8595198221945ef802f023e306c01c8195093231ec654885509da422485d843108aa32320cac3ef07e60fdc64688bb196d047e5ef802f014a32ec66089ad07de0fcc1fb8c8d196e171c0ca8ca90966105c64b94b508aa047c4a249ad998212640ca8ca8928b410c63b48bb88aa2f1c82190a90aba03a201cc0a5198232ec60d8c97007212fc20b48658232165220bc41721724d4a2cac3b717fd158e88f94b2876f33044d68563006a110445d8ca91882158c66089ad0b2a110475383b710ca325a1dbc0350b2a11041db885b115e251465848658a8213b45c44563935a158c4324c41935a158c6608c4118b6219663e85b310c9316e25f8c1b02720a749838c269883310463e80351952110445d4c41983232a261ec5430a7e2e4a1ebc5450a860f5a4d6c0a519752516221852e8ac7029465d8563128a31f42018cb6928b158c66085950a8631f41fd8405191a2f7c4a28c6304ce219614e8c268ac70fbc052803510ca158c65d8c8d10e3223c61e45638ac60fbc660859b21a202942a285410a7e21c4a5f8cbb192e13b42208b8108ce2e5a438c865006a0fbc0528cc11fd6215484488710882331c649840908622f9a438c53f10e2119c5c548718a8a2df2432c56307de33042cd90d110ca029466085450a8252fc65d8c9709da110422a8b8090cb33042cd90d1006a02942a285411fd6216c65d8c97115e11042978455196213b45c0456387de330401a8499195102965f58bff0ac602942d5c6111ea20f462a2853f058611a42398b83019226b2052ccc1014a31f42cd856307de434464b40a58b56158c05286fd192d029620183fb07de32342d592bd0a8a150c05283cf07a201645f140a590ca21c40528edb18812f260928bc88ac7316c8c18beb1982158c63e859b297e3a9c5ff456399822fac8c18c5b0ac631f46468bff0b3643441f983f117be09cc65b4563a30631f46608beb0ac6316c6408bfe9fbb1a2c3b286468cfb19f498a4c818b36006475384b31952306c3478647262a1d947cd4c5b9fba325a2b1cfdd192e33045f58fdd23062ffc2b1858f205231f2298c5410a7e10e4298456397fe316c2b18c9698b712fc63e45638ac6166c7534563813e320434385a10a8a15049608de1262a1d04300860f29d6107c37d870d10e6316c46482fd0ac540a625f8ea7886a106485c8ea6911f223c1e74ff78f7e445276dc68f1e451f3e24d812d0f9d34f601a8c3d8b2e30f2218c5450a8601641f983d0882f10cc20b431388620c4c7fd4a7794ee3fda229c87d114a114c3c484e883eb43cc91982210f7e422ca0c41f38a7e1e142a08b27164a07cc4f2822128f634f459641f38a8a2c7c29f8b2708ce2c3c0f481f303ea28a4590814d032211bc4c6419180f639948d781909a7b1e2c0f781e914522c842b78a9c8a9b00441618e25286e1532691d3311db5336e69e8cdb053e348a305d53f0c15129682c90e308be11fc32d943326f61292812c6890bfd3b868a286f89cff0d0436a4e19a28a1a0c84a8d3487cf03a41f34e07a5f243d26b6c17d0442115422c8393041d2336206917a911b1ea439890cc8ae3233495c85708d33103c73145db8c5e4582289c2bf1505039e10d816d0dbe1ec49b284c7236622dc459805911e221f40b686df0436131c8fe87b1204a223428991b30d32176c01580e72675172e6c98d6c84a7094c12888d30b9517568f285d51efd36f600f82c521fe475a15bc2b70589368e23e89649ae7331414b829d1c0d17662ec8da29aaf39fc70c829d1acd0bc61788d571dc239da6abc2ef270d12c66de8d571ae502a625890291cee12bc734409da8b200b404e4003800602a25c8c00317213e3e0018f8e9eff000c7bf4eb980063ae26bac0031ae9082e001820a918f000c4634f8d80063e322ffc0030bfd453600193a0814f000c0534655800619525bcc00316f11e9e00187a69033000c40c41238006048a629c00318a51b4600186d099bf000c66f4ce9800633a28a3c0032c4d2dae0018b6a82cf000c0b3469b80061a6a103c003040d3da60018f689787000c5e14c0b8006302a2e5c0030b9544f60019290a263000cb0e430180060c02059c0030165448600195f8a217000ca264e6f800639ba287c0030a1d43f6001939086a7000c1a946f380061bca7a1c0031e853a660018e98834b000c0d24f9b80063e6a87cc00325993f0e0018fc29877000c61d50e38006) (ReplayFast.packedGroup 6 0x15145d68bff08d6158c5cb40bf807207a405f80f517fe14f43b78c1b039f073c637418389de132c7b987a8817f105c2a2853f1496295405f896f08d6060a05fcbff082e14fc52584410a8a2954490854314c607a407a803507560e6c01c80ff017e07bc24183cf07de587c1ec84ed183a32ac6498c850f9e0e5c02c8cc708122f9a0f7c4170a7e151452a8469030507a620b8bff0a7e07a426a81ef0966292a26acbff0586105c29f89a5096710fc65841ef818a2ffa0f4c53f03d22ffc7b1801113f6292c07a8b8b029a306a0f4c03907a2341c36c4183947e0eb452c40f5882e2ffc01c80f5030607a421a844107a232843b5853c83d300e426a86a7222213d40c180f50a8a14fc5c184f322f607a48b58201096633440f744b38d4e44443d0845b09b107be10185450a7e2e0c01c8465099613f43b18c6e83d3060c29f84f501ea13cc8bd8b091716051c01c86b50f1607bc0f48785096513ce0c1853d09aa060c29f8545170600e4353911101ea2ffc3b084f31f3624c47b144f38f42116c919816089ab13d40c180f5028e2ffc01c853f187a2e2c27c84fb0ed61d5428382010a7e25342a28b8309aa0f8c96c804b09e513ee0a380f5030613d429f8b8b0a7a13e68cd853f161200e435a878b03de07a43c287d909672e842598a4a89eb13d42a0853f030615145d680f508d20f3c5cb44f58a8214fc0c18bb3082e2dd424fc3ad172d060e5ff85450a82058400884f5030626ac52980c71701060e27a8161044203d43c5854503de07a43c2818308e60f3ca3d8a4316fa2e142b78aba830700e40b0822103061a9c88881f528f61b520c1c03901ea058427a8147030614cc287849e8307466c3ec84ff03061e6487944f589ea119c0b080f509f2088401c947b09f6143e36a81f58dd607d227dc14700721ad43c581ef03d21e142a191f5170e291c5ca919b160e242227cc4f508da03d420b8bff086a11041e88ca10a66191a27ac46d02c208840088bff00724a0c2978c0d1fc243cc22e87930abe2f041f984f38b16309a1e8c41717fe10d421f8c9a879f105c5ff8039086a110421f8ca12c3e326a0c1c0390d6a1e2c2a281ef03d21e142a18ba514a22eac2598b0a81eb03d40c18039078707cc36a941902c107ce88e816081eb060c0f986d90b56060c0f986d908aa03d461e853f246a2bca07ac45508b2115c0c181f30db230f40a38417075600e429f83c3250613e427d80f50842253427983cf0dd632f482f803f07a113ce29f894d187a00e49198f6d1baa168c1e8cad31a6a2d6a1e7c53f173e00e435a81e90f0a2f544fd43c388aa060c0f986d9028e30f401c86b50a8207a43c2853f09a64ec426a8fe10f3208042818bb917aa2812105c4d3283613520f9c0390c220f0c2d481f30d4e4444941868709f22474856912b262907ce01c86110786060c10581f308d2341a1e1c5a90ebe1a2c31e41f3882e00e40c1820b08ae07cc1e186110b520f3c3b68753123a42b21e1c5430a7e13cc5b9420b8c2216a4878864483e700e42368d06830700e40f9845708aa060c233846d0416369c65d420b8072156c8248c8d0b2a143c65b418383e600e420b8bff0a82150c29f818317262edc279844108422dcc2348864830707cc22a8457030600e45fd8147082e2ffc35a81e90f0a14fcae593b11fc21e4c3688cbb088227ec5798bd5173d07ce01c8bfb03e6051c5ff84170a8a14fc24f820b07a22e0c22080392b964ec435183c319750f460a381f300722fec105849f2126572c9d884d50d460f0c86f820907e633ca105c49f0d8e410c1e8855d0ab613d43a3916d04150f4601c841717fe151429f90a91706110465d876b0c220f44a6844f58072410c84986c706d2105c5ff86b50f1615140f781e90f0a15742ad853301d20fa49818cbb08822df45218b05170a12ce1bb8908830700e45fd8183214e127e20b8bff0a8a150c5d48ba516fe0eb42598b62830700e45fd8417075615042a18455186e16fc2798183093e0eb45d744f38a8614fc5c983ad1761060e1f78bfb08aa30dc279842109ea116422b855d0ab614cc2378c3b2666340c0c1923f1c3116fe01c8bfb08aa30dc20b8bff0a82150c29f85bf16e22dcc5ac842108da1104432cc25197516fe01c8bfb08aa30dc20b8bff0a8614fc23484671726587c44741f3882e2ffc01c85430a7e20ac74a85bf03e62fec526906d001a2194438845508ce30dc5c9888f888232ea438d0430856424c2ba83a72395219601c8bfb0a8a150c43290a716c5219601c8bfb0a82150c29f845908aa30dc5b88b7309ea1574999816083e700e44158e950b7e15042a181f310ca49bc4a2887116e1219645d80388b57151429f8b8283e72ffc2d581f30db3105c5ff8441087e330a2dfc8650072105c1d58e950d5220ac836800b001a00fc2df86ed111e1b6439987b71ba2185422b842a911f00e42d485a3198e0fdc5f345bf87de1aa492a920b17ea16a42df8d0a90cb0fbc01c8417075621945ff8441111d25162a285410a86429c5d3488f80723a54415888f117722ec006906c91771aa441591110dee061c45d845509b122ee854842b2bd21852447c5450a8249bc24f8b8110e3115461b486587de1aa44158bfb20da00fc2878d35214e2342287d2f724163f8c28746878d4e312a2cacbff082e00d41f888708b17)) (q (ReplayFast.packedGroup 6 0x157c16281f903fa4d6c20a8dbd24b61c6c37c846307f6082a231c71b07de102c3558db9180a25b42588462837f4c0c3dd84750d1e11dc4d18f23037e13842af944f03fa1fc2105d1470415138623a849b083a587c38d41bf88ea0064981868f0dfa19f47918b6f003e2f6446987bb0c8206fc5b5826708ee36f410181fd26b6157c8a38bd31d8233d42008fc91541134e04b87f689371a242d0849b08ea1d24abd84d30abe07f426bc2c504c2421a269c4750d1217f420e449b8d121eec323443fa276132c7ff441d9e26191a123cbdb212e03da085c4d709a60614422410181c6042c8ad91da819f361c7824035813e489442f87e3019e2154832906b0b2200d421f85bb00ae1abc9a38c7f048e2f146f787b1020205ac370865109361384304841c90e31d7c3d4486b8022007c2b9857d183d0c86190853690cb0eb44a148638712349ca3580d71b8d216e454924e90a3306473546d98e12185408f403b806a00bc01d8ccc8d171a2c36c89ba90270cdc599481182da4dc23f8c5ad26c210523eccbe923211f5e20293d08f9f1d543b087a884a3094439447938a36032490385528f1f4adc544478b84de3f6a3c2c6931c3d1c0e0b6821900f634222e5c5cb1d1a0a7c74346718682004423f80971e8224bc2fe91c32282453c0f3840a80fb1eb433888f100fa1c0c482878d263119c63d688db120619c23add2e306f6433c93246d9829a054c4ea46d199da444c69d468b829a053c5094687878e21ac1fc463d9ad6008a2a6c7950f424184abd43a7874e098409082c304d6197422b957b04e215322e1d43716511536959866508de19742e186490f42175c00893670d0e17cc7cb863d19fa23a4610854d10791a1e23c9047232220f457a937f064d18f67cb90530a790e9e15f8121058609ac2e186670c2e3c2467990a9024e0b0c13885c30cce185c9ea93d3070251f47cb876f0a760e9c86245e1a7621a9c5bd4049809241c4a9b45bf8f321bac0b345aba52a1c6a2cacce3199a0a6c669405f80be11922c5ce15097e3bd22b7c7a925ca436a07ec45901f9158e17c88d68a8b0c8c107454184424cca29fd0a9290a14d2298c6cf0d9a43fc6e8450fa8264caa27fccb522061df225ac2770c420a4451e423da4be03f211ac121046a1aa493a8011046a0afc11e8343062a48540938f48847b099c0888cf2846b0444354870b0f6e0cf416c813f003a3a62088c76d0d5204445f585408467395c72d84431ab5044608886a909fe1aa43b18111046a12d411982d9001e08f43b692a7069e14fa119c6cf0466044225ad245012a102c1c08531024e045423582d909e23da438e423582221aa42d782330a1e0b62119c6a902471b5c376833d09fe15b2088c6a90eae1db43b181230d9e04446818233046a12d40909190896b1bb419e826b0ad908d609186cf0ec61d5c0888d030d5208d425a42338d520d3c20d801d046504463b686a9248a4c4c95382d9069e003c11e853f02224642091c76d0d52048c16c800f047a1b5c23080110a8911861a193ec82471aa4922876d08c20edc18b8321063e49542d185b10246151606b854399ca4642091c12304e911863b6846101ae1aa42a0c54124aa15d42a182db003a0a248c84543869e46422a0c6a924051186092876308c20b0c84e82bf00220b0c35492450dae302c2d78d3501aa021c18a8127207d1186230845b27c111863b787630eda1d5c35482350dee429c91a83b70286244c83d875b095245ec230854105860afc3334541a14e1aa43b686d70b62520c29fc0d723210ade3d08685056e461a298c127022a3fd2297c275058248da287c00f20dd13fe2fe920a89fb3d2c24044fb85620a0a27cc6850f5113d6161801f225513ce837800f187113c60748c6089b30a9c49190fe89ab0acc9dd44b5a1fe44ac162403980721e3a259c0391ea5127e01c90ee893700e48f7443180721fc220cc03929fd105e01c881283ef00e40fb440980721f5a1ebc03910210f4601c88c4879f00e446143b78ec61d5c3d443b1997a3fba1cdc7550f51087e3db821e872f015c2dd85e080c3018491f4313ab7e3e1c7188e70846300e40ba838f116e22cc44f87d727123ab20f7c2971ec107a61898a768307081c200411f8b4641242c440f58b46171c42840bf8cfa2f648108cbd293900e65f5803917fe105c07a811f03d2323405f8c1b096a126c1db888b20fe32dc431885b08620f5c4728bdf185e32ec2048230817f00e408f8183017e15740e78ca883d300e408f8183017e15740e78ca9007202fc08f845503061b1c2ad855d208603a41f484732c3e0fbc07a841717fe306c65d84410761073e27687471785060e07a8c1b1962060c20b8bff087e07445224183882e060c25d8cb0830703d460d411f992e047c1e88bff083221cc45780f5082e2ffc6588c1b097614c208fc0f5082e2ffc0e78c1b192e10d420c887320fe047c65484b50935047e5ff8417086a10648328855017e14cc2ad84ef030632dc349811e830713bc27880bf01ea306c2ad855d082e00e42c891cf187e2f7c1f783f119de32340b3931f0305047e5ff80390b46337c9d28cbb053a047a0e7cbff082e15040e78c97086a29220e7c039039e1dbc29d41cf81ea306c0e78bfe817f14fc2a080bf082e07a45ba849f0a8214fc05f8bb283d3150429f80bf14ca) (q (ReplayFast.packedGroup 6 0x378a3f1d3fd1de63b747788cff288e24023e4c8911d1e063c27047c5a566532c38d45bf8b7e1c522cac59519f20a7414c8d2881ef007405580f687d3115485490430d8e15742ad80e907d11f0e17e82fb1c350ab632887e50fda42dc47082ad047e09d42eb86768de344a437890d28f1f29ec536833315111dc65748aa906662d423b4cc291a690b365da8a6905990a3e6ff828f1e99186e30b861b0e191d96b01932e8eb34f3487c45f38f7e17cc65e8c988adf115c2b7474583360684107403b8076304c67d80291aed01860cc80608dfb15cc2bf86e90ad91b262f587c8806f1a9c6f24033a80a00dc8d24031806635dc0188e0e8d5f1ea487a88610e311a5e55b84a88d174dec71f465b884e3a7421446598cb619649bd43b387ee00bc2cb882920d6217446583b30c6246b2344c3f70b2e31fc9a18f83105119fe1cf86088cf306d491c463fa126187461d463b9c96202c17c82e31d4118e66e586391fb23bea31cc29b1b01183e0448aea80bf019402f40418082012c0d5460ba08e3b6ca274609805216347da45858022389a2bdc5850af6190223dc75310e107767a581dc8397072c168876b0e360e5654680348397082c13081ca85a31dc448e875905a218ec31c860a85a30b4410587710ed60e540a080350c42151c06a940f08f601cc04c826923f2382c5558aa914221774261c67321d23c0a23dc2d1006a082c3b8876b072a050406a8547281e17fc06b847b058a1ddc727827501924d846fe8cd488f705042ff85b310cd0e563b287590ed63e5c68142d18ee224743b5886b09860b4480f8c2285a30b4423d820b0e920b143bb94b108fd0b4623d90250ee2082c48e85770c7616b43bb82c5230e44a413a87a124b2023c04482db004a0b441ca42db803a348416d447b90d6082c3b8891d0ed611ec0a084c38cfe335a23dc5fd1845105e0db80c5082d082e3b8876b04161c6c7b3826b08f5082e1058011058600d43b887650ed6182483084c30d9211bc8c18a8d02c228ec15f86f71cde008a261c6090c220b0c10594eb0eca4184306857d006a130c37b893507d64b0c495800b1e2d182600c90e089870afc261420b8586082a261c01127b60b0c2848621255e2b9c1cc878e89574bac72544958d16578221acdb114510e760b092eb1c8108f67b290091465046632386ed1fe2308a04fc2f705ea39da043c01f21fe08f201ac09f006a346c04390bd21aa20f2043c0351a36046404341cb9db61a3c1058ecb08fd021e6db809f010e3ada04fc03504d2346a01acbeb006a3adc6db883d010f0a3c76d8f2e806b00d41358faa806b027c7d680351e16021c0e582571d6e0e7421a909f02423e4c7f2829b1cfa02ac15782831f0a3e7c8ca834f086639046bc8c68886b00d47858257013e20f21cec0351e16095c0e5809f010e0fdc7c9909f1079072e04f85d7006a3c2c12b8eb70c1e3eb414e8db729823f9415782c4813f027c01a90c882531a3c0939182813f3adc76d8f2f051e2fac6db40358bae01cc11f82750252027c7d6868f006a3e4c09385b2806b072c094809f1f5a4a946db868f00ae317c2c88435006a4c847d480ff0416349a0e5c3ef07ee16cc7c941299f3e021c09486fd1f5904a67cf823f0bae01cc0948db71d0609d204fc605013d04a67cf80bb0c4218247c9939d239e21548358691052e0a9c3fc8f2e813f12542eb823f00e609d41ce858d00ae08a40028f93005e0fdc8e793cf1bde1abc42a80ff043219b483586911072027c06b8db6813f419404f81cb02524b8224ac5d7047e01cc13a839d073e16342dd8229102a21748e780051f250e7621d8db7086618fc7c941298d2e01641ce908920ca1f1424a9297241e04a47d184c3095518fe043904e8c1f04846db8fab012a346c1f782c301fe09e47d6858d0c1e3e4c9ce829d268e432475b460f858609e47d68609853a001475b45e59c863e9468a419588ce065205ac853016a10a47a78cf1041d177e2be87448a6f3bac33c44fd8bca2c3a270cd73198a386c1478e28899f0c142b18fae8997130c8fa438d8f620e320c1c1831c1512c605b8ef707710ad632084810c221df213cc2bf024e048400c86410c22082c249820b024e02542358647003219f415a83fd096200447b38a29289e074c644863f19a209e479a44b18eda42c42588c7906262c8215ac095024e102c00c86410c22191c093820b127a04842494127800a3c8c0df812709fa049ca74860f08ee3e9c45680191fb6423c36b4127880622b47d38e0d037e0ad445693d108ee191c7d381bf0c42049c08a82bf099e1db485884cb1d823d543e144cfa10a3c8ca2744cb863e14da15ac2b51f7d126e775907b0815082e10580952c3e3f6c105801102c2082c857961f0936470c7b381bf0a6a252c23b8bd90022132c1358e0b0bbe486c51d8f8489973f747b381bf0a6a252c00c867d21020254235840b0962470c00892110016003c3b482db0dee132c546949916ee2a82258c275057e10fa24dd1c31ece06fc29a894b08063b040028e0b099d082e0df84812c3e107400c86410cfa18448e18b6f1f7e03ec16241bf88e606fc23a849b058a097c270820a893709bc0df4463a336132c3e6420b88e6006498194490f762eea0dfc475093600643478f232606268c33e86fd17b211dc32087bb20c206fc3b68771223a) (ReplayFast.packedGroup 6 0x1cd447484570db11cd61c1876f0482279405f82710a761cd465e845708f1047e40c8581023e03fc2f585fd0e12168c0ac891d23161c4a40cc91d04e209ac1c1883325f21aa44e9937302c218ea08fc91d0bd617f438783831032047c1d38958903302fc384870f070618544ac85fd0242279495984788a9b09c401a44d593a232b21c1c26b04e239744d882711cba269400883830d2613542a693a289ab26941c184d50bbe1cbc65e44d587061a4c4d28011003e206488e8482870709cc13887f7134a1a4c130884d070626a43cd80bf10560e241b284d519e526a6349884d0e1e412497b49a5935626a42fe89a50b4626bc05f9255221e26c44ddc36d118526c65f7904c935f269413889ae9357269413889ab135f1fdc09a879c935700444d487630eae3bac4d589ad803e4aac1c082b304fe047a4d5c5fd0b4649544a749a98bfa1b52369c6d3041a1a941b249a584e237724d1c6cd09b21c4a46bc7c12231228e00a828117451e2e06b90468f031d8436a45e58bca3902364cebb15191976327865c8d0f0394327908d230119763d886768bcf51ec5bd454d803e20cc364865d10a50c7618e8db902720c4a28ec2c3003e179c65e40038442000a152c0c90549130e1a095b10bfa1532259c17d21c906ee10e8eb31a2e2e62085c6930bae2cf425989910022144c090811513d219442618d05167611bc5978b2102162c4c59e85130ca200444f48b3f21f62cdc318851d03762b8a085c5d7167a00444f485130ca2130c5898d0516762c842378b2f01d60e9c3df810b166e53640b68687236e0f1c3c08ae318da3f5c376888c82171efc375810b1aea1ea2261c5130ca200444f484751a0a2cea259c693167a175c1398b211346235c3c589e9145a130c2598fd68f171a4c4d188a30f162c4a4d1cb210d262cf459d85d7145a148c318915e91af2c840398693167a175c4518b1300f627a451684b316823f5c33988e129ea22a2259c2710d2603fc451847f145a085459080c7261a08843fb81ad28f643740b48b39036e12cc54192b11969228e5908b3d08ce2cbc32780e5114628b4063821502121f9443e84511252103459c8e6728f5228e0728b3d0c9e2c845a08fd70f5a43b4516478b964201ec3c580c9020d1e2e5908693167a175c3f688e10c6219ca3bfc77f0f1219da078c68f01e118360a190568af737dc6be8c511b1d0fae3e3847a81e3268c078425391464f02078c8d709062fac3c580bf0b523d9c04a88d721520afc078801101fe15ec3238bd92c3e341c7f8860d262a1d7c11a912f08ca1c2c1b6834324b2094c5ee8da107d63edc6928fcd09264fa402993d891630e5c458494d82c20c4a46bc01911ae269432387bb262a253423782bf227926963c588d7934a235c3a48f4b08fd26968c189a3824e235a4b8d13f085525be0328166929b4084847494b86da1ccc7c442bb85720aecac240218f6e2164010485b82c22574720454d8f6e0d0489a8c0d222a56c435386cf0d92497ca2a92fb122206aa05bc22124f102be05780b708c90a4e2a682931b9d191696187f7212915361498f3a817f1a4c2d180bf0a9a1a4c2fe8bf70ebe3fba306c76d0c8a18343b68c4f10b5222e0118a3a883b10742ff443182d610c216ac2d520cd1966292888a85ab0b5432c90fc928b068411248d7812a2dba39cd04725b63a5a39ac7350e72381a2ccc09923f108462cc8d328227485c7c24095822602547ed82c311ae1d4c3b6876b0422423cb0448d78586314a462ca3b0069010602092108b8b17145e648ad8e362aaa454c52d2309147613894dc886b10d445488ac85e30bc446282fb11ad0b3628e82cd1a611a5e69a83e908f11a2e345869689770a3c27084bb1add203e6a782fd1b091f465f28e3d03d115063fb83df0a811e1e70087871021195e3e887330e3e195c52041d9901e0762451c0110342066c7ad41e591461fb426281f103ca04224a1d4af068516e62dc85bb1e3d0e6e13b94b085ef1e8c1cd428f947a0a3c148829d1b3d07be17b82e51e5607bc6d446f18de20caa49ec5af28bd24d679f8b0d04a924c6347919092472f4401a48c39fa6371a33ccca70069160e6dc9583015109e6b018582830b0dbc33c4113858609e207ec11301f901c60c280708cf71ba47c745878b02161a09ec13d118503de00680f6806330cc01844fb815e13ea2a6c67b0a9924861099006922716bc9c7420583f20812180c203060102ce10180b28cb30b0c32c486b867621aa3d3d0bf0b111b167ab86c48bf3051c2fc422f845e1e9a484cdbb0f51240e1b59148900b145c40248e581623e3240cc5a310310d363db834c8b0f15dc2c3430183f20c02059c1f90165235e17282fd1c11231673b8f7705c60bc2256c8c51cf239642568e6c918b3fcc25d903091871334aac948c91774124a5d48af94de54c2456c0c512f522a60668434911f03240668970911738b492381ed26ee22d2438d15b24d1219e15982890e5e1ea242fc7af277d203e40784c090a70e9c23f421786fe085c292862f0bb61e248964845937a28a241ec37922ed20e659589e5163e45d453f40598a8e00d2024c04900b1202e60a853a8fc753dc01a405984821f1438d914f000a00cc20283fb07de1bec09480350fc6016440582f9068901667399011207a350c02c94470821202e9ab9013053a)))) (q (q (ReplayFast.packedGroup 6 0xa7ca8541139f9e044c4fe42358242099c0768095208d06be37585e0822b50a474840ed8b660afc09090770776460c0068575050e464205cc12508ea0afc07683590706045405c85b304ea48d496e82550ae60eea08ac0ed035e0d6411a8115024211d4092869717c90e0e11a8359022a048423a812507060f9c69a88d108f10f9e07681ae870703b40d780b908ea16cc11a8359022a0484237812528120e0c26590931ef50e0e1ac81250172045423a82bf08de0b0c2ad838310a10f960668334846b0d6408a80ed08ea11bc09282350f7e1f148de830a846b0f9c11a435981da11d4237801107ca0faca6b835915ea00d21f5c47507ca09ac2ef8de104820454090846f024a0fac23c909321050fae23a83e50bbe3784120826b022a03b4090812507d633dc6d9829d1a390fae1f283e78022151a1f2c7bf04820454076812108ea11bc09281af005a09ac0658ff7208a14021acc12101da090423781af04d61532185cd3521ea411208ac475161e03b408a81afa426082c0d7423581da00d208ac359022a03b423a801115ba088e8ea86ed005a49b208ac11501da048423782231b6a424c747422381da0904185871a822b0d6408a847501da004413591d515b9045608a8359046a156c23a85b301da0484111846f002236d419384ed16260fcca76435981da00d423a801101a908d623a81210b662f92076c475024a3f6c13882bf044611bc161823507d6156ca6590bf01da34d482283e507ce1d542be84f70e7e0d647c493e881db11bc23a81251fb62c3c09094cb01e2088c0768479242a1b54a3d842681db11bc23a81251fb608d4587812107d6532c2ad80f104460cf438584790022433430a842b2a5203b21f5c22328fa06bc1f544cb9d364e521f5c6d51fb508d61f58475024a3f6c23780110686565411a86d487d704947ed82bf044611d423782c30f7e1c2ca3e83eb0f524f4c85f91f10bce40121f5cfdb05861efc111947d0e1609c4aec83eb09de521c80243eb9fb653e49cb4383911238ba193c6c7208610a48b68747041e005400e890882b750fc48a829d02b5033e78280cf1d090c2e23a94ca837701ec0dd42f5a5ca52e216fc04d20d9091601780348387204c54f414b9466052c55341a5870a0834337417f8d9a56c46b5411f8d02115c429411d823a48fa04ec3f5013904760cf803f0346004400f914d08b22baa043c33f105600440cf803f03460594815801d026a047caf4947d023a14cc36686cf221e1dac3aa8747010e19ec52084fb0c3d047e08f811da54200440cf81991eb6068c00f811c823f00fc0b28139026a00740cf902b067e20ac950801103323d6c0d1801f0d9a1b3c887808706da047c3b583eb297a3e64a718a310869047e008819f03323d6c950833f105600fc0b28135221e26ea08ecf891186056408e95dc81eb1ea40e18504817f09b40788e970c361ce2040c2b3034901fe75482e51de900be50889b90662287a016c5c3080602fc1f784ff04e6047c34980f50b460984138803502fe09ac19382451e3a00b47698edd1d163bcc2cb807f005e4ff470a906b1bde0bd469f80c108663ba464384df1dc901fe74592551d52321c16f874f0bc6132c774402d8b860fbc13980bf080609c401a826b0d26047c13080f509fe0c9c122802d1e3a0c2c41087df00fe03fc955827304d613fc05f8327010209166a2829b19fd020615f8271023e1a4c130803504d603d427f85c307de02fc20183271e3a09147458f191e4e167c786829d082210cc6c78e23296a3c82017c0350fb6206c18593fd1da600bc04042458b46047c349826101ea3c7415f82a704e200d413584ff0b860fbc05f8403064e4954122882920d6217440d830b1da63bcc69e80d71af90c2e179802d17da50ec7fd4245848a224c1858f6a864f2fac461417f84e200d42e180bf09fe0e0c08f869304c218dc8f2817f23c64f6c48e85d7151a3a94b1f8587065650dc5fc82010ca2472c13f835c82ff13fc05f863723ca09c401a811f04c20e0c5468327065605fc6b845c3823e1a4ca3944ff823e1a4c357811f04e2098427f934f07060e5227fc5c3080602fc2f6826b0d2613fc24081210a9b54548c844ff8a9a17b41c1846b003e29ac2f68383023e58fc08f85a324aa1a4c07a8261070609c435a85d70cba2d44a1b8651151232d427f827f0d91197668686dd0dbe1b841938ae48b8717b4349811f07061ad42eb865d08d629ac59385c30f1a3434595465d8bae0e0c08f86930bda153405f826b0cba0afc0908b27232209dc41c465d8d6a3a94535865d11b6238447887dd26ca2d0c5a686df14061c0232eca6b0e12193c32e943716991c265988b332926263a357d09d0d0517b608f86d5023e168c92a8693213a1dbc3b184750bda157c1c089ad003e1cda31bc11f0da9135631b81c2874f074c514411f8d26047c2fe847f0d5e0b1208fc38302c2047c2f5826b04e617f405f827102420e9c43087c8842f0584089411f8bd61c241c185a30bae047c2a7870f057e27bc9ed8217123626e44f486d90a3e135210bc9f3042e26e2387c11f0a9e17f424146af8bd61c243878271196a199435746d9a0a61c4a08fc383023e27b42f587090b461b64090801f058a268c1c446d98db217f4384870f224e214c3b794ac8db317ac05f870f070611bc00f89e50482) (ReplayFast.packedGroup 6 0x11b481392bb050615f42ba8581261e3b7ca9882810dae0d3cb01843485030a64337415f82fe1a4c13482c107ce0b0c23980d70f82007c347871d23fe1b9c79e8edf2a620a04813809905320a74337820502be544c4b6428182fe1a4c13484730f821c7479e95310586035c76f846d05820ecc1f383a923fe1b9c87a867b0e361a1401a801f011e088446b8e4901120e0c4fc801d0502066416e8a6f086905fe349826905820ecc1f382c308e6035c342803508da1f0400f8249075247fc38d90f50cf6349c56e808f0442235c7248089070627e40cc828115ee0fac3b7817f1b8a2c4a1f5c2c310c50a0600e82810026202a1f3c2c301ae24c21d9c2c308da424c06b838584d224c21c1c08f0442183a0a8c3b30d2100460a8801086bb1e04117d215045d0d6e063920486b31c9c3a6435580da262a059d10d02b5004658b8eaf065e2f4406a8e4f0442092c89484a7264a1e84008824915360d54059925b01ba080c4c58b19144e349c5888b1305f6193c9168109163a1f9ca6a880724a62c52059cbd1065e035489480b305624cca1aac0fb296202cc9994151849203540088eaf13162c64513815122ed09261248315858229f2124c24900ba038c1618efd162e08742ac88b90fd6349c08442498586262a02ecbd100ba0b0c19782c114fa262c0c589f50d1e1a4c236835505f62fa407194d7058619a418481090fca42dc12482ab04ee035c64e8d8d06290d563298b1084933194588405d85862f4418482c114fa2c3c4c589e304320924236805d1621092658d82c313162c3c1608a7d14ba2c5a02ec65301c61a4c34782c30cd203248df87e5216e21f445e82ab234201742e0824904ee41ac4658be9062b035c6c18c591b2d05462918b0e829305440a480df01c2043a183cb112382468a17dc215144d0ba60639640857f0b0496941278d1e049a10dc63b0e96390417f82e91d3d08462678e4084171674108414b8682082c2fe814a8417052c49e871a8297052c38d93b30b5e0f040d5414b8b4a0efc0d584070b55049672f9015096e4032090cc351a5904662c58ed2822b125472540ff870a083472540ed862a578a073c14b13d9036e08a89e4817f0dac4a595028173146c4e0406d817202fc553801113da2cec0a782c3169601b40b08b2701b618c40908d68817f004405f89e5017e004416189ef0c6227a428d8125220d02fe0368011058602fc5548a1102c24bac0909339153902fe07381190f6e01b405f850926be082c376801102c24bac07683b70c9203fc10d9165052b28a4148c51f164103b63bc894b1c9502fe07f80e70416086c08c806d0aae22cc85b80bf06d6252c1bc891d2a0637448298531145603b450581d3852a332205fc0ff0f6a082c07386ed0436046400880bf0e6237440b092eb0c92392c8b294370bae39c46e48a29065e261a05fc21b01fe082c07386ed02321edc03680b9002202fc9af8121005a3bbc08bc267215502fe05f8d1102c212aa05fc6ed0f6e3d5c38c85d7286e19246e890a10e6602fa07fc2c3167a086c51a851f0aa622d440381171651039e00882c301ce3a945a89359146a449459e40e785f6086c9b288b5100e22cc43e90b7116e21041058309002203fc1ac835508d6074c595893712662c7ca1182bf107229fc14a829118ca468418380e70bc5074e31881d286ab2c3c22283e685f7086c9b288b5100e00441ac83551656111417d43598a8e4e04b2042fb857e2a22105c06d0022082c0b092eb02420b4e1338344841701b400882c3006a38940b092eb1cea18c4a7b41d3857e03b208ccf890712004442282c3023202e400882d303a62b6456d82bf088a29e20e9c119057e02e400882d305862a9c5548a6d0a4219442ed41198232004405c82c301de2d3c5a989f3043645fc1618b530ca20d6208cc0b9058604645a58383058602e408c8b4b0f5a0dec31a867511b223543a88b3a823304641bd86350a42086c5ab82fa823302e400882c313de0464092c651057e273a08cc9ed0a421d6c36189e882170fbc1f48d34812b09f4674406da42601b409080f1012a0044161820b02321c6c3b6824502c2074a036d21301e2082c016806d002225340854095857e0d6c07880950172004401a862100da049416180d51d4a28ecb1f835d07d657ec169821b13e627c436194910bfe2e6a1f5c35b01e20044036820b12990f9e15f8a7c875f18c449c4399a7e62d521c1c651057e2a1a1acc2bf15150bee1618b3d0732144a12ac8d111d108d677c8d7f08823b52089c277232103b6afd9423150101b612080ed0226001411a825500da32ba12ac0ed012a044c1208125046a0bec12a829d024237da12ac0ed0226049411a835904aa351a1acc0ed07f6044c11a80ff06b20ebc80a82558dfe09521acc0ed02260044036803504f236942b142fb9fb619e211ac0ed0226090404a83fb000a08d412ac06d006908d609282c301fe0cbc38d8235165618c45a84235a0823bcc17d8e9082270014090914f01da025411a8113068a045655e8a288227044c0028121229e03b41fd846b012a090409280ff208e1dbc0888eef232204542218437212637a211ac0ed0022279408980050242453c1fd80950482049416180ff208e04444f786310229048e09191d082270e24090914f01da02540928011046a044c9b98ded006a)) (q (ReplayFast.packedGroup 6 0x1a2e036868a8e6f007c45d4735803e1e9a394c06d0eb11c9e03689a08e2701b444745f3803e17ca022c01f008915be00f856e847b01b411e470f80da4dea27ec06d09f91c2600f8c98886b01b421a41dd80da0772123c06d048d135e03684d6856b01b415a46e380da4aaa053c06d014d1b6e0368862856f01b415b46c980da1fc21b9c06d06e51b1e0368da2894b01b425245d5803e175210fc01f043d01a603680688d5f01b4440469d80da3c9234bc01f1f891a0600f8bf88cff007c7bf467b803e560233ac01f294d034603680d08cbb01b43bb465780da356231dc01f1aa5105603684148c6f01b47a5461f803e531215cc06d0571186e0368fd08c2b01b4511460f803e3d0a033c06d00cd050603681408bff01b47df45fb80da25aa2f6c06d1a4d17a6036963c8bcf007c45545e580da25b22f1c01f22b9176e00f907c8ba3007ca9f45c380da257207cc01f01f1004e00f80128b83007c97c45ab803e4b9a2d2c01f0bd10f7600f83dc8b3f007c93e459d803e414a2ccc06d281d165e03693cc8b27007c92f458b80da25922c4c01f0f8d161e00f88d28acb007c82e42c580da0b12112c06d0449155e03689628a9b01b44bf453f80da25da298c06d1305149e0368954804b007c012452180da262228dc06d12ad144e00f85888a0301b44b944ff80da256a27dc06d131d13de036899e89df01b44c844ed80da266226fc06d134d1346036897c899f01b44a944cb80da25ea25ac06d12cd12ae0368960890701b44c2448180da25a223fc06d12a111ee036895888eb01b44c9446f80da265a235c06d133511160368480887b01b44c6443180da267220dc06d13011046036895e880f01b44ca401f80da007a1f9cf8912961de21f5ce751bf2074481c43e78c622c821e7c7bf02be1f1418541a5834a3b7a1dfc5a9249e497c23d42178316085a1d9c06d08fd0eae317833e870b01b471d433f81ae2c6218acd250bae0eac9f4818b088216346f780571e1e095c48b430f8eae247439786cf00260f74977866121510c1e3e7888d11d10bee3dc846911190b0e349868f188650245f4829d2a12315a14cc68f06d6195c57b42818b26163476440d78586262c17d80d716260a642368b1115362c74161898b161e149c513946b018e0a041ad40d78586262c1608a7d0d1e0a642368b11144e349c17d8b13161e035c18392050a522c543f28533216e37fc6648be909690a661608a7d0586262c14c8b17161e297458d429985860c54029898b162e2c3c589821d0f250a063f3815326dd04560b0811480a70b0416180531a4e035c14094cb1d5e2fa414c892d0682088419f86e902be24d43c242998e821a4c347866902c212540198e4b1ace35a46ad876f0aca10f46b242818cd20b0c06b8d270d261a3c9c68be904ba0d047578161092a00cc6a78e771c96359c6a88c5105de13846728d5480a70a04496834102be1e149c694cb0d2646f4347846d05821ef43cc87a10dd21bb45f494c1246e32e400a801714b60a642ae8f3f208624d40298b130d1e251ca768d2b0da210446af8b0e85331a3ca3e81f92aba2c3a145d2150daa443c145428780da120a124c02d04e9067e1c78430821b27a45718331154102fe0b586e3079e1a7418740a5845219fa04cc0bf1f11023e8bd85d12b3248c2030ce4b02a62c82018c287011e092404c94c1006a00c40af82c300e6022413482c1014a018468c89750f1e1b6c3f58ce511720bc45fe8aaa80c30b0c00f868f00c2067c5bc8f491a5e04342ba83bf02b50a1ea60838484931a4c02f90cb0582092413b80a5006a057c16180731a3225d43c780e30db61f943f590b7117249dc1554249a1960f9a052c25f006244a404c8ce507cd0266134868f2982411a021c1110da900c61618599011e0b0c134825f0d26409c347866917e2026401a8249151a4d3c0218cb90062464495d857d258654c476f8239053a2074809903d014a3fea021c2c30582023c1438035151a2fc4134825f204e1a3c02187292532464204cc2c30d1e0264134828717e200d48c88345296e0be4171841b1d510a1e1618269204e1a3c8f69046834b4dac0e8900e811f1a4c02fd25d00be0a640af82c31c0642a44798f3d07e61c6c8ff91f50765017e02f829902be0b0c00f88f323fe1c6c87a8f3d011e00fc8fa808929723e648078b0e811f23cc79e815f05861ef470190a90532350423294c121ea19ec38d91ff003e0b04134808f01121fe40d2801f2972134202fc29902be0b0c70190a9003e23cc79e805f015e101c1f5877d08ca0a1c07c853e880f5304347962d11d1017e87a87bd0cf61c6c8ff829902be53041618e0321521a3c02f840717c906962228421002656a40d2444591e61c6c35191ff094506960d28862880f23cc79e815f0586380c854829907e7350423283eb8a6a13b41d9d0f50f7a19ec38d82c3003e14d4a4280130a79017e00f803f23ea0ecc02f88e90c3e57b4aef43b38112047214cd4c104d224c434794c105820ea4b0b87e285030584a3584950712392a0bfc5fb187217920afd25d02be05fc349826905820f9c161847301ae1a1401a846d0f82007c140808f0442235c724808913f206640be817b25fe3b7ca9883b320920a6433783570ede3b843d443b38ac610d2140c15f02fe1a4c13482c107ce0b0c23980d7006a) (q (ReplayFast.packedGroup 6 0x1ed447f41038d9e1d543db87a90b3e1bac8478d030ed61dbc04486cd030a0db41e4861d299a51c4081814b03562e3c13481bb853634aa081c7550f6e1ea4375876f06da1b3c2cf8d030d9a0f2430e94cd28e20614081808915462a94975941682470eec0028123049106160b08755211e1edc68184990ede04741b2836c823b07e41008203035240b43fb41038d9e1d543db87a90b3e423c681876f0d9a0db41e484f904fe0de4081910f048a08040fc81a9010e1fda081c2d9001e190c8348d0081132a8404483791459022608e876f020606143db81bb0f5232f48478d030d9a1ba43758035021a052c044911112220b1c58984d3012e242ca8242c787de0b1a044c10d035624bc0448b13058f059c337411d82061b3c0c287b703761ea40a086eb0dd232f48478d0315421b343bc836b02220efc086811d035624bc13480891626059c1e088ae823b04340a39111122204747cc823d1676429416343bf830a06ec8478034823b140c08e803f0fed040e0c287b703761ea437586e9197a423c6818aa109de28b45718b37042a0e3c0ba83bf283208840a58d490a662c8459c81b7082a119c2398b2f167a03943278102882b2c4c32294011a6a19bc17982692a610efe086839c83771b3436787b70b2613641df8509037650642778a2d165e27a42d087e510fa10541e2850516261c0c7558b368a0b1b3436784f5167a13bc2c98b2f09b228b41df85090b421f9443e9173081a10541e28019030a141459093690a2e2ce22d0c4ef06b62c820ddc6cd0d9e13d459e8b3b0f6a0efc2848593003213bca2d8b2f110645cc970840d078a4a3c89a850525d627a40dd8b12877f1b3436784f5167a0efc51685a1167645dc27745a1945a0efc36686cf09b213d459e8a830b2613bc597821501c6179408491010fca06d40db887d15f62ce48b985331199166e0638b20877f28b41bc8aa0830b2a84399905b03090b1e59d8b39259e28b20c2c185058e213c406873109de2cec59c92ad14590b1e39987570eaa506416341858e661d5c0c282c782c20efa0c2c7310e661c8482d8afb167206143ea82c715c506160c2923b14ad07f60fe872886ef0064a14435b842a0d6a1acc37706b1160e2cd8e1c8adf1b3c36c456b867a344a27cc00d114503f605880fc89af1a3cad644bd8d1e15aa15dc18b0575129e00c8478845308a430440b58c2202d20c8c2190321126609b8e4688ef15bc80b435f8d26135a0c0c18106bd0b5616a8fc288eb12f4189441d8ba233f220aca8323422cba1b0c69509f10c7e3df855b20761a0c81b4223a6fa15e20e5c48708e906fe2cc873882530c7c848407f81e2072a00cc1270032050434781bf04c20b14139836101e2032c7cb85f30c26421c0fe83df28fa072c9604041806a09e403f401980321a3c16240199db60b44347801929620eca00cc25f05a20504078871b0032010409482751c56092c1118beb006a2a3409d8926844703c40a0871b124504ee3fb894e808303c40028041027603ec2d6868f0e9211dc20a413b81e20b440a0871b044634d406a813a844703c4a6b8394828305045e5875f0ed616a434781270e9211dc2af81fd082905065e5876d0b521a3c3a4801f97d6513a00cc127243e03c400c81bf04d2007c2a0822323aa107435486b30b66050220ec7bb01e20064134801f0a821a3c0e5855f03fa1b2200fc0190b5a21e400c85ad0d1e16043204019803e006416c868f08ed04ee07880348033129c1308019003e1a3c078874902761c6c87a86a90932366209dc13701e204ec09381bf083a06ac007947f0f962a34a76813701e204ec20e81ab1189129e09b813b01e20b4420e84a70b4209d2253c13b026e0b4420e868f01e2129c13a8749196a1b8a253c68f07651076078812729c231aa00fc01f05a306fc093401f894e487c09380f10f76007c168855e803f049c00f80f1269e088c8ea822105a2107200fc12701e2088c8ea868f0b521aa49278bc10f760ecc2af801f0b2607f437a87371c7209d2253c68f0cb9107607884a70b06231215ad02f0351088e07882230d1e03c45e685c50bbe172419581fb1fda10748fb414182c2222c01a41278d1e191c093868f01e20a1c76d8019238605043b3868f050e2f6431d867d08ee111416282b501f6496c1ec8f2c89bf10d45558493aace36da146c7131452031426f41278d1e0a1c34785a90e9200b407886471a0e587c23b902117d61db467095b1024e4da414692a109260e9a39dc52308911a962b1929305fa383a2f0c53f08f60cc4241428390ce0a0a047c7f9011d1416375948b07ba0804a4a85050bc117e6352873b0a2517560a5840a84673ef47204145828a00920f4ca6703d208d4272844105da08ca0f4cdad1aca0bb46bf40618f761dec8e287790e5e01841dc882503d216c467941e98ef647143dd87790e5e0184216800d23c600746b891e5219a209457b81f30ef646ec7ea8a29155e392c8f2877b1892412433f85f9005a095c33088d10ba901863bd94cb03e6478c0f48a29155e01845148aaf0ea30dbc580474fa9de03a4205474d989217521dfd2eb20b6392a1c1c0d32079007e00f83be85eb007c1c1411d803e0bd2036c06d02391d2e036878a8db3007c36c474180da251215dc06d05751cfe00f8fb0883b01b420e473980da216a261c01f0985) (ReplayFast.packedGroup 6 0x19401987b717d6022424d801301b2185c25d40d98f52423c3758bbf0491021e02d8beb00ca013c030803301121b3c1d983bb0b3a423c1c284ba80bf0184222859d024e019402780610066016c36686cf0f6e017c3bc908f0f52167c04383851d7e2b4c1434087a11e1bf40d58123010e08943d4859f211e049c07d856920de366c10795251d7e10847cc828e80bf01843db87990e6643d402f8087050618da068c25d0e99021e006906e80bf0194019944521ea1b3c2c387330eae1674032804f0066016c04487b7067a0974833866100be3b9c70b84ad1caa1b4468792f51ede170c24a807b25da0552032c16100ca1e646594065809e00cc0b083410492016ca0c812712221edc3bc8111065248dc715813a809f1b3c834803300b60224007804f0096011c032876d022e1bac3858c39035638d45f289e480cb011c025804f00b605045f283a680c31b3436784f50a3a00cc3db8061000a41bc00580652bb6176c847852e80cb1b3c03083bb0d9a13d428e83fb0d1e016c3db87790e9a097487a40618d9a1b3c27a851d29821a3c019805b0f6e1bec03080870ef2479433f87330e6216dc7cc806505f623a46688fcd1a4a2f147dc406580b61a3c04391e52982019402d868f0f6e021c3bc873300c21b3436784f50a3a530401993e91a6a33441878254810f1b3436784f50a3a00ccaed83b70bb6423c37580ad057e41d469a80d680c31b3436784f50a3a5304347803300b61edc239846d00c2576c1db908f0dd60f3c0294061a3c64794030830719a24fa2032c2991faa2c3a019c03304de021a019c02d04de00ca02fc7570032016c04483dd1dce343c0dd8b8e8067006436686cf0ada167c87a8033007a435406c8f9c80674afc134825f00be01941ff809702c200cc1f7805b00321b34367856d23ca044437680890df600d401794f70a5207a46ed82350b72303a032c6cf0d9a15b437695b121ea016c0448101050e50640b08c6b02fe2b740d2802e80bf016c00c86cd0d9e15b48f281110dda56c404494c102be0b0495f8381140e51c462e805f012e3e64a7b85e91be9016e36686cf0f6e1dbc3b5875500b60194a6084f50a3a340c3d4908f01a209a446140d1842e34943748fcd0df60b045f48281049214bc15f8c45002a244410d80d1035626d42938901018a3702032c6cd0d9e019426c82c4810f00b465f40658eaa423c0248755197a1edc68186cf0ed6019484787a90dd21bac2cf808702064744126890b055e3afa081c76b00ca1d548478cbd0f6e1ea4375808700b61dbc124800519ce102c0818ad3088a14cc32d41039b863d6442240878d9e1d543db87a90b3e1bac681806500b61dbc92e876b012e021c92e8845088a2fac6e185330aba2394214408788ce14d44228beb0842370a032c05b0eaa1dac3b786cd0d9e1edca6583b30b3a1ea48478cbd0dd6167c0328115020604040438d41050e119421282f48207423c65e94cb0f521bac03281150b3e51141ef891122222fac0b38287290a119411083b9221633ca032c2c70cde01949f441018f6e41ec9878f3d0add016e02d86cd0d9e040c27a859327320eca02dc1b50d9e1b3408185930a663d3c080808902d2053c0b084f509b21dac3b787b70df6072c138833d1cea39cc731858d073e18141d983ef0aba04fc34595b31c6639a412c822d0d3e016c71141cb8d9a1b3c08184f5036a164c3d08f41076506f619885ee836b06d408086cd0d9e040c27a84d906f228cc51a893f141506d60b481010d9a1b3c08184f509b2164c324850901121ad424082bb029e11bc27683730a0213ec3da855324e203ac45b88b309064c0444b887d078a13042288485081a466c61b81cb080d05a608086cd0d9e040c27a84d90b261924284816908fe133c27f855706de146c0da84ab0572154c8bf88b3216e074a0dac4ff0b8605843b7853313ca30c434c841082d3040436686cf0206164c04481690a6627940da8153048906d636686cf09b2164c3b78509011226cc4df89c5037a468c20789b710fe518c28788a704ee0f2488281b109ce121c85389c282d31b34367810309ea13642c986490a121bec0b489c7139226cc4df821d0f6a31549688c9f01c606d20b4c37902031b34367810309ea13642c986490a121bec08089b50a4e277c4e689d9042a038c0b489dd0f6a329462a92d1036b45fc980858d241905a6293853313ca276c1ad915b2345040636686cf020613d426c85930ede14240b484b5143a282450a8219036a286c2998a29143206f42078a0f0202518c03d8277142615ac1e441b5927e12d20b4c1610d9a1b3c08184f50b2602240a68169088a134429984cb1e9e1a6420d4169842602240a686cd0d9e040c26c85930a120d9429982d901c605a45658abb036e031c8c688ce82d31b3c36681030b261364044814d0a660b6427a83bf01c60e4410987a10eaa1dbc28486b5036a2b040b48435021105a60db8213029a1fa43f2889f112e21f4452840909824b843c38169090a0f1426d8abe836b20141ad87e50fce42dc40390d7119e09dc0d881b506ce2a621dfcacd158a201456a4365842602240a686cd0d9e040c27a850906ca2b5c2a988b51172201c3f5890c86cb02240a68509030a2a9a16cca7514e62014538424593ce11ec4f2880513d504fe09f82d926261c3c3794185818a))))) (q (q (q (ReplayFast.packedGroup 6 0x51f40fc846701320584975806505a21efc02280bf062639dc05484030d86121463387150e3628e44f98b450dba0cbc1de40bf81fe0564a7c857117ca16bc66c85f9226d00be04c816125d601943df80bf0bfa03448ea839d1d8a1c6c37e8cbf0bc200bc3738013018e16f429d80ff1ac64f1432194ef0b563052068c5fd017e02640b092eb00ca1efc022832f01a214ec07f873d01b253e4385908f0242048c279906f0b5e466c09fc00d08ed048e1688d5f04de53bc2058473002a1352090d4f9278a4ae413794ee81b31c5473b86dd0d8610c451c89f3168a031c1de84851ac6008c985919a81a317f405f809902c24bac03282d10f7e0114010801323f614ccaec8beb268239dc2518023000a57cc17780d102c24bac5b5834f09c1034671b84e51ac502fe04c92eb00ca17f423386eb02c20b4463380130a7603fc0c0856b27ee533c8628beb16d230ac0518d5e80cb019404cc46708e619c2032c2d1145201140a9843d042a24cc49b816113ca0194591816d1cea305c2398b290bfa39cc2c6866d0cd6119c58f80e50ad62b7ca7b81bd0dca067c0c987fb10020f440d9884310fa02fc30191cc80cb11cc04c82d11452019402281530dd605843df80d10dde17f438a8013035e03fc80094ce81a3119c5948b1f087a28a41e292e110fe221c40387ef121902661688a2900ca01140a987bf2232058473840658a2a14ac5928b2d00261eaa022c099008a0194226844481332a8400c80451552034406c8aad0daa1aec04c904081b31eec550853f142201942268045153a040c06385290a664464975816117d63592068c065089a006402280d1155a004c3d5810281a314fc508821500ca01145548a9d018e036204cc62d1539019654f809901a2119c0228aa90a7e2a9c30d87b500ca29b4071865123922a72032ca1100ca00841b5804515522a9c3da853f153a148c0638a931fd101965538045155214fc55692470a4a22d443d8a9d0c5a031c224840d00ca1df2068c53f1536016c90f8aad008a2aa41c48f890c5e3f3a04cc09901a22aaa04cca9f142204842338045155214fc55391eb116a21ec5538045155214fc04c80c50efa2a7420681170e7504860228aa914da19442338aa70a7e284410a8045155245fc54e8117808a18c455441158bba1ec408a88e311f21c1ca1541158fde200c73281f10be10346508804515522a6c2ee8114808b034429f94c125d601140b08d6281a3045c068846d153d034629f8117142211cc54d80d1155a2a74063835b0fce21ec55086352705045e0688aad0a7e2a9c32c8a1081a314fc0918aa71422014c54d846902422a7c3d98117153a2aac0a380c70a460d6c01087e706d64dba029caa7153a014c29f80c70a460e9407180d082475304347853f08e62a745088a9b1542031c1d6846d153e219407294cb088e1eac5524121942214fc2348a9d153e031c29187e0822f284429f87b30f5e2aac556801329822a74550814b018e548208aca9b153a14fc0638aa117d621941208df6820714fc5528aa9153a2a7c49488870fde0d6c508410181ca3f2a06cc0e50d6d03461608a6c80cb2aa40328a9b01332a9c29f8099233a2ab204cc3c51422186c55381270a7e031406c8a9f07b22a8c0688aab00261edc04c935f0a1245da06cc87125c1034636f84c703e2088a032ca11078a2a9c55487b50a7e186c032805b155617742ac9493116e21b41fc80d10a3e2a82068caa70f6a14fc30d855911721fac45a8807121a12fc550406594222ab45548aa7233a14fa029c53f0f661ebc555805b15590116064950c802f008402d80170702004c3db805301ae0112029c469008b1c6c0788267058a18dc13f8044802f004c38d826f00b6005c85480530765005e010838100264b5438d80f1224647ec9a08ab90f6e102c63086c5002e443403282c108e61a3429a40658dd211142ae81dd2a4a13c202dc3ef00261edc02d9219256641dc60c8ab92682002c0078a5b0b7e39aa02dc10101b2016c06889e517d6019413780c927850406068806500b60fbc0098161020216cc90c92b320ee27945f592d50016003c638872b28123d546a5410187de058407880130f561edc4f4831300462fac2ae84a513ca1bac5c8847881b30fbc349828681a30d0403240898026087a032c0650112004c3db87190dce1c6c00c80cb0ee63e5c88a83ef02c21a4c02d92b313d2004c3db80232ba2098c87181c126b60a1a044c07300261edc38c86e70dda1c6c34980191f2e0fbc044802080cb004c00c87b700ca1c6437386ed0e361a4c7cb83ef004209cc044c1ab07be24440468c71050e0ecc23287ab077204ea032c0130e36016c0b083ef04e64acc09089e880b70fbc009807b00b62fac032871b04e6062c0b092b31bda04842cd406580f6062c0b092eb04de33b202fc2572321016e03d8a2917d6032451683ef075a337490c8dd6809f0314083403380261edc3b985a506990086009802101e2006c42c92d48043004c00c8020802700b4032803300b6022436686cf0f6e017ca0c80130f321d5c39987530e6243d402780d907f6034206ccd0f0fa23342027c7570776252c9f481148027050402d87b70ef2013c0308033002641bc00680d919d20b143858e2a81b3016c3db877900b6017c3db855f03f2021e088894e8027016c02f8087009e) (ReplayFast.packedGroup 6 0x3b7c13981e280cb018401c8003068208841f787bf00921914514814b087a2fac06286e31dbd01262f586e90e3900e621e805b00c20fbc0018b2313ca1c0c58f846d165201ec59687bf243e18bc6a2827304de43d4024896f2679000e030843d00060194587803904ca016c9cd83a9067a27947768a7f16524d3c8de80e304e6096c1568e648073019458780030dee018421e8b2b007248d44759325047e01bc53f846d01c620d4594403980ca2c3c51489210006061c37b8061087a279403d803908da0b0458f8a7f01ca430c32987e5216e1c9c11f832b065e065c022403980720196001806100ca0e2c4f24065964201945958003214e1214514814d013202f4404889709821b0402240bd817a026603080990f762c84001923505a228a437b85090a2a11cc2af8b2503f21cc43d591c501ea0444a5740bd813201945958b21145205340c5800300c2429c05e804502c24cfc73885330a1d02f6514892115f2334489c409980ca28a40c589d680cb2c84017806080732ca459589e5000610f458784fd022a0cbc7274003964200e4594806108e62c3c514843d000629fc0718adf00ca00e4594806108e62c3ca60869308da1f043478a29000610f4110817d28da2fa48c89047018a4ef476f40398cd228a40018adf00c200e43dd8b21013202f45958b250f6214cc88c89e509fa328c16886b50f5502f651481b7007219a4490843d000629fc0718adf071e018404c8b2b0f6202f406c8467161e1774a3a883511b6238447881f7061a4c8a05ec38f13ca2bd4b15409980c210f402d8098807300e45144099805e2c3a032c9e502d605340c84039800629fc328843d01c60262001c06105822ca400187bf165600e458785dd145201843df87bb165a2c845c6852b063d00e603080030f762cb41608b29087a119c58f80e50c9e48b4514400380c20b0401c8b2915be10f403280d1164a000c1f78467163e45cc4438a29087a03941c78933126e24840db90c302120f5c20c8029017a05cc087400381a2019403082c116522b7c21e8b0f01ba2cac64587b10bba27943438221163e03ec7f3800307c60e4a06eca2905822c3c5928b29087a016c09040d1945201840a4814f13ca034403082c103ea0ecc595866501f635b406e877c829f01845908149165a14ac49082c100722b7c21e816b029a4ee459586eb005e2c3c03d94df21861ff458f88070cca24ec3e68af88293248403082c100722ca456f843d0a6644644f28149161e119c0a04149887a016c6458b2a80cb0b0401c843d14522484032814186922c7a032ca29081a01841608b2915be10f4233866501f61df458783e300ca2cac64589e501ba000a090c5191659000e592806105822ca456f843d191627941108fe700062c8409086970cea4c3405b804b01e2411c091d52523210486514892115be2be4164804481bb018488c85090442118c06e947b16422be44068b2d120e0d62032c06108ce2c3c3be866514522484160843d00b62cb47768065164a118c5908af906e20112032c06108ce2c3c21e805b165a28a41608519165100e659087e7100e2b7c030843d14520484592812313ca0884032947b165a14ac06e803903d6528206ec061044251ec596817d12423f9c81981c7038a1cfc57c81db016d00e64908b290fda23843f2887d0fd60e3c0308933126e037407d8409163e19c40d9864f173a2cac33b86230c4e00e439191cc824728a44908b290fca21f43f487ff15be0e3c030843d02d60534a6f8b0f08ce2c7c07291730c9e102420681b126b60262090ca2916421f9c403843d0a2a06dc09089e5018a4822090cb2114522ca43f688e10fca22943f488f110da2b7c03080650242130c59586e101b2119c6b68b0f0efa17741e287010efe25041fc40d980c20364730412180c2088426e8a29165a14ec392855f090a4c12030c43d024604842348b1f164e018445c87eb24d202ec45990b7024e0b0453f8cc904ee1f62030c43d164e2ff40308b2a824310f45938b290f6a05240908b1f0282138a090c1230292025c0a78b2b024217f42ea41218292048c0a78b2b09662c8c0908a7f164e10f459487b5043a156445b889f078a46649258ade829f2c9c14a8b21164e10f40918b290f6a08742ac88b90fd622d440388b711e2052404b814f065e0cec56f8fb30089053e21e81ab028e24345144149964e10f451480c513ca2ca43da8615044622d40f68807052210f451480c524122c820a0cb2716521ed421e812307de24cc49b818b14520314590851f0446052447f4123961e10f4091805b165a2c9c32c8a2882470a1c21e8b2716562ff445c87eb043a0b0453f80e32a1a0422030c43d164e08749b28ddf0aa62ca4596850900c212f43988f9882432ca421e893f164d043e0b7810e81ff004c8e140d9844251ec2338473020628a40a9843d08ce2c7c072822128f62c9488e850908e601945948921059e06dc3f387ed100e23848998b9c818710f42338b1f01ca28a4110947b164a06dc88e850908e60fbc490818b126624dc2438103005e054c59586df0d82076426080c3017a225444c889b08a61fbc26283cd02e2430a068c4731652119c58f864f087a039405fca29013348b45964065965210f477687b10f6a2cac593805b01322c3a017c2d1005e01940108013292a1694aed4065805e)) (q (ReplayFast.packedGroup 6 0x3e2469240ad84de057a018c26f0061027600993408133070c4f3407980423e2203bc07704ce1a4c3478beb18ad01de334809900f21e140018693013a034c03b883b00dd01de03b8693261637da03bc6930d1e40f404c80790f0a1a4c00180d3107619a4037807701320eea03bc09900f21e14349800301a620ec2218669067e02ec2ba857700ee02b424e9036815b1a4c3479155179d01de001869301a6026403b90770d26000c069809900f21e1441d866900dd01de04c80790f0a20ec334833f0d2601bc03b8e6a81430ba42cc409980061a4c5f58469013a034c8498098813b1a4c347903c81331a4c3478be91b2d01f6913811b070501e63498beb0d1e09a462b406f881634d419f406d80de4f2c15e404f8006013c01c4065a01610e480c404f84a6068c168847908060fec0278d3919ba10ec6a2404f8706094c23c914f0316013c6f18df9000a554c04e82df1bf5013e1c18479229e37ac2c78029009e404c0028ef3013a240436085e4809f001414e9552807300e4001804f04a6519c036404f8072066c05080650006013ca33807d01e2088404c807917c90266a0c810b023e1c3203cc10b0bbe0172032c0390336088403c8065223a51ec31f805d0afa15d405a846d0c6d01961c4806480fb08843c8861900ba446203cc03928ce000c129806d81e211e2032d4670072000c129819b04423abc0788dc31faa18fc41f405da5be30eca69820e809309c469a4039809200e43e0804f261a052c2368693061602f436d40498072012402e80348093013c986803928ce02b4495806c8073013c9868147044206b43fb854102f201e4514806500720904946807d0f7e506424c8509009202645778b6109ee08541a58b01005a032c89b40998bee3b1c016960305ca09ac6914049a51a2abcaf8804880fb4a3400c8743262601f45628aaf158e078a03ec84d0bae026458c8aef16c22d7c35e837d06662d7403e4099a51a17dc13587648073013c1ef82212216019403c8a29009e15043fb8221035a0ecc9869467164202643df849900721c7487a8d3503fe2c645b084f7155e1eb410a837116020da473e827481331b545c68b9b15de2d7c55783331f5d019603c8221009e06b40bc83df026600642a087f7261a51ec88e9467209a442c6418099017a019459089150ed217b205ec0130e35026604c801328e50266590801902b501e6110804f07be0ecc98680790f7e00e404c947b00261c6c7cb8465077232d4371871a81330884027930d00f21efc01c814b07be04cc00c904d013234d42fd8b5d1bf1026603c87bf013216042bb802d0e110266110804f00f2506429d930d0f7e00e41d99111290a170203cd4670442013c1ef81330a824c3403c87bb28f64134815800d0132129a032d0df2bc6019204cd0db2a6a10b203cc221009e06b400c8541261a01e404c8a2117d611e204cc0190bee078c3b8862d1ac101e602780190a822f44a358beb071255aa03acd2f17a201d469a9095027a45146dc40758e861a0c18e406d8d2634d2032cc291a6a240c461404f80ca3db42c281a3044200640279419223a195c22c80f928ce1b544748924809f01947b681a302be1614a3383b3009e1164253404f80ca3db413482210346057c0cc82b50766117407d879d0272519c00c85851642013c0ad853b003a004c3b7828b19e501960d1811c809f057c7b6804f07661e4407c855b0a05013e0af8f6d009e0884677826904e651ec1d9806d01f2141c3cc90f5243e1b542da825f0c1d013e22f83b280930e247e040398c8a171c2e7871c800710f45148065000622843f58039161e01ec027403980c2119c514800311421fac49081410879000e01c8b2b00062c8c032806100921b7c933848500ea53545928811164101d659081f900062c8c03280391656018402486df102251ec592406580c201245148003164600e459586df087a279459080c3161e031403282c108da29fc58f80e3078e3672032c061009228a421e89e5018a000c5918b2101862c3c4908039165624cc49b8b290bba01d491086b500ca04243f287ed114a2384339877f0c4238043d58b2480cb2ca44f28003164601840248b2101862c3c01c8b2b087a24dc4998a291242031403a92210bba1b7c0f681f100ca1fa43f387ed113e201c47084c50ce612dc257913280cb10f406f80e103da00e45958061009227945908b2900062c8c0618b0f126e24cc5148921018a01d491086bf0d721ad412180650bba1b7c083807901322384a1586730efe192c3268fbb0c42205c42487ab00120ce4592848b0a2a22744a44099818a20340f284b7095e243203ac5dd0dbe23dc47a87ed03ca2374083810909161224a15867300ea01e406f87d30c961934315881480cb0314360815306f2488447b880d0fda075a024c003164600e459586df00c210f402482c108da29fc58f80e31452019458783c72342031486c4065809211cc030404994522cb401c921f16422e342958b2d087a2fac077837f018a37fc6e690df1c0900e60248039161e018423982c48093000c5918039161e01842b58adf02ea0e3c168843d05822ca40248b1f0ce2039432789e5043202fc030843d00261eac5148417164901262338060807301843df8003087a0fbc02d803904420d040a580490c8a01941608a29087a487c5f580c501de) (q (ReplayFast.packedGroup 6 0x3920a5c2331ce50526b118dc31641050ea58808e82830eac58e413f87ce047a09ec2a701a504a62d18536806300c435741038062040a03ac03100e904860188e2e823f00c459e411d80621a2a08bc0310e6904560188ea4822700c43b8410f80622802084c03103b903fe0188e5081fb00c432e40f980621d0a07ac03126b103be01885fe81d700c45de40e780624aba072c0311c490376018945c81b300c40ea40d78062199a069c0310589034601884ec819b00c451a40cb80622d42061c0311695030601889ee817f00c41d940bb80620a1a045c03116a5017601880ad00ba022c299874707720af4162408b806202fc05d844508b21154143802d00ba02b43e7876f00260b14a3c82bd221e030413a80970122022c1128c4681830c5c37787a2817f02b4009835c817702b43b0904925be15d400986d680bb00c43b0805d088a0a1c00980ad1fde1d542e692150176097c569405d8026485405687cf0b121d843aa85330aba109c0e7805d08aa0c8c8988fe108c102b60188457015a45b205dc5af20de162409f40b19cfe0582056c5330889023e018844480ef1594192406f8862031451c406b8ac61f0c77f4069a09208bc010949e80cf0dac03c4065a1be48544b84063802a00740588189041d016e4ff8e9680a7358c6038e74806300c41608be90d261a3c001805b09f60324a60805308e602b458891910ff211e4275940880a7000c018805b09f603241608a8101c62cc48548063166a28ac29183a50f66014c5994063800618d4018805b09f603243478beb1bf1016e00182c100ee016c3f2887d00ca140406480e500ce2a1c23980d700c62a14207844f07e2111c5054063858201940338a8700b61f9c417800317d21a3c0318277011e14cc5058e7b1515019e032800300b61fac45c82c10a02087450585230aa5019602d87e5216e194c07582ab04ee01a202dc003058201dc334805b00ce0324072835b020e2fac505806507ea0cfc2398a3280cb2fa434781130ca601948d0406788de530423980d7015a0b0428080eb0ca62fa4347919104ee0aac41b888523420f141614065a8c20aaa02dc0030062153c8548dd3047a016c04b80651166217c21885590f6611ac1a080fe80cb0b0428080eb0ca61a1434a90b710fa50bc1558c652346476c2908277047e101c206919b218a1e1482a81431d79016e23d82c10a0203ac3298be90d1e016c75a88b3216e0aac13b806397d6464202dc2c10a0203ac1f780770cd21584465908920d6016c45990b710fa50bc63291a32342476c29084070b4e0304206873d0461016e67584ee80a7019c01040318006018c234846d05822fa434794c1232200c4237843100a608f424080cd0a4601ac26b94cb00c9014e3fc84690d1e42d423c40318d1e1a4c5f4846901ae00c41608003298246440648053216a4f0a029c2c108da02ec54380e308d2035c3478be900c6000c01894c100de016c5a680c9232209dc34286950e3e08f451986dd237e1fa43f287e711e242dc403882f05520aac11f87830f0a0cbc0298d3705421c1435a83051efa4d7a05dd4c117d21a3c8c882c101761424047850a8177087423480d7058211b4031800300de016c06480770aa622d445c887b0fd646fc083810915120fdc0f687b30896282c9ae811680df03245458b4f01c608742bc87eb1172297c2a9406588d200c45f580d70d264f0a031c00317d618d4347806308aa37e474d80ba80c701dc23480d700de0fd431a803105822fa4349868f1ef6406c3fc80c900ca142403140bb8192018a037c63508d200c43478d4480c711b4037863508d200c434780bb17d6018c67140bb8d1e1a4c03b8be908d2035c01886351de611b403783f7188640e47fd83e92996519c5f58deb1cea0c14298406f97d2154445a882f0d1e53048c882771cf61202035d0a506d6077c022815309dd019e5f5847308d21a3c1c483810e660b0403584bd0222281c5f4806f01760a3c234806b00062fac347909300ce101447440bb8006142c23780e716622d1c402850c80cf019c1c4406b80de01ac001406f8712025c033806997d61a3c3ec40678d2601a4033840a80d711cc112806b0d0a0e241c0871f0e6611cc234869505821a4c05e826f00de019cace83690e561c3c103406f88e611a4349866900de14d40e384f080d711cc11283890ede1a141c0871f0e662fac234869505822fa4349806b0176137c05f84a720860da409486ad0f0a03f4190820e817f05843eb82f106a204a205dc69517d20e243b7838117d60fbc34286930cd20974137834302c2412c1a980ba80d72fac23490930712129c033c7b905820d5c1b08685040a11a484984730d261a3c0338d030dd6004c8918f37044a231c95d85750caa5412033c40505820d5c1b0820517d211a484984730d1e3394033806b1bba097405f86a323d102fe349866900062fac82583ef01773d542f4857a80d73cc48a795052245019e3dc82c106ae0d84342820517d22fac23984690d1e08940338785068602ec18485970e1e057403580db068901ae5f583ef00ee1a4c3478669050a17a46c193431b1d019e033806b0a8a48da05dd569068501a65f483fb07fe11a48498beb08e60fbc349868f0cd20b041ab820500d20d8421f81e70f0a083c112834106761aac28395051f3223a474940b58712) (ReplayFast.packedGroup 6 0x5c02e849501b6014c5f584a7006209bc085405d8032014c5f582d280a7005c01b80bd00a639042a38037002e014c72080bd00ba00dc06a8a3b2c8202844f893a92362358a02ec037002e014c72080bd0296532c06a8a3b273e0452029c0bd01b6043c0ac84950bba00d451d80a1075a3fe48d88df6802f005c05e802f806e06fc23380310a6600bc0ac8e410a8e590404c8805169100be01b81bf08ce00c429992eb1c82151cb208099100a011419b89ea802f000c017801708ce00dc01885330aba2fac25380ad032a410c21480630dee0d0a017c03117d6000c1fd801708ce00dc299855d068648d401780ad032a410c0318428805f00649758052802f2fac00b8005002600bc00c805c802f00c429987bb013a004c63390e317d615742338037064e00640118b211abe005c2e1403780d2025c0348e81006202fc034827304d2497401b806521421dbc299855d0f76438c0118b2100fa06a405e817b03fe55cc08d82f11556285c2a680c7092501f601880370ede01a492e85330f760194871802304e6157479b819d17d62c8405f925d2142129c61d857d0b020cec37c40698062157401b8065035601a48c487bb040e1dbc7aa804480cb0194134806984ce06aa032c0ff05662fac024405d8bca2a8409f8f44809300648c84037831600c400c855d004200dc024925d000a06ac8c49279034e43ac02e83ef08ce0fec0329215257241bc076800d221e0a2467940658062157429990590482001492e80190f761dd435881830e420194af9812517d6082c0494065823e026c590405d8f7602fca65866500ca1dd2024c037004200c4299855d0f76012405f866501f63b8c02e81ab24f2069c0bd82f7004209c43dd80310aba008c0348267030501a6590811f00322aac55885dd02160e0a02ec0370062157429987bb009202fc77180fb0cca008400c826904e601740c180231556047c5908ab10bba01f202ec0bf0cca01743e781ff28d101260108049012e01a2024c031003202a404284670a661eec00d877508461cb4024802308ea1fd4266940d016d01263ba87210d62047c59080490c86415c200809a815300c402e80ad00360652042c467004200c400c85330aba1eec5f5826924f201a400d87750d6211d45908195009301246af4069806243ac2ae927917ea02143a740499b86047c3ba88ef0e4202a201bc031003214cc2ae87bb006e00145f5804900361dd4358872100d2119c0ca811d0292008c08f8b2111de357c054c3030137285c2a68ad102022b22034c03100321eec02487750e5a108c01b8beb000a14cc2ae82690356462493c81a720b218f40bd8b2100d209b4085847880d3047c541865100422db45b28ab116062d9c57887b10dbe2bdc6474049806200dc5f580050042006429987bb00ba1d5490a8bf500d216c43248fc701ae144c2f384670d5209a40d590eb0092443c04d8b2115ee370a04dc019013602a423c8a288153054c7258d5f0ea1026e19f8aab14262acc55a838d152900de01087bb006e026ca65921517ea16bc2338116813700c42ae803724ba49e4299918921d600643dd87750d62060c03284670205024eaf9904b047220843ef8be119b6351c25b8cec80cb00c42ae80bf077641dc2b9800d212a230201bc085006200643dd8037012601740018beb094d00de010801917ea006c01b8f1b24660f8405f4037806200643dd802117ea1dd439084230a66157423a886b023e2a0c328839105aa10045558a8f1522285c2a68acf15a21ec410a80e302ea06dc24f4031803200c43bd87bb0ef21cb48f2802117ea19fc2d783f300664474422403397d63f52018c019006209740198013025900ce018803317d61eec88c846727f607cc1a1855f03f207ec01b91230ee64b5c3d5832d0e661cb4306868101522c84863925d07f6026c1f58a2c806f4fec3ab811117ba0cb433d87a10b5e00dc21390930856019447d801d024100de01b88e91642036c72a40898f420acc9d3403397d61eec9af94cb17ca000a018d11d006200cc0448161006a1eec0aa815d029e28ea0aec035006258ba0aac03500620444a8e8a8c8067090492e8e10806300c401987bb223203f41ca412d8f7658e43b94031825a0984018412d80720582018c0fd02aa1eac3dd87730e5e1ccc396815d025a174c12782d704ae0bc412f803082bb41dc006800f031a0b740e4894e82ab532c0aa911d073905664e58aaa82ab03f40098bd11a5e1eec88c8af5066a0f940aa412d8f76187c12b85b48137026c21d8443203a424c14b8f46813737dc6fa8cdd1be2358c6f1858d086e4fd40968de928624334213809b003a1cac18c86011b5636246c7403197d610d466a8030829f1dcc7738e5281db08240764061829e2d3423580cb00c2011451b8523107905565f58dd8829f053c00c80cb08d62cac51b80c717d618c42998dff0a522cfa0a7cb2b01960e640658b550f5a11ac51b93eb0a5a046645488e1120e45e2035c40504d2053c168803502aa1a94035811908822fac407411984d20464590415584d2053c65788ac829f00d416883ef029e19e4202856302aa1bfc7fe83d5053a30b41898023180210cc75c902282ab158c0aa414f806a158c16883ef080a053c0aad5cf07aa3fe20a7d3ff0ac6303ca1385d90ace097c40f8e2108263ca20a6c115104e)))) (q (q (ReplayFast.packedGroup 6 0x641428c5700820fdc03480470c0e532c7ef4047807a011400a86fb0032013c63993b3068a0ddc176812b1d1635f477280a51226400a020c0450032315c14283f700d21ad4a338f54807b017c754403797d600648c8801f002a1bec07c85df00ca00b413880410089007e00f826f04d200dc305401f803e01d4008804700ae4fa46738019007a555a02bc01100ea007c9408047808e006403f401f803201e4133904700f2099c13780750022006400f807d01563a5a00fc07904de01d40088019003e555c02789ff00ad007e03c826704de01d4008829b2a5e27fc00f4079802a01d46a680190cf20a7c5f5849280eb0064135904704e209ac00f802d2166008a032c2b3009e0192018c03500220064acb8dfd009e52c400a86fb2152002c9868030807b0a6ca9740119d5e00f458e82a7002a1bec008807500f223d448280150032013c01a8f27234e09c41378267207a30446a24079802a01d41aa833f0f62013c41888dd173a2c44a588277054a2c3a03ac03d028101b600c804f0b2a412c00e8d930b95017600c804f1b263a1a00ac05d002901a600c8ffb2c1a3b4a02fc0191eea0a746d540178032355a00ac01704ce005400b826b04d2017c002804780324f0c9f4829f2aad005600b826b01a600540278047197e091a00bc019208e005c069826f006d005e00b80790029005e00c8017002a017c02793e91f8200b413885c71f2e008c069860b216652c40364065869e0b6c144400f809e003a00ac03d00f6019402f801504e2099c1c4801927d2005e00b9046802b019400a8069035a088405d406980f60054032805f010a06ac0be817902f607ec1008069012601d42fb4093809e1b2a042c01500ca06ac0be817902ee05ec0fd820100f6017c0349467003217dc7e08d351a5e4c1c86f80f917d602ca034cc2921ba16cc1c493e8802b017c034801480ff16cc823407d80324fa42b4904680f7018c0224015807a005403293eb1a49005605f80d3002a018402794b128f209fc33280fb08ca02bc2164015802a017c034c46b00f6000200ac01504ce019400c8beb0509005601a80d3009e00549a78dfd19ca510200ac015046e0f141b5805f0b1611f42c58069020e01ec4f840698b16039c069804f0fca1f9c43e882f25c20a841cd8ac2802b034c032804f04ea177c1ca804f269e37f461480150fe60942032c05d00c900f600580ba80630f14a6b80e72a22162c0188ac2806f09a4053803700461aa401e804f21aa190c9e28247141a1e843cd9187121d019603282690032539c74b406584d2182a031c379146d017e05d805d00162fac0a0801928d617b46e6405d8176016e005838880b30be47254057a96202fa029c0d3054e16ec931404f809e00645f5805e809f0abc06940398b162b0c07385492a2100de10d8044806700cc6ed86ff06e900c63d6862f11f9008e705804480032794060847b000218c44dc89ed0012002c4f940098f5a14b41bf8118800318c423d80c908f60004291919d22ee0de400440018a9e02ec04780b908f6333c4d9891907de113410e87b522a20ebc8318ecd074a22dc45a878d0c9a192c0f880df01c2000444f887b089611242c8840d00461df41e283d90992270a017c3d91fc1005e002805a80131ed410e91511d9a457c0649063116e22cc45a88bf23ce1e343c4864f0c9a192c1d2884b114a20bc43d81ed03e2037c07080010892112c1cf83f70b2200bc01184e9083e18a443b8875002e205416581b900121a82011c39f0046107c314906510ea215440a8491076900be113822b0545008e24b8855076a123c2469108801316441fb839f0046208c00b9459054608ac1a38009005e107c4399065119221542c18c7b026100be274849711ce160a011c87711da107c2c184e8802f20b4411827b28b20a8a007d2a10491002e0058031001e0b4401c807e801f00c40058beb0a66003c00b876f006e008c01782731bf21794a1f8c83261a0582017c0bd0cf20a346fc40238062002c2998161007243042338429009d005e3a587bb006214cc0058023002e00840078beb000a4a84133826b0292108c33c8afc801f003c018813f00162fac299855d0f761d743b7802f006e056c64191170a96014c0be8e132321014e0b0800a806f00c400591530aea0b7c2ae91210406450c4a7402f82c2099c1349456801f00c400585330f76003c011d11725061cb43ba401d8d22015c943400f97d6005c0079047002e002c5f58005254205242118cd0802f00c40058beb0a6615741dc8747015233cc099803921ed003e0058beb002e108c23c8005009a33cc0078164802f453c9508d7b0536370a007c00f003a4264839400b80621eec00580170046004c3aa802f0251008e02c8053002e390402e80310016090401b80190f76008c38c8b9117d6357c2a34059802e017402980310016090401b80190a6615743dd87990f420ec401190e3149e1e7c7fb87470c86357c02c405d802e014c01b8e4114760434009891e80a700dc00b805300ba231401a926d0dda043202ec02d0015014e005824100a600b401140538016090401b810f01b6006402986311929014e009929e802f09c4005c037006214cc3dd801700ba036c24a805324ba0eec60c9077299615dc005800f095239ac24a810f00320f142df81590bba3de481a4053806e) (ReplayFast.packedGroup 6 0x2c1128e9705621a6a00ec04501e200741298030803b005c11b8625003a34947258fcd1c9a1a241828f14804b034c0068017046e09d41258045004a20ac758404986760582018c237208d00960128044801b00c4836800d00920d3c7ca828880932fac11b80488087013c13a4031806204441c4403197d600c411b80f10a8500fe48980130145005e1378053012e011401a803f002e4f040298035008a00fc17982d1046e230a01fc053012e010c01f804b006a097c02289e120da428c03b4043806a01142b1804b05f20b840218e328097014c2fe8039817a0e22018c0410089009600b8e4105fe3e1200ec23703c1005e1798058802b08dc4bc8e448013023c0628beb002a000405d804f024e034c153800915fe0e1ca3c8dcd1a4a00c41fe83fb007236fa004c0010a7a0024133827101a6199407d82a7017603145f5801d002a00040938017028e009407788e9000500961338271009e034ca5884b115a601147c483890146128200bc0bb089a0054062802522f649bc22a8ad31e62013c66580171aa2237c6ae400980020b340008015018a2fac0318147003a061406c8b4f00122c9a012c001018a049c2888539030a03646ff401d97d6000400e86590115007600080c5024e017a00ac0730002031410a801501ba46aa00ac0bb04de01cc04b8035000e470c35a80012aaa031408387e70fda23544708b4f2136030a003c0d3054e000405d83ef018a013c093821500ae00549a781070fd21fac44f88b90ab22d3c43780c30a920f4c3178f26800302ec062804f024e0074069802306d6001c039826f012e024413991c300d6051c3cb810703da1f9c3f58105100e22e428492d7048e124c00080611699001e00e80bb018a0194133826b17d6470c24980cb000e02ec032826b018a00741338beb000a102c1e2849323860854b028b32800f02ec032826b0046031400e836b04ce034c5f58063000a102c0278007070234848e9804b0926470ca5883db15a64784012803500ee04e468c8113233607348bb40638356018a032c023003a03145f58127232201146728dfa8047007405d80c5024e008401180650e9609ac5f58267092637b40d589f080cb049c062801d0d621dec284802101a6051c032904704d6099c24980cb030a2d32032c04f01ee5392011c26904de025c0b08022803b02ec00e826725423774062826917d6018e6f68000803b004c01680bb07de013c09380630ec604443ab8beb00ca034c13782a7070201bc0c5833b00f2102c24d803b003a0146a92809504fa0ac43518fa10d561be43a2807100a2051203cc1110ec616bc03a9159012a09fc2c4407583f2080c89090ea80df0e0413780d30eae04443b18013005a013c1128343128649cc04483b720920c6c03791e9081501be069954702125494107406580c60dac009802d01760314027827500e600d404b81070fce1fac40388b9000258fc030ceb5255a01845a4406397d6049c823405f81b237e202eceb10089015ea0180eb1699014e00880d2808f4a7436940418ac60842013c0191f9a34940138dcc80733f340a8805c806f03a41f64033a4aa443a018c26701a62fac0148dae803b365c448801d019d00ae11e80631a6e0de49658a2e805309ac5f58269054e3f346928dc700520014013402984d234945f5826b1f9a371c014826700220fbc153858d000a00ac9888053003a1e940078d1e8057013c787401f84d62fac13482a70032013c00280b507123e247e6801f1b9a362c0a88dbe803f007c13583891f123f3413480b5000a0a9c013862f00dd009e00c804f10d1007e13583891f123f3413480b517d6022c068801f018a033200fc01107de0a9c00c804f1b9a362c3199344802b0cd42c580e72a224674573400784d62fac134801107de0a9c00c804f0f360acc0158031000e0e2400f85770b6208ec149804503de00540b1838b1b31001e003801f89b200c4015826b04d200441f782a7009e011483480b507123e248e980271f9a392c00a818f05c61aa400e8f06800f00c401580070a120acc3ca87a104ce09ac5f5826900220fbc1538019009e16c411d8717008a0e2400a829303de007c4758162806300ac00385090cbe198c3d0826704d60064027800b0bc600c42d886b106d600cc00f88eb0b3259048bb811480670114b1f88eb229500c6331826b04ce197c2f1800b0056001c28482b309b2007c3ca8019009e4eac20e83811899007e0228d191f22044c41e9576800f001415986650f361e543d0826704d62fac13480110032013c00f871725ae00ac1c48293000e0d9c10680331e663f3469283cb1e01001e00c829304ce09ac13483ef009e080419580312236465c6978363041a001c25c8f3280631a7436380388057099c01a401f8566197c331826717d609a400883ef0032013c00785b1083a1364354801f0d9a31244a7911b0729007e353826704d2003c13580190712439c1068fd51b2a00640278f331f9a349472583cb0b22215c0c78f111b1607440ab4015813e3f346928e4b0056063c17e801d1e2900465f5803704ce00d401b826704d609a400f8011000a33940184011806e0044133826b04d2005437d804f000a34d49e1944108e23e4201bc01f002a1bec0088019009e2fac01b919118ae1774020803519ca05348948112808300648c8826f19ca)) (q (ReplayFast.packedGroup 5 0x34008801500161d0411e802b0042000c284803108160f14133803b197209741f78045065e062c0cd833b002e18fc5bc8d7b005a1d843aa921501e6580499587cf2262003c01286dd005e34dc07a87b50aaa22dc459884710fa4ba40418def07464b8402a831115c100b60068d9105ce0bac458802c800700ac0088003002a1dec024882a800700440b0800d0062102c015801104ce0d0400a877b2182485400b80f3299e10bc6bd8002802f099c8978016802b00ac133801480630044026906d04ce00ac008804502c2003476181a100624484101910f06d900c600695891d8500ae0088389001600ac09b872b05be102c01890a108b6023a018c11119ca002c3a092d702c204dc395833b1eba1f2c2bf90f3021100ae008802b02c100b60068e8a805700ac133801102461d1490081fd0562253a015c38900220134005874102ca40ac01582b101a500ae0088135129d00960068cfb1dae3b647448d771da23a8c76783a10d3e04bc114401da40200da008cbeb0021005e1b6800e8023003400882671de635f414f8ec2802b3e24007401384ce4642008cbeb002a102c12e80110712002c03787570ec6126c088801304ce414400b80d300a20e0200bd0eb010d00560068045002e00fc35a801504ce0cbc00e8ec300ce3e241a1800b214e00aa00ec017002a097406983890702004c3ab876302220d0c0448f5e802f099c0228de717d6004602282670022464200ac00d04ce511487580150b5e0074761804700660db200ac0ff04ce09740228de700220e240058142802333947aa400f9d86003602280110062003400b800f00490036006823705e200b400a4031846e004400b85d700850096006827880232fac0188011002e03c411b8284802309c412e8011007a0094025804101e208dc65c8be518ae005c60980f1046e01a48e783971e4e0a746c7404187de0102025c76f016101061e180ba807b2fac01e403181e200c201ec011229e00960788045001a08dc1a282ed007900761c480d300f20e02008cbeb008a03c4138801104ba034c153800d002e08dc92680691bf6315c01e93112b850046022800d046e37cc008816101a60134006801703420e241c08a2500ea4562008c045001a08dc7aa400d97d60044354800d0b7a004c8f44011801a0b7c00880f1046e31cc00880f1008a08dc18283448023011400682df00810036008800d005a08dc138805c8023034c153800d046e0094078801d00220fbc025882b27ee013c1a187110e16020474b404f802e08dc0c5864300da18e2025c04501e208dc01882531bcd0076012825d01e2034c006823706120cf419d801d0daa) (q (ReplayFast.packedGroup 4 0x56241c4800e80070114000800b2b120e24134800e8003049c0008003000a09cc13081ab07be02ec2fa85fd006a005c0bd95bb0de200541af4005824e000c0008053012e001c2698ddd001a095c00292a117d6004400d88eb232e443c1b68021001100465f58045000a0004ac480131f9900360018001012e010a000c025008a003413580530bfa00d400c8599022a0044317963100160004b20400d827a011400c800d04d2001400e8053000e2fac01a8599022a008c317837b004d007600680bd003d00360228019003a014c00380350b3204540068023ac62002c0119640803b011400c871b017a32fc0298007003a00d40728029001b18bc1bd800c803b03f44138f3904921aa400e80910ac900a657689f2804b03c4001c2710005007e00f80d2804300a4069401d85b6034a00ac27f01a500360068ec88027371c7db83151f9d00266d78fcd1f160c547c04007800600e40048097000600d42cc807300b6001cb204011801a3bca004c0110712002c00180bd002600542cc80092c81005612b81ab23a615dc00a8ce52252005e7c880092aed00561ef81ab01a604ec15e82b70119004e00180348023010c001c05304de004412980110062005400587410006058409b872b08160cec7ae87cb0afe43cc0098301003a1d12001c01102c2) (ReplayFast.packedGroup 1 0x450002002cac48389000609ac00740038002002c1c480190006004402280010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33312 : (runProg 6 (evenMask 217) (s33312,get4 s33312 0) p33312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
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
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z7764,(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R Z5039 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1854,(R (R Z6084 u44 44) u108 108),Z1854,Z1854⟩,⟨Z2700,Z7033,Z2700,Z2700⟩⟩,⟨⟨(R Z165 u20 20),Z3683,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1069,(R (R Z5456 u32 32) u96 96),Z1069,Z1069⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6559,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2891 104),Z7171,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨Z1306,(R Z5663 u102 102),Z1306,Z1306⟩,⟨Z2343,Z6760,Z2343,Z2343⟩,⟨(R Z3092 u44 44),Z7296,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4821 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R Z5791 u102 102),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6914,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),Z7633,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R (R Z7810 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z791 79),(R (R Z5118 u78 78) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1911,Z6186,Z1911,Z1911⟩,⟨Z2753,Z7062,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z206 1),Z3721,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R (R (R Z5535 u32 32) u90 90) u96 96) u106 106),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2122,Z6623,Z2122,Z2122⟩,⟨Z2935,Z7216,Z2935,Z2935⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4173 u78 78),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1383,(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),Z1383,Z1383⟩,⟨Z2362,Z6830,Z2362,Z2362⟩,⟨Z3124,(R (R Z7372 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z603,(R Z4868 u102 102),Z603,Z603⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5813 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),Z6943,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3257 127),Z7665,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R (R Z7848 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z934,(R Z5156 u78 78),Z934,Z934⟩,⟨Z1943,(R (R Z6331 u44 44) u108 108),Z1943,Z1943⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7113 u44 44) u108 108),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z256,Z3765,Z256,Z256⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5554 u90 90) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2159 u44 44),(R (R Z6687 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2981,Z7239,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4540 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1440 84),(R (R (R Z5737 u32 32) u96 96) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6874 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,Z7451,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4914 u78 78) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1762 u106 106),Z5879,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2610 49),Z6983,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3298 127),(R (R Z7700 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5178 u78 78),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2015,(R (R Z6474 u44 44) u108 108),Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z7144,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3831,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1290,(R (R Z5600 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2303,Z6728,Z2303,Z2303⟩,⟨(R u63 Z3025 63),Z7263,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),Z4747,(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1494,(R Z5760 u102 102),Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z6895,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,Z7586,Z3215,Z3215⟩⟩,⟨⟨Z697,(R (R Z4980 u32 32) u96 96),Z697,Z697⟩,⟨Z1808,Z6018,Z1808,Z1808⟩,⟨(R Z2671 u20 20),Z7001,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3359,Z7737,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7768,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z5088 u78 78) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1863 104),Z6095,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2717 49),Z7040,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3697,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1074 u86 86),(R (R Z5462 u32 32) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2086,Z6566,Z2086,Z2086⟩,⟨(R u88 Z2898 88),Z7178,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3879,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,(R Z5676 u102 102),Z1341,Z1341⟩,⟨Z2348,Z6783,Z2348,Z2348⟩,⟨Z3099,Z7332,Z3099,Z3099⟩⟩,⟨⟨Z562,(R (R Z4838 u32 32) u96 96),Z562,Z562⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R Z5797 u102 102) u106 106),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z6920,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3238 63),Z7640,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R (R Z7833 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5139 u32 32) u78 78) u96 96) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),Z6222,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2765,Z7080,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z225 65),Z3739,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),(R (R (R Z5539 u32 32) u90 90) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z6655 u44 44) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z7222 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,(R (R (R Z4380 u32 32) u90 90) u96 96),Z406,Z406⟩,⟨Z1390,(R (R (R Z5722 u32 32) u96 96) u102 102),Z1390,Z1390⟩,⟨Z2366,Z6837,Z2366,Z2366⟩,⟨(R u63 Z3137 63),(R (R Z7391 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4877,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5824,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6960,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3263 127),(R (R Z7678 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3581,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R (R Z5160 u78 78) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1948 u40 40),Z6346,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2806,Z7118,Z2806,Z2806⟩⟩,⟨⟨(R u22 Z263 22),Z3774,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1236,(R (R Z5559 u90 90) u106 106),Z1236,Z1236⟩,⟨Z2215,Z6710,Z2215,Z2215⟩,⟨Z2990,Z7246,Z2990,Z2990⟩⟩,⟨⟨Z466,(R (R Z4552 u32 32) u96 96),Z466,Z466⟩,⟨Z1465,(R (R Z5745 u32 32) u96 96),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6878,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,(R (R Z7481 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z669 u78 78),(R Z4918 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1771,Z5955,Z1771,Z1771⟩,⟨(R u113 Z2624 113),Z6988,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3319,(R (R Z7718 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5189 u78 78),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2062 104),Z6482,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2859,(R (R Z7158 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z3847,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1294,(R (R Z5605 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2318,Z6738,Z2318,Z2318⟩,⟨(R u127 Z3049 127),(R (R Z7278 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,(R (R (R Z4757 u32 32) u78 78) u96 96),Z512,Z512⟩,⟨Z1499,(R Z5770 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6899,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3219,Z7596,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5005 u32 32) u96 96) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1814,Z6026,Z1814,Z1814⟩,⟨Z2681,(R (R Z7011 u44 44) u108 108),Z2681,Z2681⟩,⟨Z3394,Z7744,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R (R Z7788 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z758,(R (R (R (R Z5104 u32 32) u78 78) u90 90) u96 96),Z758,Z758⟩,⟨Z1874,Z6110,Z1874,Z1874⟩,⟨(R u113 Z2732 113),Z7044,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3704,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u22 Z1083 22),(R Z5515 u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2093,Z6591,Z2093,Z2093⟩,⟨(R u88 Z2903 88),Z7191,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3884,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,(R (R Z5709 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2352,Z6791,Z2352,Z2352⟩,⟨Z3110,Z7349,Z3110,Z3110⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4852 u32 32) u96 96) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6929,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),Z7646,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,Z7837,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5143 u32 32) u78 78) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,Z6298,Z1929,Z1929⟩,⟨(R u22 Z2769 22),Z7098,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R (R Z5544 u90 90) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2143,(R (R Z6675 u44 44) u108 108),Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z7227,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z429,(R (R Z4516 u32 32) u96 96),Z429,Z429⟩,⟨Z1397,(R (R Z5728 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2370,Z6846,Z2370,Z2370⟩,⟨(R u127 Z3153 127),Z7432,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,Z4894,Z618,Z618⟩,⟨Z1734,(R Z5839 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2576 113),Z6972,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3269 63),Z7684,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z87,Z3613,Z87,Z87⟩,⟨(R u84 Z951 84),(R Z5166 u78 78),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2001 u40 40),Z6426,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),Z7129,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3800,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1273,(R (R Z5567 u90 90) u106 106),Z1273,Z1273⟩,⟨Z2235,Z6719,Z2235,Z2235⟩,⟨(R Z3012 u106 106),Z7251,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z477,(R Z4733 u78 78),Z477,Z477⟩,⟨Z1479,(R (R Z5750 u32 32) u96 96),Z1479,Z1479⟩,⟨(R (R Z2475 u40 40) u44 44),Z6885,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3203,Z7488,Z3203,Z3203⟩⟩,⟨⟨Z689,Z4958,Z689,Z689⟩,⟨Z1787,Z5986,Z1787,Z1787⟩,⟨(R u113 Z2635 113),Z6992,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3324,(R (R Z7726 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3665,Z139,Z139⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5422 u90 90) u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2066 104),Z6522,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2881 u24 24),(R (R Z7163 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,(R Z5610 u106 106),Z1298,Z1298⟩,⟨Z2328,Z6747,Z2328,Z2328⟩,⟨(R u127 Z3057 127),(R (R Z7284 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4766 u78 78),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1507,Z5774,Z1507,Z1507⟩,⟨(R u49 Z2524 49),Z6904,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3223,(R (R Z7623 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5010 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,Z6062,Z1821,Z1821⟩,⟨Z2687,(R (R Z7022 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3410,Z7755,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7792,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R (R Z5110 u78 78) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1893,(R (R Z6150 u44 44) u108 108),Z1893,Z1893⟩,⟨(R u113 Z2743 113),Z7050,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z189,Z3715,Z189,Z189⟩,⟨(R u22 Z1093 22),(R Z5527 u90 90),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2104,(R (R Z6612 u44 44) u108 108),Z2104,Z2104⟩,⟨(R u49 Z2920 49),Z7198,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4049 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1376,(R (R Z5714 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2358,Z6818,Z2358,Z2358⟩,⟨(R Z3120 u108 108),(R (R Z7357 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z593,(R (R Z4856 u32 32) u96 96),Z593,Z593⟩,⟨Z1659,(R Z5809 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2548 49),Z6936,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3253 127),Z7651,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R (R Z7844 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5147 u32 32) u78 78) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1933,Z6314,Z1933,Z1933⟩,⟨Z2781,Z7106,Z2781,Z2781⟩⟩,⟨⟨Z244,Z3761,Z244,Z244⟩,⟨Z1167,(R Z5550 u90 90),Z1167,Z1167⟩,⟨Z2153,(R (R Z6682 u44 44) u108 108),Z2153,Z2153⟩,⟨Z2968,Z7235,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R (R Z5733 u32 32) u96 96) u106 106),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R (R Z2398 u78 78) u102 102),(R (R Z6858 u44 44) u108 108),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3164 127),Z7442,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4910 u32 32) u78 78) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1754,Z5864,Z1754,Z1754⟩,⟨(R u49 Z2597 49),Z6979,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),Z7693,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z998 84),(R (R Z5174 u78 78) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2007 104),Z6454,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2840 127),Z7134,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3827,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R Z1285 u90 90),(R Z5583 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2240 u108 108),Z6723,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7255,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z483,(R (R Z4740 u32 32) u96 96),Z483,Z483⟩,⟨Z1483,(R Z5755 u102 102),Z1483,Z1483⟩,⟨(R (R Z2479 u40 40) u44 44),Z6890,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3211,Z7577,Z3211,Z3211⟩⟩,⟨⟨Z693,(R Z4971 u90 90),Z693,Z693⟩,⟨Z1796,Z5998,Z1796,Z1796⟩,⟨Z2652,Z6997,Z2652,Z2652⟩,⟨Z3328,Z7730,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z154,Z3671,Z154,Z154⟩,⟨(R u22 Z1025 22),(R Z5430 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2076 104),Z6546,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7167,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1302,Z1302⟩,⟨Z2338,Z6753,Z2338,Z2338⟩,⟨Z3068,Z7288,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z543 79),(R Z4816 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u22 Z1517 22),Z5787,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2528 113),Z6908,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3227,Z7627,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5022 u102 102) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6072,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u84 Z2691 84),(R (R Z7029 u44 44) u108 108),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3420,(R (R Z7760 u44 44) u108 108),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,Z7765,(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R Z5040 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1856 104),Z6087,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2705 49),Z7034,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3684,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1070 u86 86),(R (R (R Z5457 u32 32) u96 96) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6562,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u88 Z2892 88),Z7172,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z364,Z3876,Z364,Z364⟩,⟨Z1307,(R Z5665 u106 106),Z1307,Z1307⟩,⟨Z2344,Z6761,Z2344,Z2344⟩,⟨Z3093,(R (R Z7302 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R Z4822 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5792 u102 102),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z6915,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3234 63),Z7637,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R (R Z7811 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5127 u32 32) u78 78) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1912,Z6194,Z1912,Z1912⟩,⟨Z2755,(R (R Z7063 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u22 Z1099 22) u24 24),(R (R (R Z5536 u32 32) u90 90) u96 96),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z2130 u106 106),Z6624,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z7217,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4326 u32 32) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1387,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1387,Z1387⟩,⟨Z2363,Z6833,Z2363,Z2363⟩,⟨(R u63 Z3125 63),Z7387,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z605,(R (R Z4869 u102 102) u106 106),Z605,Z605⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5816 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z6944,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3259 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,Z7849,(R u65 Z65 65)⟩,⟨Z937,(R (R Z5157 u78 78) u102 102),Z937,Z937⟩,⟨Z1944,Z6334,Z1944,Z1944⟩,⟨(R (R Z2803 u86 86) u102 102),Z7114,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z258,Z3767,Z258,Z258⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5555 u90 90) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2189,Z6695,Z2189,Z2189⟩,⟨Z2984,(R (R Z7243 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4544 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5739 u32 32) u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6875 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3182,Z7458,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),(R Z4915 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5915,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2621 113),Z6984,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R Z3316 u96 96),Z7702,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1004 84),(R Z5179 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2019,(R (R Z6475 u44 44) u108 108),Z2019,Z2019⟩,⟨(R u127 Z2850 127),(R (R Z7147 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3832,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R (R (R Z5601 u32 32) u96 96) u106 106),Z1291,Z1291⟩,⟨Z2304,Z6729,Z2304,Z2304⟩,⟨(R u63 Z3031 63),Z7264,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4748,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1495,Z5762,Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3216,Z7587,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5002 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,Z6019,Z1809,Z1809⟩,⟨(R Z2672 u20 20),(R (R Z7004 u44 44) u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3380,Z7739,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7774,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R (R (R Z5091 u32 32) u78 78) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1868 u108 108),Z6096,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2719 49),Z7041,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3699,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1075,(R (R Z5463 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2087,(R (R Z6582 u44 44) u108 108),Z2087,Z2087⟩,⟨(R u104 Z2899 104),(R (R Z7183 u44 44) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3880,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1343,Z5681,Z1343,Z1343⟩,⟨Z2349,Z6784,Z2349,Z2349⟩,⟨Z3101,(R (R Z7338 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z565,(R (R Z4849 u32 32) u96 96),Z565,Z565⟩,⟨Z1553,(R (R Z5798 u102 102) u106 106),Z1553,Z1553⟩,⟨Z2541,Z6921,Z2541,Z2541⟩,⟨(R u63 Z3239 63),Z7641,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R (R Z7834 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5140 u32 32) u78 78) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),Z6230,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u22 Z2766 22),Z7095,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5540 u32 32) u90 90) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z6667,Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z7224,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4393 u90 90) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1392,Z1392⟩,⟨Z2367,Z6842,Z2367,Z2367⟩,⟨(R u63 Z3140 63),Z7412,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4878,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1712,Z5827,Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3265 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R (R Z5161 u78 78) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1950 u40 40),Z6402,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z7123 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z265,Z3793,Z265,Z265⟩,⟨Z1254,(R Z5561 u90 90),Z1254,Z1254⟩,⟨Z2229,Z6713,Z2229,Z2229⟩,⟨Z2991,Z7247,Z2991,Z2991⟩⟩,⟨⟨Z471,(R Z4561 u106 106),Z471,Z471⟩,⟨Z1470,(R (R Z5747 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6880,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,(R (R Z7482 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z676,(R Z4919 u78 78),Z676,Z676⟩,⟨Z1772,Z5962,Z1772,Z1772⟩,⟨(R u113 Z2632 113),Z6989,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,(R (R Z7723 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z5192 u78 78),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2063 104),Z6498,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2860,Z7159,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z3848,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,(R (R Z5606 u32 32) u96 96),Z1295,Z1295⟩,⟨Z2319,Z6742,Z2319,Z2319⟩,⟨(R u127 Z3050 127),Z7279,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4758 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,(R Z5771 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2520 49),Z6900,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3220,(R (R Z7600 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5007 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,Z6030,Z1815,Z1815⟩,⟨(R u84 Z2682 84),Z7012,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3395,Z7746,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R (R Z7789 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R (R Z5105 u78 78) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1879,Z6118,Z1879,Z1879⟩,⟨(R u113 Z2733 113),Z7047,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3706,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u22 Z1084 22),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2096,Z6595,Z2096,Z2096⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7192,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z386 104),Z3885,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1369,(R (R (R Z5710 u32 32) u96 96) u106 106),Z1369,Z1369⟩,⟨Z2353,(R (R Z6813 u44 44) u108 108),Z2353,Z2353⟩,⟨Z3115,Z7351,Z3115,Z3115⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4853 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5803 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z6930,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3249 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,Z7839,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5144 u32 32) u78 78) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,Z6302,Z1930,Z1930⟩,⟨(R u22 Z2771 22),(R (R Z7102 u44 44) u108 108),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R Z5545 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2144,(R (R Z6676 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z7228,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4517 u32 32) u96 96) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R (R Z5730 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2377,Z6847,Z2377,Z2377⟩,⟨(R u127 Z3154 127),Z7434,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4906 u78 78),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1735,(R Z5843 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2577 113),Z6973,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3270 63),Z7688,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨(R u84 Z952 84),(R Z5167 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2002 u40 40),(R (R Z6430 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2826 63),Z7131,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3813,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1274,(R (R Z5569 u90 90) u106 106),Z1274,Z1274⟩,⟨(R Z2236 u108 108),Z6720,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3013 u90 90),(R (R Z7252 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z478,Z4736,Z478,Z478⟩,⟨Z1480,(R (R Z5751 u32 32) u96 96),Z1480,Z1480⟩,⟨(R (R Z2476 u40 40) u44 44),Z6886,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3208,Z7567,Z3208,Z3208⟩⟩,⟨⟨Z690,(R (R (R Z4968 u32 32) u90 90) u96 96),Z690,Z690⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,⟨(R u113 Z2636 113),Z6993,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3325,Z7727,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3666,Z141,Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5423 u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2073 104),Z6534,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7164 u44 44) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1299,(R Z5621 u102 102),Z1299,Z1299⟩,⟨Z2329,Z6749,Z2329,Z2329⟩,⟨(R u127 Z3061 127),(R (R Z7285 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4802 u32 32) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u22 Z1508 22),Z5775,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2525 113),Z6905,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3224,(R (R Z7624 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5011 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1822,Z6063,Z1822,Z1822⟩,⟨(R u84 Z2688 84),Z7026,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3412,Z7756,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z7794,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R (R Z5111 u78 78) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1894,(R (R Z6151 u44 44) u108 108),Z1894,Z1894⟩,⟨(R u113 Z2744 113),Z7051,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3716,Z194,Z194⟩,⟨(R u22 Z1094 22),(R (R (R Z5532 u32 32) u90 90) u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2105,Z6615,Z2105,Z2105⟩,⟨(R u49 Z2921 49),Z7199,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4078 u32 32) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1377,(R (R Z5715 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2359,(R (R Z6824 u44 44) u108 108),Z2359,Z2359⟩,⟨(R Z3121 u108 108),Z7361,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z594,(R (R Z4857 u32 32) u96 96),Z594,Z594⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5810 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6937,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3254 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R (R Z7845 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R (R Z5150 u78 78) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1934,Z6318,Z1934,Z1934⟩,⟨Z2790,Z7107,Z2790,Z2790⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1171,(R (R Z5551 u90 90) u102 102),Z1171,Z1171⟩,⟨Z2154,(R (R Z6683 u44 44) u108 108),Z2154,Z2154⟩,⟨Z2977,Z7236,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4524 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1428 84),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R Z6869 u44 44) u108 108),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3165 127),Z7443,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4911 u78 78),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5865,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2598 49),Z6980,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),Z7694,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1000 84),(R (R Z5175 u78 78) u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 Z2009 104),Z6455,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2841 127),Z7135,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z3828,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R Z5585 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,Z6725,Z2241,Z2241⟩,⟨(R (R Z3017 u90 90) u106 106),Z7256,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z484,Z4743,Z484,Z484⟩,⟨Z1490,(R Z5757 u102 102),Z1490,Z1490⟩,⟨(R u104 Z2494 104),Z6891,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3212,Z7578,Z3212,Z3212⟩⟩,⟨⟨Z694,(R Z4974 u90 90),Z694,Z694⟩,⟨Z1798,Z6006,Z1798,Z1798⟩,⟨Z2658,Z6998,Z2658,Z2658⟩,⟨Z3351,Z7732,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z159,Z3672,Z159,Z159⟩,⟨Z1049,(R (R Z5432 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6550 u44 44) u108 108),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2886,Z7168,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,(R (R (R Z5656 u32 32) u96 96) u106 106),Z1303,Z1303⟩,⟨Z2339,Z6754,Z2339,Z2339⟩,⟨Z3071,Z7290,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4817 u90 90) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1518 22),Z5788,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2529 113),Z6909,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3228,Z7628,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z743 79),(R Z5025 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1845 104),Z6078,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2692 84),(R (R Z7030 u44 44) u108 108),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3432,(R (R Z7761 u44 44) u108 108),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z7766,(R u1 Z6 1)⟩,⟨(R u79 Z749 79),Z5047,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1857 104),Z6090,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2706 49),Z7036,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z172,Z3686,Z172,Z172⟩,⟨(R Z1071 u86 86),(R (R Z5459 u32 32) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2083,Z6563,Z2083,Z2083⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7173,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3877,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1308,(R Z5672 u102 102),Z1308,Z1308⟩,⟨Z2345,Z6762,Z2345,Z2345⟩,⟨(R Z3094 u44 44),Z7305,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4827 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5795 u102 102),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2536 113),Z6916,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3235 63),(R (R Z7638 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z7813,(R u65 Z34 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z5136 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1913,(R (R Z6214 u44 44) u108 108),Z1913,Z1913⟩,⟨Z2756,Z7067,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R (R Z5537 u32 32) u90 90) u96 96),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2131 u106 106),Z6626,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z7218,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4328 u32 32) u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1388,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1388,Z1388⟩,⟨Z2364,(R (R Z6834 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3127 63),(R (R Z7388 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z612,(R Z4872 u102 102),Z612,Z612⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z6945,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3260 127),Z7674,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7850,(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5158 u78 78) u102 102) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1945 u40 40),Z6338,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7115,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u22 Z261 22),Z3771,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5556 u90 90) u102 102),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2212 u44 44),Z6702,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2988,Z7244,Z2988,Z2988⟩⟩,⟨⟨Z455,(R (R Z4548 u32 32) u96 96),Z455,Z455⟩,⟨Z1447,(R (R Z5742 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6876 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,Z7459,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z659 79),(R Z4916 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R (R Z5935 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z6986,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,(R (R Z7707 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1006 84),(R Z5183 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2029,(R (R Z6476 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z7148,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3837,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R (R Z5602 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2312,Z6731,Z2312,Z2312⟩,⟨(R u63 Z3037 63),(R (R Z7267 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z4749,(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1496,(R Z5768 u106 106),Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6897,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3217,(R (R Z7592 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5003 u32 32) u96 96) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,Z6022,Z1812,Z1812⟩,⟨(R Z2673 u20 20),Z7006,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3392,Z7742,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R Z7782 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R (R Z5093 u78 78) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z7042,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3701,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u22 Z1081 22),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2089,(R (R Z6583 u44 44) u108 108),Z2089,Z2089⟩,⟨(R u88 Z2900 88),Z7186,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3881,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1349,Z5707,Z1349,Z1349⟩,⟨Z2350,(R (R Z6788 u44 44) u108 108),Z2350,Z2350⟩,⟨Z3106,Z7347,Z3106,Z3106⟩⟩,⟨⟨Z567,(R (R (R Z4850 u32 32) u96 96) u102 102),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5800 u102 102) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6922,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),Z7642,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R (R Z7835 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z5141 u32 32) u78 78) u96 96) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z6274 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2767,Z7096,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z227 65),Z3745,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5541 u32 32) u90 90) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,Z6670,Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z7225,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4470 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1393,Z1393⟩,⟨Z2368,(R (R Z6843 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u127 Z3151 127),Z7423,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4879,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1723,Z5828,Z1723,Z1723⟩,⟨(R u113 Z2574 113),Z6967,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3266 63),(R (R Z7680 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z949 84),(R (R Z5163 u78 78) u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,⟨(R u63 Z2811 63),Z7126,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u22 Z267 22),Z3794,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1259,(R Z5563 u90 90),Z1259,Z1259⟩,⟨Z2230,Z6714,Z2230,Z2230⟩,⟨Z2992,Z7248,Z2992,Z2992⟩⟩,⟨⟨Z472,(R Z4606 u102 102),Z472,Z472⟩,⟨Z1471,(R (R Z5748 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6881,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,Z7484,Z3200,Z3200⟩⟩,⟨⟨Z686,(R Z4952 u90 90),Z686,Z686⟩,⟨Z1783,Z5970,Z1783,Z1783⟩,⟨(R u113 Z2633 113),Z6990,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3322,(R (R Z7724 u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1011 84),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 Z2064 104),(R (R Z6514 u44 44) u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2870,Z7160,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z328 79),Z3849,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1296,(R (R Z5607 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2326,(R (R Z6743 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u127 Z3051 127),Z7282,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4761 u78 78) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1505 22),(R Z5772 u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2521 49),Z6901,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3221,Z7604,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5008 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z6034,Z1817,Z1817⟩,⟨(R u84 Z2683 84),Z7014,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3397,Z7747,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R (R Z7790 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R (R Z5107 u78 78) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,Z6130,Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R (R Z7048 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3707,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u22 Z1085 22),(R Z5522 u90 90),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2099,(R (R Z6610 u44 44) u108 108),Z2099,Z2099⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7193,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z3930 u32 32) u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1370,(R (R Z5712 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2355,Z6814,Z2355,Z2355⟩,⟨(R Z3118 u108 108),Z7352,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4854 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5806 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6934,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3250 127),Z7648,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,Z7840,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5145 u32 32) u78 78) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,Z6306,Z1931,Z1931⟩,⟨(R u22 Z2773 22),Z7104,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3759,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R Z5546 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2145,(R (R Z6678 u44 44) u108 108),Z2145,Z2145⟩,⟨Z2965,Z7229,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R (R Z5731 u32 32) u96 96),Z1404,Z1404⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R Z6851 u44 44) u108 108),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4907 u78 78) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1736,(R Z5849 u106 106),Z1736,Z1736⟩,⟨Z2593,Z6974,Z2593,Z2593⟩,⟨(R u63 Z3272 63),Z7689,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,(R Z5168 u78 78),Z969,Z969⟩,⟨(R u104 Z2004 104),Z6442,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2834 127),(R (R Z7132 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3823,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1282 u90 90),(R Z5578 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2237 u108 108),Z6721,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7253,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z480,(R Z4737 u90 90),Z480,Z480⟩,⟨Z1481,(R (R Z5752 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2477 u44 44),Z6888,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3209,(R (R Z7573 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z691,(R Z4969 u90 90),Z691,Z691⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨Z2645,Z6995,Z2645,Z2645⟩,⟨Z3326,Z7728,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z148,Z3668,Z148,Z148⟩,⟨(R u84 Z1020 84),(R Z5426 u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2074 104),Z6538,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7165 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3862,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,(R Z5623 u102 102),Z1300,Z1300⟩,⟨Z2330,Z6751,Z2330,Z2330⟩,⟨(R u127 Z3062 127),(R (R Z7286 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4813 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1509 22),Z5779,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2526 113),Z6906,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3225,(R (R Z7625 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z739 15),(R Z5012 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1828,Z6064,Z1828,Z1828⟩,⟨(R u84 Z2689 84),(R (R Z7027 u44 44) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3417,Z7758,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R (R Z7808 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R (R Z5112 u78 78) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,Z6163,Z1896,Z1896⟩,⟨(R u113 Z2745 113),Z7052,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3718,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1095 22),(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2107,Z6618,Z2107,Z2107⟩,⟨(R u49 Z2930 49),Z7200,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4146 u32 32) u78 78) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1381,(R (R Z5716 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2360,Z6827,Z2360,Z2360⟩,⟨(R Z3122 u108 108),(R (R Z7365 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z599,(R (R Z4858 u32 32) u96 96),Z599,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5811 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z6941 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3255 127),Z7658,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R (R Z7846 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5152 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1941,Z6326,Z1941,Z1941⟩,⟨(R Z2800 u102 102),Z7108,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z249,Z3763,Z249,Z249⟩,⟨Z1181,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1181,Z1181⟩,⟨Z2155,(R (R Z6684 u44 44) u108 108),Z2155,Z2155⟩,⟨Z2978,Z7237,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4528 u32 32) u96 96) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),(R (R (R Z5735 u32 32) u96 96) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6872,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3166 127),Z7444,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4912 u78 78) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5870,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2607 49),Z6981,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3295 127),Z7695,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5176 u78 78) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2010 104),Z6470,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2846 127),Z7136,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨Z1287,(R (R Z5598 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2295,(R (R Z6726 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3018,(R (R Z7260 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4744 u106 106),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1491,(R Z5758 u102 102),Z1491,Z1491⟩,⟨(R u104 Z2495 104),Z6892,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3213,(R (R Z7583 u44 44) u108 108),Z3213,Z3213⟩⟩,⟨⟨Z695,(R Z4975 u90 90),Z695,Z695⟩,⟨Z1799,(R (R Z6010 u44 44) u108 108),Z1799,Z1799⟩,⟨Z2664,Z6999,Z2664,Z2664⟩,⟨Z3352,Z7733,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3680,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1063,(R (R Z5454 u32 32) u96 96),Z1063,Z1063⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6551 u44 44) u108 108),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u104 Z2888 104),Z7169,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z349,Z3868,Z349,Z349⟩,⟨Z1304,(R (R Z5661 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2340,Z6755,Z2340,Z2340⟩,⟨Z3073,Z7291,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z545 79),(R Z4818 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1519,(R (R Z5789 u102 102) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2530 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3229,Z7631,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z744 79),(R Z5026 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1850 104),(R (R Z6082 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u84 Z2693 84),Z7031,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3433,(R (R Z7762 u44 44) u108 108),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z7767,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z5055,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1860,Z6094,Z1860,Z1860⟩,⟨(R u49 Z2707 49),Z7038,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3688,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1072 u86 86),(R (R Z5460 u32 32) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2084,Z6564,Z2084,Z2084⟩,⟨(R u104 Z2897 104),Z7177,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3878,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1314,(R Z5674 u102 102),Z1314,Z1314⟩,⟨Z2347,Z6763,Z2347,Z2347⟩,⟨(R Z3096 u44 44),Z7321,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4836,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5796 u102 102) u106 106),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2538 113),Z6917,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3237 63),Z7639,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7817,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z6215 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2764,(R (R Z7077 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1129,Z1129⟩,⟨(R Z2133 u106 106),(R (R Z6654 u44 44) u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),Z7219,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1389,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1389,Z1389⟩,⟨Z2365,Z6836,Z2365,Z2365⟩,⟨(R u63 Z3128 63),(R (R Z7390 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4874 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5823,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),Z6959,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3261 127),Z7677,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,Z7852,(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R Z5159 u78 78) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1946 u40 40),Z6342,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7117,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z262,Z3773,Z262,Z262⟩,⟨Z1235,(R (R Z5558 u90 90) u102 102),Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z6703,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2989,Z7245,Z2989,Z2989⟩⟩,⟨⟨Z459,(R (R Z4550 u32 32) u96 96),Z459,Z459⟩,⟨Z1452,(R (R Z5743 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6877 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,(R (R Z7479 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R Z4917 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u113 Z2623 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,Z7710,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5185 u78 78),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2061 104),Z6478,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2855,Z7150,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z315 15),Z3842,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1293,(R (R Z5604 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2317,Z6735,Z2317,Z2317⟩,⟨(R u127 Z3045 127),Z7270,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R (R Z4754 u78 78) u90 90),(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1497,(R Z5769 u106 106),Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6898,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3218,Z7593,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5004 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,Z6023,Z1813,Z1813⟩,⟨Z2678,Z7007,Z2678,Z2678⟩,⟨Z3393,(R (R Z7743 u44 44) u108 108),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R (R Z7787 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R (R Z5103 u78 78) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,Z6102,Z1873,Z1873⟩,⟨(R u113 Z2731 113),Z7043,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3703,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u22 Z1082 22),(R (R Z5514 u90 90) u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2090,Z6590,Z2090,Z2090⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7190,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z380,Z3882,Z380,Z380⟩,⟨Z1364,(R (R (R Z5708 u32 32) u96 96) u102 102),Z1364,Z1364⟩,⟨Z2351,Z6790,Z2351,Z2351⟩,⟨Z3108,(R (R Z7348 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨Z579,(R (R Z4851 u32 32) u96 96),Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5801 u102 102) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3247 63),Z7644,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R (R Z7836 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5142 u32 32) u78 78) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,(R (R Z6275 u44 44) u108 108),Z1923,Z1923⟩,⟨(R u22 Z2768 22),Z7097,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R (R Z5542 u90 90) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2142,(R (R Z6674 u44 44) u108 108),Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z7226,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4472 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R (R (R Z5725 u32 32) u96 96) u106 106),Z1394,Z1394⟩,⟨Z2369,Z6844,Z2369,Z2369⟩,⟨(R u127 Z3152 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4889,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1733,(R Z5838 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2575 113),Z6971,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3267 63),(R (R Z7681 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R (R Z5164 u78 78) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1999 u40 40),Z6410,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2814 63),Z7127,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z269,Z3799,Z269,Z269⟩,⟨Z1260,(R (R Z5566 u90 90) u106 106),Z1260,Z1260⟩,⟨Z2231,Z6716,Z2231,Z2231⟩,⟨Z3002,Z7249,Z3002,Z3002⟩⟩,⟨⟨Z475,(R Z4610 u102 102),Z475,Z475⟩,⟨Z1478,(R (R Z5749 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2454,Z6884,Z2454,Z2454⟩,⟨Z3201,Z7486,Z3201,Z3201⟩⟩,⟨⟨Z688,(R (R Z4955 u32 32) u96 96),Z688,Z688⟩,⟨Z1786,Z5982,Z1786,Z1786⟩,⟨(R u113 Z2634 113),Z6991,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3323,(R (R Z7725 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5421 u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2065 104),(R (R Z6515 u44 44) u108 108),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2880 u40 40),Z7162,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1297,(R Z5608 u102 102),Z1297,Z1297⟩,⟨Z2327,Z6746,Z2327,Z2327⟩,⟨(R u127 Z3056 127),(R (R Z7283 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4764 u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1506,(R Z5773 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2522 49),Z6902,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3222,(R (R Z7618 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5009 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨Z2684,Z7015,Z2684,Z2684⟩,⟨Z3399,(R (R Z7754 u44 44) u108 108),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7791,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R (R Z5108 u78 78) u90 90) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1892,(R (R Z6149 u44 44) u108 108),Z1892,Z1892⟩,⟨(R u113 Z2739 113),Z7049,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3710,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u22 Z1086 22),(R (R Z5525 u90 90) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2102,(R (R Z6611 u44 44) u108 108),Z2102,Z2102⟩,⟨Z2912,(R (R Z7197 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z390,(R (R Z4008 u32 32) u96 96),Z390,Z390⟩,⟨Z1371,(R (R Z5713 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2357,Z6817,Z2357,Z2357⟩,⟨Z3119,Z7356,Z3119,Z3119⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4855 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5807 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6935,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3252 127),Z7650,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,(R (R Z7843 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z864,(R (R (R Z5146 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨Z1932,Z6310,Z1932,Z1932⟩,⟨Z2774,Z7105,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R Z5548 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2146,(R (R Z6679 u44 44) u108 108),Z2146,Z2146⟩,⟨Z2966,(R (R Z7233 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4519 u32 32) u96 96) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R (R Z5732 u32 32) u96 96) u106 106),Z1410,Z1410⟩,⟨(R (R Z2397 u78 78) u106 106),Z6854,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3163 127),Z7440,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4909 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1737,Z5853,Z1737,Z1737⟩,⟨Z2594,(R (R Z6977 u44 44) u108 108),Z2594,Z2594⟩,⟨(R u127 Z3291 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5173 u78 78) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2006 104),Z6446,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2837 127),Z7133,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z3826,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R Z1283 u90 90),(R Z5581 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2238 u108 108),Z6722,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7254,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z481,Z4739,Z481,Z481⟩,⟨Z1482,(R (R Z5754 u102 102) u106 106),Z1482,Z1482⟩,⟨(R Z2478 u40 40),Z6889,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3210,Z7575,Z3210,Z3210⟩⟩,⟨⟨Z692,(R (R Z4970 u90 90) u102 102),Z692,Z692⟩,⟨Z1791,Z5995,Z1791,Z1791⟩,⟨Z2647,(R (R Z6996 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3327,Z7729,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z150,Z3670,Z150,Z150⟩,⟨Z1023,(R Z5427 u90 90),Z1023,Z1023⟩,⟨(R u104 Z2075 104),Z6540,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7166 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,(R (R Z5653 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2331,Z6752,Z2331,Z2331⟩,⟨(R u127 Z3063 127),Z7287,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1510,Z5785,Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6907,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3226,(R (R Z7626 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z741 15),(R Z5014 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1834,Z6070,Z1834,Z1834⟩,⟨Z2690,(R (R Z7028 u44 44) u108 108),Z2690,Z2690⟩,⟨Z3418,(R (R Z7759 u44 44) u108 108),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,(R (R Z7809 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z789 79),(R (R (R Z5116 u32 32) u78 78) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1897,Z6182,Z1897,Z1897⟩,⟨Z2750,Z7058,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1096 22),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2108,Z6622,Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z7215,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4148 u32 32) u78 78) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1382,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1382,Z1382⟩,⟨Z2361,Z6829,Z2361,Z2361⟩,⟨(R Z3123 u108 108),Z7366,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z602,(R Z4859 u102 102),Z602,Z602⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5812 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6942,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3256 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,(R (R Z7847 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z917,(R Z5153 u78 78),Z917,Z917⟩,⟨Z1942,(R (R Z6330 u44 44) u108 108),Z1942,Z1942⟩,⟨(R Z2801 u86 86),Z7112,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z251,Z3764,Z251,Z251⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5553 u90 90) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2156,(R (R Z6686 u44 44) u108 108),Z2156,Z2156⟩,⟨Z2979,Z7238,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4536 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,(R (R (R Z5736 u32 32) u96 96) u106 106),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6873,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,Z7450,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R Z4913 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1761 u102 102),Z5872,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2609 49),Z6982,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3296 127),Z7696,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5177 u78 78) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2013 104),(R (R Z6473 u44 44) u108 108),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2847 127),(R (R Z7140 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3830,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1289,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1289,Z1289⟩,⟨Z2300,Z6727,Z2300,Z2300⟩,⟨(R u63 Z3024 63),Z7262,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4746,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1492,(R Z5759 u102 102),Z1492,Z1492⟩,⟨(R Z2503 u108 108),Z6893,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3214,Z7584,Z3214,Z3214⟩⟩,⟨⟨Z696,(R Z4976 u90 90),Z696,Z696⟩,⟨Z1800,(R (R Z6011 u44 44) u108 108),Z1800,Z1800⟩,⟨(R Z2670 u20 20),Z7000,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3357,(R (R Z7736 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3682,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1064,(R (R (R Z5455 u32 32) u96 96) u102 102),Z1064,Z1064⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6558,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u88 Z2889 88),Z7170,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1305,(R (R Z5662 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2342,(R (R Z6759 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3086,Z7292,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4819 u90 90) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1520 22),(R Z5790 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2531 113),Z6913,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3232 63),Z7632,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5028 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1851 104),(R (R Z6083 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2694,Z7032,Z2694,Z2694⟩,⟨Z3434,Z7763,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33312 ok33312)
