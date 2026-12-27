import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s27984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620666875920) (lf 990883183661121574) (lf 57349)) (node (lf 11142328850567594819598) (lf 98959536488472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 900822188109135930) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 134148204101727) (lf 2023543) (lf 2023543))) (node (node (lf 5033517067) (lf 1080959579020197934) (lf 7969903268128231079992) (lf 5033517067)) (node (lf 135802102669479) (lf 1135039055815114776) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601495457864) (lf 963883578008715342) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 974959) (lf 1098953083654209544) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 117658683621460) (lf 7748542346939895201862) (lf 14429642899)) (node (lf 516151) (lf 837768490630152232) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 882786895388966932) (lf 3473695) (lf 3473695))) (node (node (lf 1564833) (lf 1135002771930857488) (lf 1564833) (lf 1564833)) (node (lf 4899512329) (lf 927837186387722286) (lf 4899512329) (lf 4899512329)) (node (lf 7584194661) (lf 105015709368376) (lf 7584194661) (lf 7584194661)) (node (lf 3539285) (lf 909828284765110308) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 98966985670680) (lf 8560280133385698639910) (lf 1335435)) (node (lf 102816485367955) (lf 864790088797028376) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972369429) (lf 900825486644019264) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950943288) (lf 828737101985251336) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222795) (lf 107214598209590) (lf 1098979471933669432) (lf 11745222795)) (node (lf 35737953558553) (lf 810733700471226396) (lf 35737953558553) (lf 35737953558553)) (node (lf 990912328639266970) (lf 138546787582036) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8658067521) (lf 7969939270536971042824) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378259) (lf 1135026965952036954) (lf 9003002010946742485066) (lf 1946378259)) (node (lf 1597507) (lf 864793387331960872) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 107758515421220) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 7453376399873705295892) (lf 3162411) (lf 3162411))) (node (node (lf 1581217) (lf 102260219002896) (lf 1581217) (lf 1581217)) (node (lf 128106595131529) (lf 864790090139303988) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855513644349823500462) (lf 945863686705791044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3514795) (lf 945863679390810148) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1613957) (lf 878297595318222876) (lf 9002839868166017318962) (lf 1613957)) (node (lf 29140480991253) (lf 1135009369000722456) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 9298122889031309770816) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 7453232278088559411208) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 981891933633462330) (lf 115455969345596) (lf 12013707411)) (node (lf 105565532897460) (lf 8855301932278463594524) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832853149) (lf 115461539487826) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 882786895388770324) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 119852807421968) (lf 1044956067077619804) (lf 8043618171440365453450)) (node (lf 1026930679425286276) (lf 981894675969933352) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 860288695038050342) (lf 1908841) (lf 1908841)) (node (lf 3277117) (lf 9002983966861419020308) (lf 3277117) (lf 3277117))) (node (node (lf 56628540203047) (lf 109959216431120) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 963869284357554228) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255332403) (lf 108864469827654) (lf 8255332403) (lf 8255332403)) (node (lf 3375473) (lf 1044953867785797668) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122313) (lf 102265520603176) (lf 945857082320977976) (lf 1122313)) (node (lf 134702591025301) (lf 981897974504865816) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068102) (lf 8043744296414825070664) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852565098911132447113276) (lf 828737102253850632) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 83418980840616371454885892) (lf 1135012670153392192) (lf 8560199085085080240196) (lf 83418980840616371454885892)) (node (lf 35738222026781) (lf 1080949679992766492) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 945830694914506760) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 1098959680723828756) (lf 3326229) (lf 3326229))) (node (node (lf 14832345237) (lf 100059182333968) (lf 14832345237) (lf 14832345237)) (node (lf 8486430125394151096454) (lf 1080981565829988392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 111057050353706) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162439) (lf 1044926379994693668) (lf 3162439) (lf 3162439))) (node (node (lf 57727112241161) (lf 1080983764853276688) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 8043708257722201391158) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 1098993770618060882) (lf 68727597867093) (lf 68727597867093)) (node (lf 3187075) (lf 1098969576328478758) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 100066497314832) (lf 7453367402570055188518) (lf 155659)) (node (lf 1581231) (lf 109955994943512) (lf 1581231) (lf 1581231)) (node (lf 102158438002440724053245970) (lf 102262635135034) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 6789068426640514777096) (lf 7986667575) (lf 7986667575))) (node (node (lf 1663115) (lf 878301994975412276) (lf 7969939296925250109496) (lf 1663115)) (node (lf 135801968320663) (lf 864776894657396764) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1080977168320561230) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 7969876220142187741192) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 131948912214051) (lf 9003002008747719229510) (lf 963870385950048390)) (node (lf 1564855) (lf 963869282075574312) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 990896931314827284) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 972858889278554132) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 98961684070416) (lf 1237135) (lf 1237135)) (node (lf 7047159881) (lf 95665565368366) (lf 7047159881) (lf 7047159881)) (node (lf 7584211023) (lf 107758515421244) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 101162317971492) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 107214866432024) (lf 1098969576329019430) (lf 7158066364012550996100)) (node (lf 8929061901273753084066) (lf 1080962874132037656) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158341) (lf 8043708263219759530048) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 909801896485879816) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892968591) (lf 1080963977066709046) (lf 990899676335603772) (lf 13892968591)) (node (lf 66524279136281) (lf 810733702887145500) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1080981566367072342) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 8560262102494514708488) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107127819) (lf 138549404860536) (lf 9002984000946279481426) (lf 6107127819)) (node (lf 680003) (lf 102262634922024) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 115461539381284) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 8117477200926966628372) (lf 3457327) (lf 3457327))) (node (node (lf 352291) (lf 900825483422728208) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 8043681235024925491252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194665) (lf 990899682979577924) (lf 7584194665) (lf 7584194665)) (node (lf 3309923) (lf 107759387836452) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 837759151358033948) (lf 8560172053591711318066) (lf 4764803079)) (node (lf 33538930286613) (lf 963875879145439256) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400518164) (lf 1135012667536113728) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2072701) (lf 747672312182259720) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 1135009371618508858) (lf 1044956066809086012) (lf 12013756563)) (node (lf 12886417590) (lf 7896107269240841109532) (lf 12886417590) (lf 12886417590)) (node (lf 778331) (lf 105012487553032) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 990873288056274964) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799962132) (lf 85764591550480) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98530627489893313900199942) (lf 113255335444520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 909832139229970470) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408193) (lf 1044916484659019796) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 981897974504865808) (lf 100617059360903) (lf 100617059360903)) (node (lf 893003) (lf 9298239976024551850036) (lf 893003) (lf 893003)) (node (lf 16443662547) (lf 972888576562495562) (lf 16443662547) (lf 16443662547)) (node (lf 3178869) (lf 120953527566372) (lf 3178869) (lf 3178869)))) (node (node (node (lf 40133852274697) (lf 131952334995496) (lf 101162318004280) (lf 40133852274697)) (node (lf 134152566751380) (lf 117653516222488) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108003719927611542) (lf 8855419050058031251528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754468946164) (lf 7969822176946659196936) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 810733704834072708) (lf 1080973874818842696) (lf 8560235113882099269700) (lf 810733704834072708)) (node (lf 68723570860061) (lf 8855401011470265925660) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 1044940126038065160) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 801722104780570644) (lf 3490073) (lf 3490073))) (node (node (lf 778273) (lf 113254932480016) (lf 778273) (lf 778273)) (node (lf 4899528773) (lf 119854821228584) (lf 4899528773) (lf 4899528773)) (node (lf 131957033582792) (lf 12818677802) (lf 131957033582792) (lf 131957033582792)) (node (lf 3293511) (lf 107756703268900) (lf 3293511) (lf 3293511))) (node (node (lf 57728185999369) (lf 1135039055815114768) (lf 57728185999369) (lf 57728185999369)) (node (lf 130855776895118) (lf 8855419040162426601526) (lf 130855776895118) (lf 130855776895118)) (node (lf 112434676557187077582389300) (lf 118754504335448) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3416479) (lf 801732000385220646) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 113260637044752) (lf 882796793678037030) (lf 1204357)) (node (lf 1466419) (lf 119852807553048) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 1080966173204283450) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 7748299118475156291592) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286277) (lf 1080962877555081268) (lf 8117540271112959230008) (lf 1286277)) (node (lf 9076653869361651826838) (lf 963856087935942684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1080981565829988436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 9002893888271801679880) (lf 2056439) (lf 2056439))) (node (node (lf 48932092846089) (lf 981902377450422358) (lf 8560235117180634153034) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 864791188308672552) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 81371108990996) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 1098959680723976212) (lf 3326245) (lf 3326245))) (node (node (lf 2214830105) (lf 98964099989520) (lf 2214830105) (lf 2214830105)) (node (lf 119310502125765) (lf 9298239972726016966702) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194343) (lf 120952655151164) (lf 16175194343) (lf 16175194343)) (node (lf 3293529) (lf 115454224334884) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630585349) (lf 117658683621400) (lf 972885277557686314) (lf 4630585349)) (node (lf 1482805) (lf 900819985864507416) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 963875879145603136) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615675) (lf 1044909887320260616) (lf 8389615675) (lf 8389615675))) (node (node (lf 1543675923) (lf 864793393975787578) (lf 990900775847247932) (lf 1543675923)) (node (lf 31339638497305) (lf 837755298235498524) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369947) (lf 9298239996915272777818) (lf 8389369947) (lf 8389369947)) (node (lf 2105537) (lf 9003001974662858768392) (lf 2105537) (lf 2105537))) (node (node (lf 10537361547) (lf 98959536357392) (lf 1044950569519480914) (lf 10537361547)) (node (lf 1728707) (lf 105558753935400) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 120952655151140) (lf 15638257863) (lf 15638257863)) (node (lf 3309875) (lf 7969939277134040809492) (lf 3309875) (lf 3309875))) (node (node (lf 10773132748219717271556) (lf 981890277923356688) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107553867) (lf 8855364995867386429492) (lf 6107553867) (lf 6107553867)) (node (lf 17248952553) (lf 107764958199876) (lf 17248952553) (lf 17248952553)) (node (lf 3260777) (lf 1044946171204288548) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11208302727) (lf 107212853379100) (lf 9002956961756329164850) (lf 11208302727)) (node (lf 64325255864341) (lf 1135012667535654936) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 8855365006862502707272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 990866690986557448) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29139004497941) (lf 927848738507571264) (lf 1099005860212703292) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 9298059818845317169180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832836769) (lf 74773166522376) (lf 14832836769) (lf 14832836769)) (node (lf 3440913) (lf 7231871355800711905300) (lf 3440913) (lf 3440913))) (node (node (lf 10478164998020038606868) (lf 864776894657298448) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 127007486189767) (lf 113257751363624) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 1044940128051331110) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522881) (lf 801731996492808228) (lf 3522881) (lf 3522881))) (node (node (lf 1035923583015338118) (lf 117653516222480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 761925) (lf 7600923349557583544374) (lf 761925) (lf 761925)) (node (lf 16846315731) (lf 111063493083210) (lf 16846315731) (lf 16846315731)) (node (lf 3342709) (lf 134148204101668) (lf 3342709) (lf 3342709)))) (node (node (node (lf 79791760605869319544422404) (lf 810743601377476654) (lf 7969876246530466807864) (lf 79791760605869319544422404)) (node (lf 30239992635415) (lf 138546787287064) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 9298239987019668127816) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754468896988) (lf 9002839845076273135624) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 810733704834072708) (lf 963883583041880142) (lf 8560262135479863541828) (lf 810733704834072708)) (node (lf 68723570810909) (lf 9298140883638609985564) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 1098953083654496264) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 7305739396888977145876) (lf 3391773) (lf 3391773))) (node (node (lf 778267) (lf 8053391376) (lf 778267) (lf 778267)) (node (lf 5973286983) (lf 138546787581992) (lf 5973286983) (lf 5973286983)) (node (lf 7315742763) (lf 882803389875388466) (lf 7315742763) (lf 7315742763)) (node (lf 3195219) (lf 97860561813540) (lf 3195219) (lf 3195219))) (node (node (lf 10920940896786378424328) (lf 864776894657298456) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 925775) (lf 7600923351756606799930) (lf 925775) (lf 925775)) (node (lf 112434676557187076642734132) (lf 120953527591004) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3359103) (lf 7453313359374526644262) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 10939727888) (lf 8560235097389424853030) (lf 1204359)) (node (lf 92487031319405306755432466) (lf 95663149137944) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970752647314) (lf 900825484228100160) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077753) (lf 9002677715489687502856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 878304194132918326) (lf 990893080339775544) (lf 3154255887)) (node (lf 31339772813353) (lf 1134992876326158364) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139083) (lf 119854821228628) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958079) (lf 8117477194329896861704) (lf 1958079) (lf 1958079))) (node (node (lf 84628054252196339615170568) (lf 1135024766928781398) (lf 8560262138778398425162) (lf 84628054252196339615170568)) (node (lf 11806492703664705568800) (lf 981884780365135912) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 105014500835364) (lf 7852564517) (lf 7852564517)) (node (lf 3375401) (lf 8117450179329202356244) (lf 3375401) (lf 3375401))) (node (node (lf 4362346521) (lf 100061195714576) (lf 4362346521) (lf 4362346521)) (node (lf 119310502125705) (lf 7379535397975390371892) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 7248535612) (lf 16040943791) (lf 16040943791)) (node (lf 3440987) (lf 7248248868) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122437) (lf 13087211544) (lf 1098999263142838314) (lf 1122437)) (node (lf 64325255864371) (lf 1135007169977434136) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 1135012667535818816) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599003) (lf 6567788562548890320904) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422773267) (lf 102265520816186) (lf 111057922768956) (lf 3422773267)) (node (lf 66524816023593) (lf 7379562406379015110684) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820701) (lf 12818571306) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 747678904554389524) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 109955994812432) (lf 9003002018643323879512) (lf 14698111123)) (node (lf 5704818693) (lf 105561169854504) (lf 5704818693) (lf 5704818693)) (node (lf 16577781959) (lf 7248535588) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 9002956945263654748180) (lf 3506487) (lf 3506487))) (node (node (lf 10773348927598900822020) (lf 927851479636181008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206509461643) (lf 1080962874132299828) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255348851) (lf 909835982755938374) (lf 8255348851) (lf 8255348851)) (node (lf 3195245) (lf 990907372917112868) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208417415) (lf 1134996726765027356) (lf 1098976173398786098) (lf 11208417415)) (node (lf 64324987297813) (lf 1080973869248479256) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 981894675970031688) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658419804) (lf 8117369107938839773192) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46732801187861) (lf 963877535526600768) (lf 891820485607211076) (lf 46732801187861)) (node (lf 137451705688242) (lf 927827293198991388) (lf 137451705688242) (lf 137451705688242)) (node (lf 17181671584) (lf 891787499385962504) (lf 17181671584) (lf 17181671584)) (node (lf 3178773) (lf 8560036929110215540756) (lf 3178773) (lf 3178773))) (node (node (lf 14832345243) (lf 963856087935844368) (lf 14832345243) (lf 14832345243)) (node (lf 127008023109831) (lf 131948912214056) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 1098983323579875366) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227973) (lf 909818389160312868) (lf 3227973) (lf 3227973))) (node (node (lf 22542605918217) (lf 138546787287056) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 9298023804341949300790) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 990907379560972370) (lf 2007157) (lf 2007157)) (node (lf 3424633) (lf 945847186716180518) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960357789828) (lf 864786796906020910) (lf 9002893914660080746552) (lf 109960357789828)) (node (lf 101717107957927) (lf 1135024762163740696) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 1080977167783460942) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056863) (lf 972852292208787464) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 113260637388878) (lf 9003002007648207601732) (lf 3691192343)) (node (lf 11658900736126696718364) (lf 95663149137960) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1892515) (lf 860285395295158292) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 8117396136133673811988) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 95663149137936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933166964745) (lf 837765193840148526) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 105015708975160) (lf 16040943819) (lf 16040943819)) (node (lf 3375445) (lf 1098976173398310948) (lf 3375445) (lf 3375445))) (node (node (lf 10994736881380117200906) (lf 963856087935844376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 598033) (lf 864793391090106426) (lf 598033) (lf 598033)) (node (lf 1135041812513980596) (lf 127550597431391) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3473791) (lf 828753598149492774) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 90117) (lf 10939072528) (lf 1044926379994873894) (lf 90117)) (node (lf 11745419407) (lf 100059182333976) (lf 11745419407) (lf 11745419407)) (node (lf 50033618231379) (lf 9298059835337991585850) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147495) (lf 666607514057605128) (lf 8121147495) (lf 8121147495))) (node (node (lf 9814001136677396004875) (lf 95668451344430) (lf 8117477220718175928376) (lf 9814001136677396004875)) (node (lf 135802102669463) (lf 138546787581976) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691760790363645214744) (lf 9298122896727891165262) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 974943) (lf 7305793433487435923464) (lf 974943) (lf 974943))) (node (node (lf 12282159239) (lf 117660831105108) (lf 9002920943954426413126) (lf 12282159239)) (node (lf 516143) (lf 864790088797028392) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 945860935041040404) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 891794094777925652) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 864790088797028368) (lf 1269911) (lf 1269911)) (node (lf 57730333745221) (lf 9298086850338686091310) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389533805) (lf 101162318291000) (lf 8389533805) (lf 8389533805)) (node (lf 3359063) (lf 972878680487821348) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 100066497314840) (lf 9003001991155533185062) (lf 1597579)) (node (lf 133603213615283) (lf 900818886352863256) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995625029) (lf 9298059838636526469184) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 74770817515528) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706443) (lf 963877534855512118) (lf 909834881834975292) (lf 13892706443)) (node (lf 66524816023607) (lf 7896017197248293535772) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126020867820241050) (lf 8855419057754612645974) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658034801) (lf 8117513223126915891208) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 131954482544752) (lf 9003056054142271029322) (lf 3959660571)) (node (lf 565315) (lf 900822184887795752) (lf 565315) (lf 565315)) (node (lf 134155989721284) (lf 108864469516324) (lf 134155989721284) (lf 134155989721284)) (node (lf 3244331) (lf 891794097328144404) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 981886979388424208) (lf 1335331) (lf 1335331)) (node (lf 128107668906121) (lf 8855301945472603127860) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974385) (lf 945863680263340100) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 972885277557686308) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 810737553593761820) (lf 1044932977064640562) (lf 13221666949)) (node (lf 64324987412517) (lf 900825483422728216) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 8855419045659984740416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846250171) (lf 7969741112153366380552) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 1080966176089964602) (lf 1098993765584617532) (lf 14161191059)) (node (lf 105565532897460) (lf 864776898415689756) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103053766813) (lf 127556167467103) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 909808493555646484) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 131948911722512) (lf 1098999263142969436) (lf 1286173)) (node (lf 125357547602052) (lf 1080973869248479272) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642343) (lf 105014501015590) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326269) (lf 8560280123490093989908) (lf 3326269) (lf 3326269))) (node (node (lf 88859811084653856798556166) (lf 1135017065582231568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 9298122882434240004148) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 108858899685446) (lf 7718199347) (lf 7718199347)) (node (lf 3441009) (lf 118754504278052) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13745036271623) (lf 105564055535656) (lf 972878680487854136) (lf 13745036271623)) (node (lf 101167217918100) (lf 1080977167783411736) (lf 101167217918100) (lf 101167217918100)) (node (lf 972895731106496662) (lf 8855401035659521736776) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852675792886373586534460) (lf 7231952413996934955016) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 83418980840616371656237060) (lf 109962102210632) (lf 9002920942854914785348) (lf 83418980840616371656237060)) (node (lf 68723839311931) (lf 85769960718364) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 972852292678778888) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 801722101559345172) (lf 3375385) (lf 3375385))) (node (node (lf 990879889489084564) (lf 102258474024976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466154191170060422) (lf 117655797940264) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 115461539381290) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211591) (lf 91266713174052) (lf 3211591) (lf 3211591))) (node (node (lf 31338833158153) (lf 119854821228560) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532684431) (lf 927841586850152502) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 1098993765584724050) (lf 68727597867061) (lf 68727597867061)) (node (lf 3219847) (lf 7231925408891845099558) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265520603152) (lf 7748515307749944885286) (lf 77978150488493595035746308)) (node (lf 1974447) (lf 113254932480024) (lf 1974447) (lf 1974447)) (node (lf 102158438020455122562727954) (lf 1135009369000935482) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 666607515668217864) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624270987) (lf 963869287243235380) (lf 8117513249515194957880) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 900805692213231644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 9298239990318203011150) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105591) (lf 8117450172732132589576) (lf 2105591) (lf 2105591))) (node (node (lf 48929945346069) (lf 131954482479188) (lf 1098987168515063878) (lf 48929945346069)) (node (lf 1564847) (lf 1080962874132037672) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 990873288258060308) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 990873288056471572) (lf 3227941) (lf 3227941))) (node (node (lf 1564815) (lf 963869282075574288) (lf 1564815) (lf 1564815)) (node (lf 5973286921) (lf 8855401021365870575662) (lf 5973286921) (lf 5973286921)) (node (lf 7584210991) (lf 111057050353724) (lf 7584210991) (lf 7584210991)) (node (lf 3178841) (lf 1098979471933243428) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1089541) (lf 105564055535640) (lf 1098976173398310954) (lf 1089541)) (node (lf 8929043885775664726162) (lf 98964099989528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 8855365002464456196160) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 945830694041714696) (lf 2056315) (lf 2056315))) (node (node (lf 927837190347636870) (lf 107214598504502) (lf 1044942872669356092) (lf 927837190347636870)) (node (lf 35737953542185) (lf 9297969746852769595420) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869909) (lf 9298239994716249522262) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 972852293551194120) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 85763786211344) (lf 8560280157574954451026) (lf 6107389979)) (node (lf 1614019) (lf 1135009369000722472) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 115455096930340) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 8560199058696801173524) (lf 3162419) (lf 3162419))) (node (node (lf 417827) (lf 927847081589604368) (lf 417827) (lf 417827)) (node (lf 1044953874296258696) (lf 8855337974269622157364) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8657969261) (lf 990899676537126980) (lf 8657969261) (lf 8657969261)) (node (lf 3342691) (lf 1098986069003108388) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4765048839) (lf 864780749122306076) (lf 9002893911361545863218) (lf 4765048839)) (node (lf 64325524332597) (lf 981890277923356696) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 927851480038883400) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 9002758780282980319240) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14161240211) (lf 1135014320964337722) (lf 120953527566396) (lf 14161240211)) (node (lf 12886417588) (lf 8043681221830785957916) (lf 12886417588) (lf 12886417588)) (node (lf 778327) (lf 74773166325768) (lf 778327) (lf 778327)) (node (lf 3457291) (lf 1044916484390027284) (lf 3457291) (lf 3457291))) (node (node (lf 10478164982626875818004) (lf 783712100156669968) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217785703672605851654) (lf 963883575726948392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 945860936248999974) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 9003056024455457079316) (lf 3440961) (lf 3440961))) (node (node (lf 127005875364007) (lf 1080977167783411728) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241738821) (lf 1135006070466347060) (lf 6241738821) (lf 6241738821)) (node (lf 16443662515) (lf 990902975072010314) (lf 16443662515) (lf 16443662515)) (node (lf 3195253) (lf 1098999263142838308) (lf 3195253) (lf 3195253)))) (node (node (node (lf 40134926016521) (lf 131948912074792) (lf 1098979471933276216) (lf 40134926016521)) (node (lf 134152768102548) (lf 119852807913496) (lf 134152768102548) (lf 134152768102548)) (node (lf 1777753) (lf 981894677983346760) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975708) (lf 8117396129536604045320) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85771907383428) (lf 1135017068199903304) (lf 945863681135755332) (lf 85771907383428)) (node (lf 35738221977629) (lf 963856090218020892) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 1044909887320743944) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 9002812830075578630164) (lf 3522841) (lf 3522841))) (node (node (lf 221207) (lf 5637472272) (lf 221207) (lf 221207)) (node (lf 48933166964805) (lf 1135026961187029032) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033566408) (lf 134153237332010) (lf 131957033566408) (lf 131957033566408)) (node (lf 3342663) (lf 115454224187428) (lf 3342663) (lf 3342663))) (node (node (lf 10920724715757726105608) (lf 138546787581968) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130855776862350) (lf 1080963974181027894) (lf 130855776862350) (lf 130855776862350)) (node (lf 112434676557187077582258228) (lf 1098997064119607384) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3441021) (lf 9002812839971183280166) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 10939432976) (lf 9002893904764476096550) (lf 1335429)) (node (lf 63225878470707) (lf 131948911853592) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089990970954113218) (lf 9298239979323086733370) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 7969660047360073564168) (lf 16577650871) (lf 16577650871))) (node (node (lf 10470113412) (lf 98966986227764) (lf 8560262128882793775160) (lf 10470113412)) (node (lf 9076653868811560468630) (lf 981870486713860124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 117655797940308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056431) (lf 7969885227341442498568) (lf 2056431) (lf 2056431))) (node (node (lf 84626873552489231146975240) (lf 981902379597906006) (lf 945866979670638666) (lf 84626873552489231146975240)) (node (lf 11806492703664705601592) (lf 900819985864507432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 1098959680724000788) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 7453367392674450538516) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 1135006070465789968) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147973) (lf 6863008549512073887796) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194319) (lf 127556167467068) (lf 16175194319) (lf 16175194319)) (node (lf 3342681) (lf 118753161871396) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483200005) (lf 117660831105048) (lf 1044942872669356074) (lf 2483200005)) (node (lf 33538930286643) (lf 927841584031383576) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076821) (lf 981890277923520576) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255135803) (lf 74774038741000) (lf 8255135803) (lf 8255135803))) (node (node (lf 1812111379) (lf 900822190994817082) (lf 945866977925742652) (lf 1812111379)) (node (lf 66524279119913) (lf 7896044218846057807900) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869853) (lf 1135039055815180400) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 1044909887589253128) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 100059182202896) (lf 9003056058540317540434) (lf 12550643867)) (node (lf 1613893) (lf 963875879145439272) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 127556167467044) (lf 15638257831) (lf 15638257831)) (node (lf 3326259) (lf 8117513229723985657876) (lf 3326259) (lf 3326259))) (node (node (lf 10773348927599102173218) (lf 1080969471201902608) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7181262859) (lf 927840487338524724) (lf 7181262859) (lf 7181262859)) (node (lf 140753663541480) (lf 107759388057668) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309929) (lf 111057922768932) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355786375) (lf 963877533110681628) (lf 9002983983354093436978) (lf 13355786375)) (node (lf 33538661720085) (lf 109956800512024) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 927851482454802504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329366077) (lf 1044909887320309768) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46731190542357) (lf 105558753935395) (lf 134148204101692) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 927827290783072284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17181671640) (lf 882810539452432392) (lf 17181671640) (lf 17181671640)) (node (lf 3457297) (lf 7748380189865518874644) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020239958036) (lf 900805692213133328) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 113812943986823) (lf 1135020364117164072) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205487820872) (lf 1044926379995160614) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3547567) (lf 828753594659684388) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981061849222) (lf 119852807913488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 892997) (lf 864791189650931766) (lf 892997) (lf 892997)) (node (lf 16846315699) (lf 111057922941002) (lf 16846315699) (lf 16846315699)) (node (lf 3252619) (lf 801731996492840998) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9195012228) (lf 878300895061114926) (lf 8117450199120411656248) (lf 9195012228)) (node (lf 65424633258023) (lf 981902372551442456) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882121) (lf 1135017065582624840) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056891) (lf 882780298319200264) (lf 1056891) (lf 1056891))) (node (node (lf 98966516703364) (lf 981897979403911246) (lf 972885278900027460) (lf 98966516703364)) (node (lf 11658630518499585720348) (lf 1080949680529866780) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1925351) (lf 105013292859412) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 7453313349478921994260) (lf 3440925) (lf 3440925))) (node (node (lf 188431) (lf 138546786926608) (lf 188431) (lf 188431)) (node (lf 7047028807) (lf 6862999539014284247086) (lf 7047028807) (lf 7047028807)) (node (lf 7449960523) (lf 105015306715186) (lf 7449960523) (lf 7449960523)) (node (lf 3277139) (lf 882803388063301668) (lf 3277139) (lf 3277139))) (node (node (lf 10994520702000933650442) (lf 900805692213133336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 647185) (lf 864793388674187322) (lf 647185) (lf 647185)) (node (lf 139104664576181) (lf 1098999268176199772) (lf 139104664576181) (lf 139104664576181)) (node (lf 3383707) (lf 7969822193439333613606) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 13087211536) (lf 9002956955159259398182) (lf 1335431)) (node (lf 102816619602099) (lf 1080959575597105176) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 7896107289032050409536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305946681) (lf 747672307484622856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 864791194952532022) (lf 9003002001051137835064) (lf 5301739535)) (node (lf 31339772813337) (lf 6715398554930970476572) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 1135026961187029076) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058960071049406) (lf 8560199052099731406856) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 84628054252200188107210760) (lf 1080983768276009050) (lf 9002983996548232970314) (lf 84628054252200188107210760)) (node (lf 12953526433) (lf 1080963973643681832) (lf 12953526433) (lf 12953526433)) (node (lf 6778560549) (lf 12818137124) (lf 6778560549) (lf 6778560549)) (node (lf 3424553) (lf 8560172037099036901396) (lf 3424553) (lf 3424553))) (node (node (lf 4362346513) (lf 100063611633680) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147913) (lf 837768492375031860) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 891820491177246788) (lf 16040911055) (lf 16040911055)) (node (lf 3490139) (lf 134148203708452) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 138551552344088) (lf 828760191998033970) (lf 10000343173)) (node (lf 33538661834789) (lf 864793387331960856) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045637) (lf 8043744292016778559552) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 6789149491433807593480) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 963872585778118714) (lf 1098989367538040892) (lf 5570453523)) (node (lf 66524816023577) (lf 7600923335263932383260) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 105015306608690) (lf 68725718556701) (lf 68725718556701)) (node (lf 3252619) (lf 801722100888141844) (lf 3252619) (lf 3252619))) (node (node (lf 12550627467) (lf 113254932348944) (lf 1044953868054364248) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 1135012667535654952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 134148203995172) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 8117540251321749930004) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 109956800512016) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 1135006070466052148) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679251) (lf 972886377539240006) (lf 7852679251) (lf 7852679251)) (node (lf 3244397) (lf 1044950569250865188) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355901063) (lf 1135014318951071772) (lf 882806686598266936) (lf 13355901063)) (node (lf 101716973740181) (lf 109959216431128) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1080973869248577608) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419772) (lf 8560090965708674318344) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83417800140907063963435012) (lf 981890282822516800) (lf 9002902928456405270596) (lf 83417800140907063963435012)) (node (lf 1126004372998078618) (lf 9298086840443081441308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17181638816) (lf 909832137216704520) (lf 17181638816) (lf 17181638816)) (node (lf 3195157) (lf 747678909252026388) (lf 3195157) (lf 3195157))) (node (node (lf 10805813397) (lf 85769960259600) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151111) (lf 8053751848) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487591464) (lf 107764957872170) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260741) (lf 945847186716147748) (lf 3260741) (lf 3260741))) (node (node (lf 57727112241189) (lf 981902372551442448) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 900819986669961270) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867123) (lf 1044950569250971730) (lf 68727597867123) (lf 68727597867123)) (node (lf 3449251) (lf 990883183660974118) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13422895238) (lf 95668451049518) (lf 7969885253729721565240) (lf 13422895238)) (node (lf 101717107957911) (lf 1080983764853276696) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 113257751412814) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007735) (lf 990866690986704904) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 113262784872526) (lf 1044942872938086468) (lf 5838675991)) (node (lf 1564735) (lf 1080959575597105192) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 8560117993903508357140) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 963865983540641808) (lf 1319067) (lf 1319067)) (node (lf 57729259986953) (lf 864786791604420654) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 882810542673657912) (lf 16846250187) (lf 16846250187)) (node (lf 3391829) (lf 101159096746020) (lf 3391829) (lf 3391829))) (node (node (lf 1433647) (lf 1080949679992307736) (lf 1433647) (lf 1433647)) (node (lf 925713) (lf 9298023806540972556346) (lf 925713) (lf 925713)) (node (lf 138554908754100) (lf 1099005865245966440) (lf 138554908754100) (lf 138554908754100)) (node (lf 3506559) (lf 9002839861568947552294) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 95668450738192) (lf 91266713354278) (lf 155653)) (node (lf 16040452263) (lf 102258474024984) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222141603906) (lf 9298086856935755857978) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 6124985639985762959368) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171595) (lf 1135002774548742190) (lf 8560199078488010473528) (lf 1171595)) (node (lf 100617327796375) (lf 810733698323644444) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 981897976518230094) (lf 14564384969) (lf 14564384969)) (node (lf 909407) (lf 7453367386077380771848) (lf 909407) (lf 909407))) (node (node (lf 14429642887) (lf 119857706909780) (lf 945864780647383110) (lf 14429642887)) (node (lf 1581247) (lf 900818886352863272) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 945837291984273428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 909808493555843092) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 900818886352863248) (lf 1269903) (lf 1269903)) (node (lf 48933166948361) (lf 963865983540953134) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788193594314408036) (lf 1098983324787834936) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408215) (lf 990893079265738788) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 107214597963800) (lf 1044926380263669798) (lf 1335443)) (node (lf 133603213631667) (lf 98961684070424) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 927847081992372288) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643491687329514818043960) (lf 882780298319003656) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11745222791) (lf 981884785264377910) (lf 945863679390810172) (lf 11745222791)) (node (lf 31339772715033) (lf 8043591149838238384156) (lf 31339772715033) (lf 31339772715033)) (node (lf 1126020867820175514) (lf 981902374564741206) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658034753) (lf 945830695786921992) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 1135039058432458864) (lf 1098989367538319434) (lf 6107144219)) (node (lf 581699) (lf 102260219002920) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 111063492804644) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 9002902902068126203924) (lf 3260715) (lf 3260715))) (node (node (lf 303139) (lf 102262634922000) (lf 303139) (lf 303139)) (node (lf 1044953874296258756) (lf 864790092555223092) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856946281) (lf 972885284470063172) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195235) (lf 990899676335603748) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1105927) (lf 819744752848519196) (lf 1098976173398392882) (lf 1105927)) (node (lf 64324987412501) (lf 927847081589604376) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 1080969471739166784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846119099) (lf 8117315064743311228936) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 1080971125435793466) (lf 1044953867785797692) (lf 12013723795)) (node (lf 105565532897460) (lf 7600959364060951412764) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353181) (lf 12818677855) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 945837291111481364) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025429) (lf 8053260304) (lf 1099005860212736104) (lf 33537051025429)) (node (lf 1630279) (lf 109959216431144) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 882810541465698342) (lf 62129454243881) (lf 62129454243881)) (node (lf 3350935) (lf 990873289130475540) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 113255335444496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614469) (lf 8855419039062914973748) (lf 614469) (lf 614469)) (node (lf 16577896691) (lf 1098987168514957382) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 1098997064119549988) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745036271621) (lf 119857706909736) (lf 990893079265771576) (lf 13745036271621)) (node (lf 134152768102578) (lf 113257751363608) (lf 134152768102578) (lf 134152768102578)) (node (lf 1108004270019068054) (lf 963880279473832008) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139105067245789) (lf 7453313342881852227592) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99516339626131) (lf 109964249694280) (lf 7969939303522319876164) (lf 99516339626131)) (node (lf 33539064504349) (lf 1134992876326518812) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 990896930509520904) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 7231925398996240449556) (lf 3408153) (lf 3408153))) (node (node (lf 270363) (lf 105557411561488) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 1135024762163740712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582820) (lf 120959097602090) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227975) (lf 1098969576328445988) (lf 3227975) (lf 3227975))) (node (node (lf 57728185999397) (lf 1135026961187029008) (lf 57728185999397) (lf 57728185999397)) (node (lf 130855776895174) (lf 1080963973643927606) (lf 130855776895174) (lf 130855776895174)) (node (lf 66528305913909) (lf 990910671653404760) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375485) (lf 7453286337776762372134) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 105564055535632) (lf 7969876236634862157862) (lf 1106053)) (node (lf 1974465) (lf 5637472280) (lf 1974465) (lf 1974465)) (node (lf 102158438020456222074355730) (lf 8043744288718243676218) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 7231790284410349322248) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 963877534721294388) (lf 945857084065988664) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 927827290380107804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104575551798932480008470554) (lf 1135020364117508174) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105583) (lf 8560172030501967134728) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 13087211604) (lf 7969939306820854759498) (lf 31337759285257)) (node (lf 1581121) (lf 98964099989544) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1044916484390510612) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 1044916484390223892) (lf 3260709) (lf 3260709))) (node (node (lf 855771900466610318) (lf 981883680853491728) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7047028745) (lf 9298122879135705120814) (lf 7047028745) (lf 7047028745)) (node (lf 7449731119) (lf 115455096930364) (lf 7449731119) (lf 7449731119)) (node (lf 3211609) (lf 107756703416356) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1409359877) (lf 107215269134360) (lf 972878680487821354) (lf 1409359877)) (node (lf 8929061900174174208146) (lf 1135006070465789976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158293) (lf 927847084408291392) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615723) (lf 972852292208590856) (lf 8389615723) (lf 8389615723))) (node (node (lf 1224996691971784712) (lf 1135007172595253302) (lf 107759387836476) (lf 1224996691971784712)) (node (lf 35737953542169) (lf 7896026204447548293148) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605909) (lf 1135024762164019286) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050817) (lf 9002983960264349253640) (lf 17249050817) (lf 17249050817))) (node (node (lf 85232590957988797898440714) (lf 2684551184) (lf 990907373990936658) (lf 85232590957988797898440714)) (node (lf 1630403) (lf 900825483422728232) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 118753631862820) (lf 16040927463) (lf 16040927463)) (node (lf 3227955) (lf 909808495837659156) (lf 3227955) (lf 3227955))) (node (node (lf 1368227) (lf 105558753935376) (lf 1368227) (lf 1368227)) (node (lf 1044953874296242312) (lf 900818889574252596) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13577380161132323242088) (lf 1044942878508122180) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178857) (lf 108858899480612) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597689991) (lf 927848736091652124) (lf 9002902918560800620594) (lf 9597689991)) (node (lf 31339638464533) (lf 1080969471201902616) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 7896134315027861192776) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732019261) (lf 74770817564680) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161436819) (lf 900825489529700416) (lf 1098999263142838332) (lf 14161436819)) (node (lf 1531963) (lf 8855337961075482624028) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 860278797419986952) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 81371108507668) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280084) (lf 810733698323546128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 981897974504865832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 972882534013272102) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 1098959680724369428) (lf 3473729) (lf 3473729))) (node (node (lf 819750800901554310) (lf 113257751363600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315480645) (lf 7084387493895012302902) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 1044946177043005514) (lf 16577880275) (lf 16577880275)) (node (lf 3277173) (lf 127550597431332) (lf 3277173) (lf 3277173)))) (node (node (node (lf 40134926082057) (lf 10939727912) (lf 7453367412465659838520) (lf 40134926082057)) (node (lf 1499191) (lf 131948912214040) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 9298140907827865796680) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754468946140) (lf 8560117987306438590472) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 98966516703378) (lf 1135017070347386952) (lf 9002956971651933814852) (lf 98966516703378)) (node (lf 68723839311925) (lf 9298122869240100470812) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 105012488142856) (lf 1990885) (lf 1990885)) (node (lf 3277083) (lf 828743699323617300) (lf 3277083) (lf 3277083))) (node (node (lf 221199) (lf 119852807553040) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 131949449314344) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 860288695843356722) (lf 1925227) (lf 1925227)) (node (lf 3244369) (lf 127550328487972) (lf 3244369) (lf 3244369))) (node (node (lf 10920940896786378440740) (lf 85764591550488) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1071970524325265550) (lf 9298239977124063477814) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 112434528969722038816768052) (lf 1044956066809110620) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3506557) (lf 828753594928267302) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 13086916624) (lf 7748542329347709157414) (lf 1597573)) (node (lf 92484965266054652776169490) (lf 8053391384) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 981902380672499858) (lf 1135009369001230394) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1112522164304265398) (lf 8559955857719852957704) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1171471) (lf 107214464286772) (lf 972878681830260792) (lf 1171471)) (node (lf 1515577) (lf 1080949679992406044) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1135024762163740756) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 8560181037701221892104) (lf 2056383) (lf 2056383))) (node (node (lf 84628054144109948558278664) (lf 1080981571400237142) (lf 9002956974950468698186) (lf 84628054144109948558278664)) (node (lf 96718788228421268288241696) (lf 100061195714600) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 1098983322371915796) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 7748515297854340235284) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 864791188308672528) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 7084369478396991160372) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194287) (lf 127550328922172) (lf 16175194287) (lf 16175194287)) (node (lf 3359067) (lf 120952453562404) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 131952334995480) (lf 945866977925742634) (lf 4630683653)) (node (lf 31339638579237) (lf 981884780365135896) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 1080969471202066496) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599027) (lf 1098953083654012936) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 927843788759089210) (lf 990902974870536252) (lf 3422724115)) (node (lf 66524279119897) (lf 8855274910680699322396) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 105012488036360) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 9003056017858387312648) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 102258473893904) (lf 1098993765584830546) (lf 14698127515)) (node (lf 5704851525) (lf 981890277923356712) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 127550328922148) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 8560235087493820203028) (lf 3359031) (lf 3359031))) (node (node (lf 10773348921001831055364) (lf 105561169854480) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 963869282075836468) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 1098986074036666436) (lf 1990771) (lf 1990771)) (node (lf 3342697) (lf 1098989367538040868) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208351879) (lf 981874339434151964) (lf 9003001997752602951730) (lf 11208351879)) (node (lf 64325524299813) (lf 963880277192015896) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441748167) (lf 9298086864632337252424) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329235005) (lf 801715504489578504) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46730922074117) (lf 105564055699520) (lf 7969885260326791331908) (lf 46730922074117)) (node (lf 138001260109979) (lf 7896134290838605381660) (lf 138001260109979) (lf 138001260109979)) (node (lf 14765719712) (lf 882780300131205128) (lf 14765719712) (lf 14765719712)) (node (lf 3490065) (lf 7969741118750436147220) (lf 3490065) (lf 3490065))) (node (node (lf 10537361557) (lf 927827290380009488) (lf 10537361557) (lf 10537361557)) (node (lf 127008023060679) (lf 117653516222504) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820840) (lf 105014501408806) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178821) (lf 91263491948580) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707295297670) (lf 131948912214032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 893021) (lf 8043645207327418089526) (lf 893021) (lf 893021)) (node (lf 16309182643) (lf 1098989367538212938) (lf 16309182643) (lf 16309182643)) (node (lf 3375481) (lf 882796790993469478) (lf 3375481) (lf 3375481)))) (node (node (node (lf 109960357789828) (lf 819750800632234030) (lf 8560172056890246201400) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 1080981565829988376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 963883575726997582) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056887) (lf 909801896486076424) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 1080977171206242382) (lf 9002983993249698086980) (lf 1237015)) (node (lf 11658900736126696767540) (lf 9298239962830412316700) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990887) (lf 860278798225293332) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 7748461254658811691028) (lf 3473693) (lf 3473693))) (node (node (lf 778263) (lf 900815587817930768) (lf 778263) (lf 778263)) (node (lf 4899528713) (lf 8855256906177794457646) (lf 4899528713) (lf 4899528713)) (node (lf 7449960491) (lf 97863783407666) (lf 7449960491) (lf 7449960491)) (node (lf 3293523) (lf 1044932977064558628) (lf 3293523) (lf 3293523))) (node (node (lf 10994736881380318601250) (lf 927827290380009496) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7583948817) (lf 7896071256936496496698) (lf 7583948817) (lf 7583948817)) (node (lf 139104664461493) (lf 1098999263142862940) (lf 139104664461493) (lf 139104664461493)) (node (lf 3408255) (lf 8117396146029278461990) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597575) (lf 138549404860432) (lf 8560262118987189125158) (lf 1597575)) (node (lf 100617462112403) (lf 1135002771930857496) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369477) (lf 8043681241621995257920) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 74769609555976) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154239499) (lf 878307492667850806) (lf 1044936275868319800) (lf 3154239499)) (node (lf 66524279136309) (lf 8855220867485170778140) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 131949449314388) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067577) (lf 909801898767892488) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107194376) (lf 1080983770423492698) (lf 8560280153176907939914) (lf 84628054252200188107194376)) (node (lf 17248559289) (lf 100063611633704) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 105015708942372) (lf 16443580645) (lf 16443580645)) (node (lf 3457321) (lf 882786898073387028) (lf 3457321) (lf 3457321))) (node (node (lf 12953329821) (lf 1135007169977434128) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906181) (lf 7379562419573154644020) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911023) (lf 891820484734795844) (lf 16040911023) (lf 16040911023)) (node (lf 3539291) (lf 891820483057057828) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 89620666974236) (lf 7969822200036403380274) (lf 13221568645)) (node (lf 33538661834773) (lf 102260219002904) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 8855401031261475225664) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 747672308961034248) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 963877535123947578) (lf 972892974139195452) (lf 10134659219)) (node (lf 66524279021593) (lf 864776895999770652) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369885) (lf 12818571324) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 828743699055018004) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 5637341200) (lf 9003056061838852423768) (lf 14698111115)) (node (lf 125357748953282) (lf 927851479636181032) (lf 125357748953282) (lf 125357748953282)) (node (lf 15503777959) (lf 105014500868134) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 8560262109091584475156) (lf 3359035) (lf 3359035))) (node (node (lf 30239724216359) (lf 981894675969933328) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212802) (lf 8043744285419708792884) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 1044943978019749958) (lf 7852679219) (lf 7852679219)) (node (lf 3260781) (lf 115455969345572) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13356032135) (lf 95668450738216) (lf 891813885987225656) (lf 13356032135)) (node (lf 134702591025331) (lf 113255335444504) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 109959216529480) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 801715507710803976) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980840616371656237074) (lf 1080971125838446656) (lf 7748542345840383574084) (lf 83418980840616371656237074)) (node (lf 137451705688218) (lf 963856087936303132) (lf 137451705688218) (lf 137451705688218)) (node (lf 843877) (lf 909801897895477256) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 9002758786880050085908) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682645) (lf 1134992876326060048) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489772093634) (lf 138546787287080) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205353373736) (lf 107758515421226) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293509) (lf 972868784883023908) (lf 3293509) (lf 3293509))) (node (node (lf 31338833174537) (lf 117655797940240) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 8043681236124437119030) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306159701) (lf 115461539594322) (lf 66528306159701) (lf 66528306159701)) (node (lf 3506553) (lf 1044926379994726438) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13422895236) (lf 107214061338670) (lf 891813888537444408) (lf 13422895236)) (node (lf 135802102669491) (lf 119854821228568) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426865689) (lf 1135020364117213262) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007727) (lf 1044909887320457224) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 1135020366734786638) (lf 9003056050843736145988) (lf 5838921751)) (node (lf 532543) (lf 95665565057064) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 828743702544842772) (lf 3408159) (lf 3408159))) (node (node (lf 1319063) (lf 1080959575597105168) (lf 1319063) (lf 1319063)) (node (lf 5973286981) (lf 900815588623450158) (lf 5973286981) (lf 5973286981)) (node (lf 137454927306954) (lf 882806688410271800) (lf 137454927306954) (lf 137454927306954)) (node (lf 3424597) (lf 882806686598234148) (lf 3424597) (lf 3424597))) (node (node (lf 25841409253391) (lf 85769960259608) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583899665) (lf 900822185693216826) (lf 7583899665) (lf 7583899665)) (node (lf 134706416615604) (lf 1099005860212703327) (lf 134706416615604) (lf 134706416615604)) (node (lf 3539327) (lf 882796790993616934) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 98966985670672) (lf 1098969576328626214) (lf 286725)) (node (lf 1071961176664227982) (lf 105557411561496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 1080966172667183162) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 6567707497755597504520) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 1135014320159031342) (lf 909828287046959160) (lf 1269899)) (node (lf 135801968418983) (lf 837755296490520604) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376776) (lf 9298140911126400680014) (lf 14564376776) (lf 14564376776)) (node (lf 115457138689183988937637950) (lf 7748515291257270468616) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 119859854393428) (lf 8560262136579375169606) (lf 14429905047)) (node (lf 1564859) (lf 98961684070440) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 972858889748545556) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 945837291111677972) (lf 3178789) (lf 3178789))) (node (node (lf 1564827) (lf 927840484519739408) (lf 1564827) (lf 1564827)) (node (lf 57729259970569) (lf 1080959575597416494) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 107764957872188) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 1044936275599491108) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 102265520603160) (lf 9003056034351061729318) (lf 1597587)) (node (lf 6863008549520194945170) (lf 963869282075574296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 7896134310629814681664) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445145505848) (lf 891787497707962376) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706439) (lf 981891933365026870) (lf 972885277557686332) (lf 13892706439)) (node (lf 66524279136297) (lf 8855247889082935050268) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020317460381850) (lf 9298140915524447191126) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8657969217) (lf 9002956938666584981512) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959644179) (lf 1135039060579942512) (lf 972892975481421906) (lf 3959644179)) (node (lf 614467) (lf 1080966172666970152) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 111057050353700) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 7748542319452104507412) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 1135009369000722448) (lf 319523) (lf 319523)) (node (lf 972888033719779464) (lf 900818887158333492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 70926084186217) (lf 972885278027612228) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260771) (lf 1044942872669356068) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617319431) (lf 878301993364799516) (lf 7969876243231931924530) (lf 2617319431)) (node (lf 33538930286629) (lf 105558753935384) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632852) (lf 9298239982621621616704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298289549712696230074) (lf 8560036922513145774088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 102265521111098) (lf 1098997064119550012) (lf 14161207443)) (node (lf 12416630964) (lf 900805693018800156) (lf 12416630964) (lf 12416630964)) (node (lf 138553297944732) (lf 860268901815189512) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293449) (lf 972858889278357524) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477269) (lf 138546786795536) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768226848834) (lf 1135017065582231592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500754985) (lf 882796792805621798) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375425) (lf 9003001981259928535060) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120685952352403462) (lf 963883575726948368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 761931) (lf 1080962874669400116) (lf 761931) (lf 761931)) (node (lf 16846332147) (lf 945866978798223434) (lf 16846332147) (lf 16846332147)) (node (lf 3539313) (lf 1044956066809085988) (lf 3539313) (lf 3539313)))) (node (node (node (lf 22541666230281) (lf 131948911853603) (lf 1044936275599523896) (lf 22541666230281)) (node (lf 1098979476296319124) (lf 1135020364117164056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108004270018969750) (lf 9298122893429356281928) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224719069) (lf 7748461248061741924360) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99516339626117) (lf 981894680869027912) (lf 8117513256112264724548) (lf 99516339626117)) (node (lf 68723570860085) (lf 8043744272225569259548) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 990866691188293640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 8560090972305744085012) (lf 3424537) (lf 3424537))) (node (node (lf 270359) (lf 109955994943504) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 1080983764853276712) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 127556167467050) (lf 128108541542600) (lf 128108541542600)) (node (lf 3260743) (lf 101158828195876) (lf 3260743) (lf 3260743))) (node (node (lf 57727112224777) (lf 131949449314320) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813011087502) (lf 8043744286519220420662) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727329169461) (lf 1044953867785855064) (lf 68727329169461) (lf 68727329169461)) (node (lf 3391869) (lf 8117369124431514189862) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 107215269134352) (lf 8560172046994641551398) (lf 1138821)) (node (lf 16107700398) (lf 117653515862040) (lf 16107700398) (lf 16107700398)) (node (lf 133605361377491) (lf 981886981401952314) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 7453151213295266594824) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286283) (lf 981891933230809140) (lf 9002956965054864048184) (lf 1286283)) (node (lf 9076653869361651925142) (lf 85767544438812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 981902372551442516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 882780301003620360) (lf 2105535) (lf 2105535))) (node (node (lf 48929945329673) (lf 138551552344148) (lf 8117513259410799607882) (lf 48929945329673)) (node (lf 70922862567481) (lf 1135006070465789992) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258149) (lf 105013293449236) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 81371108704276) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 1080962874132037648) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 1080959576134516782) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194347) (lf 118753631862844) (lf 16175194347) (lf 16175194347)) (node (lf 3277145) (lf 111055640952868) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483101701) (lf 13086916632) (lf 909834881834975274) (lf 2483101701)) (node (lf 8929061901273685835922) (lf 864791188308672536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 9298086860234290741312) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615707) (lf 990866690986508296) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 1135014320695902262) (lf 1098986069003108412) (lf 1204243)) (node (lf 66524816023605) (lf 7379535384781250838556) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 1080983765390327898) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105585) (lf 8560280116893024223240) (lf 2105585) (lf 2105585))) (node (node (lf 10537361555) (lf 95660598820880) (lf 9003002015344788996178) (lf 10537361555)) (node (lf 1663171) (lf 927847081589604392) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 120959097602084) (lf 16577798375) (lf 16577798375)) (node (lf 3277107) (lf 9002920916466635718676) (lf 3277107) (lf 3277107))) (node (node (lf 1466531) (lf 963875879145439248) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 927840484922605620) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 1044942872669577284) (lf 16175194345) (lf 16175194345)) (node (lf 3211625) (lf 990902974870536228) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134560903) (lf 89620667334684) (lf 9002920932959310135346) (lf 10134560903)) (node (lf 64325255864357) (lf 105561169854488) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 8043708267617806041160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926889492541) (lf 882780298319052808) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1220629) (lf 927847087293972544) (lf 127550597431356) (lf 1220629)) (node (lf 33539064487979) (lf 900805695434719260) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248788697) (lf 105012487602184) (lf 17248788697) (lf 17248788697)) (node (lf 3408145) (lf 1098959680723779604) (lf 3408145) (lf 3408145))) (node (node (lf 10478164998020239958042) (lf 837755296490422288) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 118211393167559) (lf 1080977167783411752) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 990896932522786854) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506497) (lf 91262283989028) (lf 3506497) (lf 3506497))) (node (node (lf 1035927981531652258) (lf 1135020364117164048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628107) (lf 837769591886659638) (lf 7315628107) (lf 7315628107)) (node (lf 16577880243) (lf 1044946171204460618) (lf 16577880243) (lf 16577880243)) (node (lf 3309941) (lf 1099005860212703268) (lf 3309941) (lf 3309941)))) (node (node (node (lf 79791760605864921497911300) (lf 138549404860456) (lf 7748515317645549535288) (lf 79791760605864921497911300)) (node (lf 31339772796967) (lf 8053751832) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 1080973869785677896) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105000128732) (lf 828737105475076104) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 98966046916740) (lf 113262784577614) (lf 8117540277710028996676) (lf 98966046916740)) (node (lf 68723839311901) (lf 8855419025868775440412) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 74774039224328) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 7231952420594004721684) (lf 3375389) (lf 3375389))) (node (node (lf 516123) (lf 131948911853584) (lf 516123) (lf 516123)) (node (lf 40136939708425) (lf 1135039055815114792) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795)) (node (lf 3162451) (lf 828760191729549348) (lf 3162451) (lf 3162451))) (node (node (lf 10920940896786378440712) (lf 837755296490422296) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 647241) (lf 7379562422871689527354) (lf 647241) (lf 647241)) (node (lf 112434676543674628493180980) (lf 120959097733212) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3539325) (lf 7231952430489609371686) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 131952334995472) (lf 909818391442309158) (lf 1138823)) (node (lf 92487031301390908245950482) (lf 138546786926616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 7600959383852160712768) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077785) (lf 666607518889443336) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973575) (lf 837769597188259894) (lf 9002983986652628320312) (lf 1140973575)) (node (lf 35737953558581) (lf 85769960357916) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139091) (lf 1080983764853276756) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 7969903241739952013320) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107210772) (lf 117660831383638) (lf 8117540281008563880010) (lf 84628054252200188107210772)) (node (lf 11806492703664705601568) (lf 963870381587218472) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 1098959680724262932) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 7969876226739257507860) (lf 3326247) (lf 3326247))) (node (node (lf 2214797329) (lf 900819985864507408) (lf 2214797329) (lf 2214797329)) (node (lf 128107668906183) (lf 819754096281436212) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943823) (lf 12818677820) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 127550328635428) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 10939727896) (lf 115455969345578) (lf 4630814725)) (node (lf 31339638579221) (lf 100063611633688) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 105561170018368) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599019) (lf 747672307753074696) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 927848738104918074) (lf 1044946171204288572) (lf 5570207763)) (node (lf 35737953443865) (lf 837755300651417628) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369941) (lf 105013293342740) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 1098953083654602760) (lf 3219847) (lf 3219847))) (node (node (lf 12550627475) (lf 105557411430416) (lf 990910672525819992) (lf 12550627475)) (node (lf 6778691653) (lf 1080969471201902632) (lf 6778691653) (lf 6778691653)) (node (lf 16040911015) (lf 12818677796) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 945837292856688660) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414891845003001860) (lf 1135012667535654928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416439435) (lf 981883680853753908) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986913395) (lf 1098986069003329604) (lf 7986913395) (lf 7986913395)) (node (lf 3178861) (lf 972892974139195428) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355835527) (lf 1080971123422527516) (lf 9003056040948131495986) (lf 13355835527)) (node (lf 64325524299797) (lf 981894675969933336) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415315) (lf 963880277192114248) (lf 135804250415315) (lf 135804250415315)) (node (lf 68726792364093) (lf 7231925392399170682888) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 46732801155093) (lf 963875884313002048) (lf 8560181070686570725444) (lf 46732801155093)) (node (lf 104466155454618) (lf 8043708243428550230044) (lf 104466155454618) (lf 104466155454618)) (node (lf 140752254075040) (lf 891817738707189768) (lf 140752254075040) (lf 140752254075040)) (node (lf 3522833) (lf 8117315071340380995604) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230805) (lf 85767544340496) (lf 121506572230805) (lf 121506572230805)) (node (lf 118210990497927) (lf 119852807913512) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807456308923179341512744) (lf 91266713640998) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195205) (lf 882796790993436708) (lf 3195205) (lf 3195205))) (node (node (lf 31338833174565) (lf 8053751824) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315628101) (lf 864791192066850870) (lf 7315628101) (lf 7315628101)) (node (lf 9224480056519836713138) (lf 972892974609006674) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408249) (lf 909818389160345638) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109960357789828) (lf 837765199141748782) (lf 882806689282687032) (lf 109960357789828)) (node (lf 93696104730989123407757334) (lf 117655797940248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 981897974504915022) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056879) (lf 945830694041911304) (lf 1056879) (lf 1056879))) (node (node (lf 1677910023) (lf 1080977173353726030) (lf 8560280149878373056580) (lf 1677910023)) (node (lf 11658900734477227950108) (lf 1134992876326813724) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892547) (lf 105013292908564) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 7969822183543728963604) (lf 3490077) (lf 3490077))) (node (node (lf 778255) (lf 927837185984806928) (lf 778255) (lf 778255)) (node (lf 57730333745223) (lf 9297978763947629002798) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 1098983324385181746) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 97863783039012) (lf 3342675) (lf 3342675))) (node (node (lf 10994736874783047434250) (lf 85767544340504) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 925769) (lf 8855301948771138011194) (lf 925769) (lf 925769)) (node (lf 138554908754148) (lf 127556167499880) (lf 138554908754148) (lf 138554908754148)) (node (lf 3441023) (lf 8560118003799113007142) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204363) (lf 95668450738200) (lf 9002983976757023670310) (lf 1204363)) (node (lf 133602945179827) (lf 819754091852234776) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610195) (lf 8855337980866691924032) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950943320) (lf 801715503818375176) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301985295) (lf 927848737836482614) (lf 9003056044246666379320) (lf 5301985295)) (node (lf 35737953558569) (lf 7379508363183486566428) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020867820241098) (lf 1135039055815114836) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658067569) (lf 9002920909869565952008) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 1135026963804553306) (lf 990902975944425546) (lf 1269787)) (node (lf 1153027620231119008) (lf 1135007169977434152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 107764957872164) (lf 15638241477) (lf 15638241477)) (node (lf 3522857) (lf 9002893894868871446548) (lf 3522857) (lf 3522857))) (node (node (lf 1319069) (lf 864793387331960848) (lf 1319069) (lf 1319069)) (node (lf 119310502109321) (lf 7600923348458071916596) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040714415) (lf 909834883244310596) (lf 16040714415) (lf 16040714415)) (node (lf 3318163) (lf 909834881834975268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 783715955829489692) (lf 8560118010396182773810) (lf 1220741)) (node (lf 64325524299827) (lf 102262634922008) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 963875881427320896) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 7231871349203642138632) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 981886984287633466) (lf 1044950569250865212) (lf 10403094675)) (node (lf 106115288719541) (lf 7896071240443822080028) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353243) (lf 107764958093380) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 81367887282196) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 117653515730960) (lf 1098997064119713880) (lf 14698373275)) (node (lf 109964384813188) (lf 109956800512040) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870068535266164902) (lf 860285396503117862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244349) (lf 972858890620960788) (lf 3244349) (lf 3244349))) (node (node (lf 30239724199943) (lf 1080973869248479248) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 8855401024664405458996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986896947) (lf 1044943972181205062) (lf 7986896947) (lf 7986896947)) (node (lf 3285391) (lf 1098993765584617508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 107214463729704) (lf 909828284765143096) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 963883575726948376) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 1135017065582329928) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 9002812823478508863496) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 83418980840614172431630340) (lf 107215269593152) (lf 7969903274725300846660) (lf 83418980840614172431630340)) (node (lf 35738222026805) (lf 981870486714220572) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 945860934235734024) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 81367887331348) (lf 3293461) (lf 3293461))) (node (node (lf 14832378013) (lf 95660598951952) (lf 14832378013) (lf 14832378013)) (node (lf 7896134315035445444742) (lf 981902372551442472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 111063492804650) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 990883183660941348) (lf 3342661) (lf 3342661))) (node (node (lf 57728185999399) (lf 1135024762163740688) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 8855337975369133785142) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329415253) (lf 115455969452114) (lf 68727329415253) (lf 68727329415253)) (node (lf 3539321) (lf 91266713206822) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2885902347) (lf 981880387217866798) (lf 9002902921859335503928) (lf 2885902347)) (node (lf 101717107859607) (lf 131949449314328) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426767385) (lf 8043744299713359953998) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007711) (lf 74774038937608) (lf 1007711) (lf 1007711))) (node (node (lf 12282159251) (lf 1135020368882270286) (lf 1098986069003436100) (lf 12282159251)) (node (lf 516155) (lf 819754091852234792) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 909832138022010900) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 9002839851673342902292) (lf 3440927) (lf 3440927))) (node (node (lf 1319055) (lf 95665565057040) (lf 1319055) (lf 1319055)) (node (lf 7047028805) (lf 8855337970971087274030) (lf 7047028805) (lf 7047028805)) (node (lf 7584194667) (lf 1044940129259290680) (lf 7584194667) (lf 7584194667)) (node (lf 3490133) (lf 891813885987192868) (lf 3490133) (lf 3490133))) (node (node (lf 61026049810471) (lf 1134992876326060056) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271052682723344) (lf 8855337977568157040698) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 138554908639412) (lf 134153237332076) (lf 138554908639412) (lf 138554908639412)) (node (lf 10938941456) (lf 909818389160493094) (lf 10938941456) (lf 10938941456)))))))
set_option maxRecDepth 524288 in
private def p27984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30265718c0905c230da8f4c3310186105a8f3c63b05b547968f28ec508463b228f2c43d08563ee2840c6a92101478e1988416a3c31ecc363c79f0d8d01e601d8078a3bf436c1ed90e2a3bb06b429981cea3b7026410042dd860e0b722cec3070c760b722ccc59d0b321412883c6af09b52e5e5cb90f106f643525cbc38706de441a14bc29723b647745ca82bb172d477615082a91749476e14b8a2b143e0a8c51051d9835202040fc475d8f3e1d728c7c0b7006609642169197231e037a36fc79f0dbd475e2d885af0d351b863af87450dc13ac6758843f084e3a9a758cea3085a3ac28eac4f309ea191a8e9c4eb09da191a8adc53d22b5474634a86930d22072c1498189040d0c7e18286b103420c7a8e7c6b109b14736356866ca3971a8418a4671811e19c402a8028a38f1ac48e351c9821e10e406f472b8fc21caa8e3c1a109b547168e281e303ba3d5a8e2cfef03b23df28e1d1c30a32145487f51c39f5214447d54275860209d28e0c32d00ae02a41b241d1835a017410281d0a37f09e48ad51bd81120efa8ddc13502620efa393c7f30e4d1bc63f486f0a123181c84851b58c6e18d428251ad835a07428d3c0890781456e0d6915aa34b0c1418f519f8a3a15928c9c58b037a08028a5c0a92295425e04483c2a1230c040de858b040205cc13b5089860e190c840c58f0d3541ee18386450d3540f62ea80cd045540b628781b68f7714ac025834c8f5f0764362d14d0d6f01bc193c7090fc61b120dac1b52126147c0dcd07107a642520dac1b51cd21adc0dc832721011b0e0d287070eaa1eb40db833b0bca156235dc63b0d351ade0178f828373022427784eb03720ca48449095078612541ea9090837306d47348507037241c47c1909503ce01048a687110d861ddc2d481b51cd20e3427784eb01120f0c24491a7212e141c27887090e161adc35d87af0f76155c2ae84e109c6149c294907b1fe6017401480af07aa424424a908908161b062f085848d6b1e0c3f986e2837306e41e890908373469c84b81b9011206d473483870d821d5435a876f0e42464c77b8773807e05840494721811213bc27583c28373110421d84291dee424484480c303711b0628384ef09d60cec21d8429234a0f0a35ec1e722990c9e1e49094836b06d484a41b989de13b4214919e836b0f240da8089210106d68d390970a0e13c427784eb235a3e0c0d291b50d8241c401e9095005246ec77b8033207a06e47f98529036a1c1c38686b50d7a1e8c3b983270ade139a0dcd1a7212e46b427884ef1f0646d43609071007a00a481e91bb1dee00cc84a81a50a0e13ac27481d1205a07ec2b881b90e0e1c3435a86bd0e4207dc04087738ee6420281ec5bb0b7a4224066903c8ee71dcc1e141b3834a06ca8ddd1ad235146d627884ef04b2090c77b903d0076030401446c1807246ec38786c10eba3e0c01b8323235a469c84b850709e213bc01491b51dee11041bf833aa36b02bc38786c10eba1c1c35a876f0646469c84b85070182030c81e90890b7a10a4204833b089646d28ddcf83006e069428381b8a37306948dbc255037146d627784e906ce0db41b1907aa35b418c0288ff3034e469c84b85071f06076c12a9095235a06ca3acc75923671f4c3dd41b5834e141c7c181db036946b6029907b00a23fcc0ed850706e646b28d8c255235f194c2f751ad8e121adc3d7805320f6149c8d5c5a90aad469e8d39094a35300ec03951a78a420f4c83847738ee610fc21691a5a122125484447738ee61f348c985ef0ca242428d1c613020e0a3a8d0c1a50371467e8448495083101de00b800f00ed46760b080eaa33714042768342a33310b405b80e0a32f146412c81b8a32b184c0838464a327122424a9089065216ec05b840aa32303848c7c70d0dbb1efc36e518d81f618148c5c11b0c4e462637487a10fb9461e1d1807a81e70c0407c860704ee189c39a87f30fa903b631c84a280fb03cc00880ec80f701f4006807aa30b14cc13f805903a503a68bf80e8a3070cac1ce8340a303190c16c517d8a0a16842e3869a800f001c002917ca2ff02fc05e818ca2eb1cac3f087c88e2745d4389514b8b3e0fa219fc32b067d19c60aa815b011e063405e914a8cdf19bc3448670a29706b4049802902aa056c8a55159835e097c8ac517d8b7a085a38bc6c30e2d1da63cf8768a2f70cac1a147618d6a1d828bcc0c101dd45de00380010a52070a8bac7e10f59459e1959166a2e71f843905171800e000c2b881f6a05f15c42b7902ea2df1af43b9516d8a4e0d2a8b5c6b70f5d1cbe35e872e8ec71adc3b1516986560d028b3c521068503c606080f0a2cb1a8c311472d8fc21c4a391c72d0fa61c8a8b1c5290ab11b4e3e286d2a2c304040828028a2bf040c07f8028a2bb04d4251515b80ba074a18bc2fd062d17fe12d80c1045517ee2ff84ed0bf50a5e14b915b056a0a74517515b852e2f5c14d8a4e852f0abc14b82ad146d456606085cb0455455e09881350785455621d8423211d453e1b6838707063a4a8a6c1a5036908960d684f5044a075211cd14f229a08e47cd82352089454e347868905b9453e8a7824b0466091c7bc51518d1e1a2409982da847308e41278f70a29b45348a7d14f047e09547b7514f9f1608ec820514d9ef640ec121906aa29701640c6514980820d0a8a3c03f01e1) (q (ReplayFast.packedGroup 6 0xb4a93cc18d050a081a93bc1330b3949d629085fca4e71a2c348866ca4e3182c34d45cf8b9e1a6a937c55924db45ac384526b80a601d2934c639097e19b291ac2ef2469499e34b8206a4cb1a4c16e42d38c620b4a931c6af09b149862909168a4bf1a8492ec31724b7197c92cc7bf0e91495e020833ea4ab1c443af52538c660ec42485251a372046a927d15f0521493632284a6a49703f422852498de2053a923c03f0125491637986e7022d1fbe37c87eea48704ac24852418a6648f291fc3510a0948f602891aca47716542d952398a6646b291bc0fb023548d63508316a05b2e945e586a11552065418b874f0dee1b5425e8b0d14562644033902d015948ce3728114a463049425a922f8c5e1242916c7450fd948ae0b98112a453034c0a65227869e0fac34b8466a44b1a9c18b520d80ce28aa901c4c109b1476e36a874ea39313148e451cb8a3a159a3e3c7510f8d1b9637886e4a393067c26c51b98dd21d3a8d8c403091d465e2c682008eb745bc3ad518f8c5e123a8c6c19f09b545b6026804f0319002e00586fea12305e43d350818b260faa816c16d029d2f5e2c985b28ffb0d3c23347fb819a175411647f98f7e198a338c03f0ce11b0e28b86c28fef0a9c84847af805e1eba3fac47723191fce7989202891b132424647f1805a4722079c2a901e51fa628c91b08fcf132490647e38c6e42021a1c32f06851f8618191da8fb728bc5eb47d385fa472a3e2c1a5231d1e86192916c8f3f00cc8cb479b8a3246e23a9c1a5205908560d58214836306940d8431985fa0c620fac1a903e907e60d481f883ef06a40fb4347864a0d1a1a6c325069909de1808276838b069c0e241c3834e070a0e3c1a7038d08061818200836f06940db41f3835207ca10cc1ab04310c5617e831486270bf4189431185fa0c42204c32908110d26192834886970c941a5440586521012206c3290819101e194840689231324248448b8992122a376c7530dd91d463a987508e771d4c39d471f8ea61c7a375c7530dd51b5e3a986d682f31e840bc477f8f421dfa37bc7a10ded1d163d0879a8dab1e8436a46e98f421ba23a1c7450e851c463a287108d931d1436447338e8a1cca005c79f00151e463cf87908eeb1e7c3ba40838f8a020a394c7c50e511c763e2871c8efb1f6c3be47878fb61e1a3dfc7e90fcd1e5e3f487968ef71fa43bd47a38fe61e8a35fc7f30d7d1e563f987948f071fcc3c1473d8fe61cf239ac7f30e6904b63df812c8f9b1efc3e6478f8f7e1e3a3a0c7bf0e811db63e9876c8e7f1f4c39f478d8fc61e32381c7e10e051ace3f086b28edf1f843b746878ff21a1a3d5c7fd0d0d1ea63fa86868f4f1fec34347a58fee1a1a3d1c7f10d0d139e3d384e68e0b1e9427347038f46139a380c7ab09cd1bfe3d484e682f31c0c0bc46fb8e0205e2376c70502f11b2e37f81788d7f1bec0bc412d8dda04b2041c6cb0105002e35f800a8d731ae400546b38d66002a8dbc1a50a2246da911c04322f50b4617f82d085a70bfc16944938992124a247c4c9091d113e265844e88a7132c229445189961142205c3290815482e183920a86830cac1a05149865645228f3c30723cd47ce19891f2a37f14f48df51d98aee47628ddc32f237546f619791bca12f0cbc84b51a7865e469a3ddc3250f75466e020919aa307147c8c15181860e4602103c30b040d48861979148867b0cac19e43bf865e0efa1dec32f077917fe0d785fe851b0c24146429186120a42149c3090525104e198841285b30c1c16c42d7860e0b5a0e9c1ad03a5073e0d681ce83ab06b40ea4227835e089a115c1af0455106e198841a882b0cc420a41cd835a07321b1c32d06c50a2e184828a851f0c24147422f835e08ba114c1af045108b60d7822c86cb0cb41b24361865a0d821aec32d06b90d7e196835e87830cbc1e043c3865e0f0a20cc3310831455e1979156a4330cb490c503d835e40f28d1c309234546160d69184a43f010c8b3521d8a3a17e2373c7db0dcd407e7be84411f15074629e81d08dfb1bf40bc4ed59daa3b7480f843720251b86370833a8e371f6c38d47898f421e2239bc7db0e6d406e05a91f49da73b4c80d521b8dbe1f3a90cc05d0a7a0d9290bc1af0c7618d411740a1814a0284014433b86460cea8a9c13b22a53cc6798841f087210d478a4f319e6210b42148f169e633cc422090e4882f0cc420b4ed5a42e40342208ed4a42f10e421a8ed09da7485c76984412015485e21684291da148568da91ff0ac9484e0ca82e102460532908c42d21cd483e220842d21d11be63a986f8a41b04ac3198403091d482e31d82d8a3cb47947d08ec1084e3e921a0c03d06812c4629985668b1f16442c785048fb31f6c3ec4a2f945e2c4450382a314052c4615d82a9162128be15e82a7057228ba904cc35187a100c62152078a661592902c0512351480e78f90f5084243b2900cf4721f210ac89751f5864600d406f86e10675105e2ea841697af2f5c8fa51ff8d5219a28fec60f06aa119a80dcedd203610ac80951fb9e22430c21590ae882f033420b51f996b629bc03389d6a3ef296c03389c0891b0494201848c85b70c1c16d4bd797ae0adc1508b1c97af2ce41528bd6a3eb28dc50a829f149d47ce0618418a3e300ec07591ef803201ca8f6c53b0a6e1a6a10bc1ab042d47ae210842b1d11) (ReplayFast.packedGroup 6 0x1160228571199d01161e68cdb008a170c66f4cdba59a336a66fc309061607340e792cd002e13cc66f83c3092a0f5c6724045879a0c8c68d81ab0e0a1d8c6a08309061607340e792cd008a005c2798cd719b60f041b683d90f41346e6a083090616149429381d500a2335a667d2cd199d01be0d58d4106120c2c03781e7039a073c68f8d231a6e011400b84f309ea149419183871a3615c41e68d2507820f643d087630e0a170c6978d2880df35040378d9b07a63702037c06f25df347c1e98d369a5f0c2418583d71a5e125404484190786006427981d480df149c1bd8049005e4534383870f0e121d84363916b0f4201bc1fa8556a4df1c448a64d4383620c241858d4309d2073a8c1c02f04861d4a5d2cba50ab1356693685569aab15c43814d5186120c143ed4cf3805e00b46794d439a8606c23f8c0b5048a352490d87f09a93142c1228d489a9f45bc3b34d4d8a1e49bc3a94327864e45326a5c933054624da6a4c5bd25ed35163ba870e9a870c24185917b001a07326a0c309061614f402e81d499eb0c2418591dc836306c46a783d51aa90d061ca8340999b01d45e6c017012506c697a81b119ea1a640c5868f0086487c9118bcd1ab213ac19f8d551aa216cc2d483c91a92469c84b83eb092a0e446a58d4d083e185c64e4bcd8a3e488a1a3c527068d06c60d88bcd1ab233346aa84eb087e353c2168d4b0792352468cc495212d33360d88bcd1ab211049784b9588aa0a96029836283634bbc0d8870d0f9a2e541188d1900661c3c36f80e1199a0a946ac8bcd9aaa28bc97942a5854a2e541188bcd0bde0bbc6a14c0b85c20bbc6054ccd9a3200cc9778b95046206c438786df01be141c28d850f1a8a35448c1833d199a0e740878d4c836334640198b9504624684283851b0a1e35146a89183199a34645ca823106120c140d881e30592350297cc03d22f54bde30b84390bd928be2909148854b4bac18483051a8228bc68c82a51aa235040f2830516710a961528d590a3a452497acd5525e70f4c6a252f1a292351269fc5c90bed2f362de8bcd1a7d4bbe05b80b51a964ba469f42a5a5d60a92976c51f06794bae184830505914ba6183830925cf03342ea822ea3070e841a042a5972a176415280cf04d534f628f8bfb873a0cf25ecc51f22912f3618383090b6a16ec11780cd1a950a961528cf48d2b010c8c142a5854a34fc1838309018208bc27684f51a322e5412f8d590a32096c6a18d550d2a194c5e6870b236616142d18564979b34646ac8519172a08c45ec81b28d2b15c469e42a59a862e541838309060a34f41678bcd16421a541308d41054a28ea34acd551a861a54183868f060a3564334865317f54b968d985848007000c00281f90e4608625eccd431a82356434a868f06120c146aa86690ca62f641528a50a5c7172c11452e182c2451a96fc37b0a4e4b56024834ca5a711541cb853106c54b4629092cf873e0d025cac30706120c1496a8d1925a634fc114903d251e4b3c2e58d4b19ea2e5457f8d590f8a0adc96852dd8f9a1c32969cd1906120c1496992d51a860c241838b93059e34f296cc3a125b14b56184830505824b5296dc5bd0bd94b5e3e8871123414b5696a830525ae350296cc51f06814b5e96b829f054a288296bca0105422c0a96ad2cf1a7e0c241828d1925a708d4968c2c11a814b3e183830904524a3c2e58cf51ab2096468c52cd86120c2c02881cca57311dc95c52cb85fe18c43d15255a4aa45322e7c5d30b9d4b26318865e836300cc0d852c78326053a962c52106794b0e0c184a6a47f0ed491f52c180e20c9c0db52bf827e191425151dba3b60c62168c1230c620b428e7c1a1239d4af63088292a577067c26b52b981f6181422752b78422176413452b5855203e43038276a5674acc84e861b22894ace30b861d21414ac608384688197181431140c78196031c0c652af83320bb435082ad06294ab6350862f09624972955c30702660632944c0a70b264a22954c13305b94a9e2cf80a907d5483607e920ca54b010c077456b8c66490a2b4c56909d215aa951c6cb0dce044a950c04703894a7e034811aa53b03440c8814ca53718bc32f5245a48a054a94cc6910c1a184c8f484a2a52f03fc145528f8182089a3d5c10708cd1cee39d87aaa4a30cc419784a0a41b182413a4bcb845a0a3a5e3c6890d1a12940c283e897831b9c3654bad8fde19725d2d16b0e091d5e8b58756961b067c93149918b260d3c1f5489391262642515c34507cd224e44983fb07f22f1c5d6819f220e12145158bc101f6065c235889323922f2c1068b0d174a483415b86a124a20c62321c64305b945b601d916d005148568638f090882429a816d16d00e52ece01e833e95531b9c3a58318912b04fc16e489393222aa444983fb07f20fcc5e38bad17661aa426c84d30b2605fc1f583970b65224e5548991112a224c1fd83f907e62f1c5d68bb30d5e12fc2c985b30abe158490a91b50bfa13ec2e290970d36062c1f44aa9a51e2e945548bcb05de40b294ace7f252740140ec8f98a5230644069811d0dcb1b940a5528f93220fec1068bc6a51b04fc16d528b89d613ec2fe528986a60faa943c48508254a1628e85fca507034c0a55281862e49fe0a7927d8dee1d3a93dd2550675472635591c885a7048c1694131825e04c401442d385d2))) (q (q (ReplayFast.packedGroup 6 0x84a138c10f0f89084e6a2879e83ff17d433441fd8c264ac20f9c13b05ad036e05d823b0432036c8d041c180660b3c05a81f90e4a45cc39787070432137c8d041bf8a3600dc8d0412d862a2dcc31140db8e561c1a05cc1952501020e05d85c3081501be0378d8707a6365a037d2ef00de020c05c806f1ade08ec022830706120c2c5808d5a817333ec0198d6f047632fc1318db10a2a4684383870f0e1a1c2c8b9872b0dbe46cc6ad8741052a02d402282fb059e15c40968219042a07d40fc864f0c9a16fc13881bd03fe07f403f87a701b605e40c880b8828f043c038412d816a011417d82cf0ae207d40fc821905ea0bdc10a858503fe07f403f85bf0b821a9c0a382712121020e5c9826304d2337c01b851b0462468438591b30e1a1d04383872b22e61c4404181bf19ee0b3c09681f503e613940d8c009043104b616783231a1e15c409681f900120852096c045038209cc13881fd03fe0b3c65b81a705f615c40fc870100fe1704096858505ea0bdc3538195212104b602281bd059e04b417986a1008a0704139827103fa07fc16791d919fe32dc0d3830705f615c432b864d03f21c0468487a700fe170c3a281791a06124c0cd8495134504b61838305036102e6167874105e6066435083190e9e1d1c0bc87a3017201fc317812c837f00dc28d823123421c343a087070e5645cc02280b5085610f40df82cf042a476410c84e50b6a07d40fc81fd00fe0f4c10940db84620c1c18281b101b5084e1d982130bed0ece2758def1ba234646ee4213852a08c432482f7028e33146c041bf87a635a2041c2310a3600dc5cd8b79234202d41188323008a069c17d830906160c14383870f0dbe03840a38145164a0b845e98b7b04e2084c0e081bf0e061acc1d9809d010632e437d4b25808a0c1c184830b16492de6022830706120c2c5bc4b9b808a0c1c184830b19ee2de61678b25979e2de40de8b2497270c1c5c98d5f19f208ec5cd82cf19ed357e1838181030e0c141298b9b17420b841718aa1177613140b14b9399be2e4c67b842b088210f46af83cd1ad1357e6b58d631aca357c2e48d1909d617f25c9c23b008a0c1c184830b16012dce3a887de96030b3c5b98b93037a2c026d4c7cd0f79369610c87330e0136863528d9b8c461f7c3a883189b03011417d8271037a05e43a78307060a2c845948d7b8d4a0c626bcc4eb09f617da6a8c2e917e501be03792ee83871cb40e1406f80de146c28a8db099a713d42768566999b00e466646c38022007c049455586ce01ea0d8c2ef164101be6a8806f25d60f4c6c0406f836215541088dad19f61b0c118825900dd1b0e6d88d8700664ba46d08211060e0c248d0870f0e1a1b7c3e6857f00de36d42e5825d045e35ec008801f00321b0c0a180928d8702dc07080db084204346d28cd3074601d22bfc42d0b7646ba0d8c55525d20114183830922b2366c060928f0b6a08c412d81b11b4235ec0eb81b30e1a1f346c3803f1b6a36c43f48425233a36a20d8c309060e4a3c118803725ae0c24183928f04b608c46cd84ed09ea03048ac92e904221b0c0d88309060a15fc3ed8d788aff16d401b879b0fd21c3c3ae833b06ce13b427a85671bed06c601b80451bf606c40eb81b70e1e1d742bf833a9a3f00fc8ce46c3807e1b0c01f8429087646746ec46c39bc2108c8ce8df28aff0d9c2b34555808a069c183830903b614a42aa8323006e1b0c8ac8d9b01824a3c2da82310ea61c1c38787090e061d748b5803f008a14a41bf833b0aae15fc07581611a3d346e30c85ec8d87155402281db25d20c1c1848dff1a061b0c2148d150b9608a4118837f07a6346a361c037008a076c18383090d8634542e5822904624bca361d2e91a0600dc19180450a52076c0d385bb19ee0dfc36187030ae2343a979c7530e1e1d749794dff8aaa37fc01b804503b61d4c97492f507a6377297ac70f0eba10ac979c37f067537fe2aa8037008a14a40ed8307061208c412c82290b6a172c6b5914d064601140d387070e0615c46ff455584220c1c184855504624a3c037825919f515569748da10652011429481db034e0c1c1848555251e08a467d85b500661d4c6ad87070e0615c46d84555808a076c0d9830b060a1c3438487cd22d64bcc66985550b46083a2aacdb1008a14a40ed83070612155c2aa836725ea36d42e5822f25fb006497dc03900e94bce6d8804503b614a41c692f2a5eb4ba46d086190b7635ec12d8d8725ea33ea97bc30b060a083a97ac42d0fd14bce384916b235536160248d84a5e3149c2d483730aad36161ed834a9acf15c46b34003859e000a6b6c5270aad331e0198cf3198d33d62e491e283630c246c291591ad901160d88cf500894b8e12781b69a871da437f4d1f9bfe10ec6f740459a860114971850f0a1a347a971cdad0a3634ca022cd43008a06c2966c7110365366e18383091ae703041174d4181f6032c697d189022d34a624a84129a4749ec0db4ce5860e0c241858d29039901161838309061601146728d231a53006411784f5039d348e184830b0399346e69b8ddd1a1e00dc3a9842b24f533966b78cdf87a635ca66dc229044e13d4667c01903a901be18383091b6a4b8c6b74045808a36b46fb806f079a3732037cd410d32062c184830b039e13cc1f591a6808b01bc02292cd19a5011602292cd19d9) (ReplayFast.packedGroup 6 0x3ec6b253ab8d4a1a9c6374c0f824a048c60753a98af20f029d3c087010a06329d2c05706c14e8e0c1828ea74315e48d3539f803e03aa9cecc2507de30629cdc2a927254e1e15d9386a7134e24371538788fa4e1a9ccc331257e24829cbc7890e9d491606984b924894db607d860508fa0ad49b64d2f9a5e189a9c9c69d27254e5623e936ca727064423e80d30bc24e129c8c0d3160d4e3e2fd913ea60b088c982489d8be6175a416c82d055222729c6c1bd1c8d4e2e0ca82ef0fa62dcc9b75389824a1afa98fc0d105d64c7a3d4c4cd246a18cc3d4531f83224c7c18a538781a6066417784bb0fa64c7e3a5874f0dce1bdc98f538581f2181c9a95383855a224a946c22325194e06147828d020646b298ed31d0d954d6e25d935a9ac706ac6b1537f81a64d4a9bec21b05b54dee0d681af05194c7e98f8116a6f311f495c84470ef61e123d4c7970f514dde2968564a6eb14b42b15373805e1adc35e51af8b3646ba9b8c22305b54dbe34e85e10c453cde79b841d1e3946268c492549acb06646b2536d81ae17949a94d6581a20bac6b2527fa4fe0c529b5c03f01d54da6198832d08c14d9e10f828ea6cb095c7e24675821e3ae2314d16108cd189631486750c494d8e171863126c3178432e535f8bca178c5ae533988ce4ce4230535d81ae2a3a9adc65d0fdf1fbc0a653598bce224a63dc3ef18f54d5e2f185e1160d1fe634e92af05da178c3fc4dff816e37fa39dc64b0e7505460698150a6ab4cd431153539a5e188a9a8c01f003202aa9a7c485220d4d3610d91a2a697041c149534981fa113a9a2d349268a2a9a9a4c0d101a62ee29a3c0d30bc235029a2c0d715c14d0e10d8268a683100c227533fa67a31bc23d8c9ca67b11fc23e8c5a8d6b1ad408d533b81f20aa49979308a673040420c533783060a4a974c0f925d111463028450a66b1efc3eb533381f2045a8a7c4bf09492e5e5cb914e81e7152c23f80f28b430d3c2d04bc19782045a3fcc7f90e914cc630380f923154cbe8c4811a8caf195c329909aa65b04fc09b8418a65700bc35e837b00921ada994c11b2312188a993c107052103ce35180f2a64b0e0475941c383861c1a972d2e50e154c8e0be8466a64305f426d415385de1f4a0a8c15102ca054a0ffc0332299059e349868d03fd047631487dd0dd2046608e816702314c7e0b5814ca63b1cdc974531b857a293298cc05903a511ce239847914d13ebe7d78fb31f520f2c7e4531780ba46b2389c7130aad4c5618a931396e6189a6afc5e31abd453e754914f1d114c46028804f05253dfe7be8f7f1c411c5638a87690f754c3e23b92369eff0dbc7bf530d805a3892985c619227d49160c89244a613181c3134faf9f5e3e941e78f9e9f5f0f341eb8faea60f0e6c0298b00a60b04cc16d4cf799ee189a981c7d90f854bc60298360a12302d484845bf89da13a413c85bf003208ba338c1ad0ce1358e1948d6297a710b45e940db8b86036a0e0c23d0381350623b8d409a37142c68d42fb8a120bea2bfc2570afd4a3e1c0928e9b2f143c6cb4de18066378235dc3070d75494e28492f0a46b04ac929448d895e12328c9c30323250ece0f083b285a30ba41685203833e480a464c195246922c6458930311920b8442c530385c60bbc42448b191622384174884aa6033d9475c84411ead45662169158a5ff15c40fb52f5870a10dc19d52f3892a0f0a03cc053073201e26c0c50d006e36023d5c6130f554bbe296852f0d354bae2e5825d0bf94ba63038274a5bb130458652d7833e13521afc05b06bd3a4e749838106ea4352749ce9306d23a22960c53506c14ac602b818ca5434a84958928f06e63a32958d2b125430e0495052b1a51e3a0a950c38d06ea435a947c37f06d23a52940c25b02c535fe02281db03ae35fa92ec5cf045949560cc8116906706b4196853d236920c641888330a09486e0ca819b033224aa8d7c5970a0946ae26c817b02fe129434983e8a33b172c2fb5191811a126c1e15183833a46928acc03304b22f4a848c5bd042d37fe0199191036d37ce92a833a9bdf1e0c3ea4de1849a06da6eec0391b0937663b4870e9ba30b8407046bd805e1af26dac5510bd936c621685ec9b5b09e411580190b7d365e0f381b69b0f4b740db40df8066037a6c2c05100e536060f281b69adf079c8c1432784b645e2038c32700e135ae060803f01dd348e01b8d229ad3011c9604d55835214246aa4d65822e46e418a4d638176170c6d24d5f8bca327a3d7c0470f5d356e118807c9a8b35648a64d0f87b6337a684c03b23de03ba35ec50f0d79340e287914c99ff1b8c08d41159782045267dc0c1045933e62e580c104be08b267bc7d90f49337e025852b06952f4e2dd8bd323311fd615e87f49973172c1164cb7945e19a25e9d21b0bdd2f3e92c865c973709640db4b938d56131495d48958c8a22525bcc2ef05d228ea003c5170f921f3c395875d000e0cea592c6a10c5e497235dc6a90d751dd630e81df0ab1089613c82250455102636f877501be11dc2044b018a620d82398c7750e61268e34b85b28f8b185c240449f8c72127a3cfc60f0a091cbe0d2879e8e4b142497886fba4da4532327c135094d1706293837b1b0916fe13c81d2892718ec33443b38a524a82191c52706f6156217dc38d23550bde13c822a84e7160c62d4213834a)) (q (ReplayFast.packedGroup 6 0x14442c240b1816602c405a931ca8db12fc8e75309837a4c240f6871f0fbd1fd60cb80670fe951ae02e946aa8cf1abc2c984d902fe0faa772d46704b2090c772546b8a7a0d82a34c60f08cd519e76082451ee53d1627984eb0acd0f2e7a28f1d07963cb29acc5e126b117362e885cd0d355196305869b0ba211a2a31c53303a551862e385c50d354f1e0cd86a5278e0c62a2fc643212d465e31784ad0cb1027e04f9196a8bb181423b86268ffb0d3c3fe945b83120faaa2cc0fb0c0a1a9418c874b0dce1e1c3ec9255257210b4311445181f611dc228529f832e4a7a8dcd1b91059515e3e187d90c4a35fe14a831e804300841e14d1d86120b243ed8d7f1a39515628f9168a897512c59f54538a721a6aa28d2ef0ac54d7e9af889316b6179c5b8544f835a081a933d267052551360cd8316a1ef43dc21390e8a26744cc87e405786c6015c1f4544b96b6152c5ac5313a6260c62a24c043067d511e34986890b65038e2af85612369037616591a2800b038c00280dc950f0b8c543543f865a50fa5f8cabb17e20ba46174b2195122cec1748b2095eb0b8c57a5445888249ea97ac02d25e9456628c91588aff14442bf540b8a36502a061c16101854f160cb93c4a29f18e48a753ad8c6a4eb29b3c60d26cd4ba615492e8a51b19149464d97805e365a982c63f26094c9e3099326a62f14f498b4da583563692204c0b7081149e61859278a88717d42b35441856e0ae4537543f8a6a1412836c3c920d93fee7fd81db1f1550f60f7943b8e361d2a48ac915123a100c48554398af20ef2a1bc34f0f5550d63f98f31086e107479c40f3837a03caa19c051280544ce899842b1e953c1e2dd8f06a7ff50cc9ff8ecea86710a42208ec4a8633ff47c681db215550be87e81db202540867608ed103b63c6a7e3c37d0716398a717ce2f1f8e079c0ec90208a6f14dc0e747c78f8e20b2a16cb2d168a0aec504542b8436482a35bc50f06f6012435b542984ba0a4a724ce491f1250a47194e49a85650a40eb8e48a85739bc0ec8ff8a853078c0ee8f62a84f3aa472181db1c594f569ea90251f9a076475953d5a7aa38cc0ed8e48a7ab079ca0b47c78f8e4f52a12cb6d166e0aec509542380da046a9f9c5510a9e3272757c4391c19391600993f29c5f391471781db1d5d50860f181d91ff5507e0ee8f649f8f3f1c0f08f5e9f733ee4764842d1f9549ee0df851b006e49eaa0ec41d1f7d506e0e482c89ea73d4c16454199f6207847ac54179ec607847e654159dde3bfc2148ef4a82750247d4941187923e7aa07c26b27b20992a06c26b1ea709e41344e6d8a1e451270dcf531c7638c470d81df1c4138ee71d81e503ae391a71dce3b1cd93d4e7a981e903ba078c7b04f539fee3d4c0f08f869fef079c0ec8ff69d3b0f141e98e9ca817144c2868fcca8130f141e98fb2a80f143c28a851b21f550161e29016a80714dc8d64e3b83b638eaa00d401088210ac8475401a0f210b4837400b8096069c040800a9d4f3a9c7068e1108523862753d401088210ac75354019d2210b474353ff88563efa9f3c1d927cd030e01f80c2a7fb3e9c7ab81e11c494fee72981db1c6d4fe62dd85eea007400c73e8e2303b638f2801d0031f2e07847aa500383b2079c80153f79f423b042168faaa7eb15349bc53f3804a06bc0758268a7e32d0c1f88b3ca7df39a47c181d91fe54f6e17093daa7db0fdc1f78b4ea7d73fcc84981e11cd13f7678d83811c293db67b681e103ce3d3a7b6cf6d03b23f729f4c2a314654f9e02386b6a7cb142428990f08d6f00bc35b81b6a7c74f8c87990ff083e43aa9f1d3e3083a10d489a53e3a27e10a489353a38baa4e8a9f0c0331c194f7628991c2a67b31bc99e8a5888e717d4291446d88da11ca0b3c6930d1a19a40b393dca7bf1a4c346866ca7bb17cc8d753db824602e25e8c2a917a14f461549384a6f31a949e8831888f7100c9bc447388e611ec62e847118c922ae41288aa9e673ccc2148f18913b1a4c34b889c905b1a9c18c4825904a0aec416537981a64de29ecc0c101d54f5e0c89282a6074c0c2d653d58d4e16b2912c6a70b5a1f1c9124c15982a0f441e390a2982b42d41e290a895ef18c409187ef8fde197a455c8ab10712ade57b82e305de2ada57bcaf705c230522d0c5350b414f4e4a789b6a7a32dcc31253cf80960712997c0fb265e032a914c4bb2451359623b8d64929f253c4a882e9133d4f362c192c8a79717cc134505fa0b641a41e6905ea79300e40494c9b897a12cc25c8c9a929f0b8c177894ea78f2dcc06553c5833206444a8503b9dda40ec1208f7aa7871efc32c53c18d264eb40b3858ea747033420c5323a6464e8c4da82b5126d4e8e15682af12894c8e4498983057624c26a5c21b27460b6a4cdd32309b526564cd8d4b05760aa44ca499b936a2514150899aa77f05ec26c53bd8d261a34334531585de4c525e6c0130042024a46fc00d17990db61b68d6c904b20b415188249157237c15088aaa7770b945f753b9843607ca9dbc6a50629030e06180eaa76b0b8c55753b38b06450a9d8c53506c93dde76682451eed3ba61218ee8a62b1a9498a46c5805e1b1223dc47d08ee315a239ca5314aa11bc52d446d88da11d423f847b192511b62398a6f08da29da9d7c51d26e92fde6238ac105d22fda9d6c5f323fd18a69b486289acb) (ReplayFast.packedGroup 6 0x133c2608e010b6633f42168c9089c713cc2bc84e3076a0d9426088de89c7132426594811945120622a849525e613ec20943ff83560d0410083fe868706ac1a0820106860ffe1c8833c868701e41e98342835701e41e981ab0bfe0d0e1ea8daa83570d0403c83d3040206ac1b9838d1b3a4b3c66c41ab80f20f4c10081ab229236720d5c0790b520f2409383d30a1608041928527068e1d9c3b087630f9a45bc3d68553035645246d18d9f011251f20d5c50b0a8245246cf84951a324e8c6f1856d1ae217740d587048683049c03c83d30b52142c2a0820106820ffc1e483430a4e0d1c3b487b30aa6185c5ca43439b3a36e41a1833d007a0eaa1ffc373071236ea1a0c12700f20f4c1ff83410996369c6d183890c2e107c3dc848086830ffc10084e3071a0e241a044e380f2080409384e31bae488c683842d080a1dbc3e4857f1b1d138e100812709c610e420f92231a09138e093861700f216a428582010f8a1e2c3c7878d0ede1ec43e584050aa6138c91185ed1a0a096469543ff80f2332c1c483c9024e0f4c1ea85ff1b3e36ac24a8d1909f647cc67e83ff1a41332e03c83d304022e568a48da686830d0467147bd8992132c64747b99baa10123c9c2ef24bd1db668584391bc91d4e218843f1a0d01e603c85ff8402452203cc0791b66049c28585ff0eb600dc69c45ff8bfe0f146e945ff87a20ebc6ef85411be236d424a84fb23e637ac68844079b96371c0618d0087ff142c21c803304b21f143c587930f1a1d8438887cb068e37840db8d491b3a35f40ed8d3a80f30804093836706fe0dcc1c68389067a367466a8da71a42101c6d183ff085a01e2203c053172a115427a91e3002201d21ffc4050ede1f243bb87110b76142c1ff8078840333c4203820089c31aac26943ff80661d4a100ccf109d6141c0938d1f0bfe08041e483ff09c2349c84b84c10792349c385c0890bd3010404944e18a0e17fc1ff81e70d7a17fc2d483c90082141c383870b0e121d843b791b322d60d1c2ae85570c2e13842f48db9098637222f4c4eb0a0e34642c280b30bc210146c643ff8b520f5469881e70d7a1c2c38491b322d6155c27080b31b21080667881271a3e0804093850709d633c468f85ff07fe185c23585a907921db46c5865304aa35842b885850f7a1ee43e6916b0bd2138c2a9476d808202243b692d701251db684b80890082355a1ffc04107aa0f246988d6f1a4d08061008d2d28f6332a100c4eb0bfe010410083ff07aa0f246f28dc9011234646c780931bae194c0a1816122b2341a1ffc5ff09e213bc275804107fe1d961cf833e87ff01041ff834719b2130e1c8833e87ff010426484cb0ece45bc1ea83c919ce337419f8089234e34649448ce1005216ec057840c840316a40208685099a05a40bb8d83068a0d1c3b287610eda1eb41ff8d7524a60f541e480ad28f6076c6738cdd0d9a02248d390970e4e334404992a7098608043298b909b07360ca3d8cd91b2b0e4492b4d8399c636246dd4d7587aa0f246f28dc91adf022484b8d578982024a2ffcd3909da141c2ff926f1bd117fe02086171b2a1e2c3c9878f0ec21c443d883471b8652246889487005e079c6b792e30ab235d46c185290bfe09e46ab5489808209646cb94879a6a33ba937d2571a72141c1cf839119de370c01781e7068e49bc3b55485803203aaa3dc39f00f536563e28431083e10e46f88ddf018634423e2c4cb0f89362601e8d35872a0cfa68fccf10a3e34d46fc84eb024e347c0a183d5079237b46e78d1902c2376c6868d950ca6456268fccf10082147c6fc809301120f246e74cf189d6049c678947b1b660f246cf80891a32368c68f87770ede1c443e48d891a421cbc9238cfca907096c03e52e383ca4b8aa3ecd89080a024c216947ca903133c2d9547f801e01caa3ec03f19f951ee6788dab28ef0f546d9546f87a637c2700c03f1bfb1b0c0754df5890a471a6f5c4411bc536de24a83c51b9d33c60938cf11b6d378e26684c90996316463b8c8f069e12141d24db787a636da6e2c429080936de2838d39006e1d6c1e88db68eb710a43ad4db7878a36da3adc33b0eb610126dbc4eb1b6b37c46e98d191bbd101626484cb0b76101203cc07919f91d4e12c8db50ea5353e01c8089012533c62758cf11b660f541e48dab1b3e34646d18d1f0ede1f246a78d8982c233f42bf8d889a9f13ac68c8da31a3e1ddc3888d2106ce141c3978cfd00fa353c1188cd5005e468268fc5bb0992132c20680af016e347c67e4d4f8072058497e80ea9a7735c48df8d4699e30d9c1c0836907a6370c67786b3807249aa203c36724ad049e2038367024e495c6db4407880e049c6db440797b2495c6a78cf11bfa1acc68b8dc51bc6101c6f5947728de34ea203c4cb021e108424184071bab1dbc3c54dc5a29213ac70083d5079237d468c8dd49a9f00f48bd8dfd0d66345c2758e0107aa0f246fa8dd51a32378c5d9839f072a37ac6e28421068e353c2035479810a02241f44347899a132c1a34de183ca3782203c4c9099602dc203547789960e7c1c88cf125be3712a3ac2bb26a551ce35784d2a8e31abc5eb46b3a8e21acc6ea547187923802359c0890d6605846fa83d51c011ace0938db70086024a093c3d31c0101fe8b9807f03f2049c35942178b86085aa37c76b263b1c4435e40b38ca6)))) (q (q (q (ReplayFast.packedGroup 6 0xfe41fd8c611946332c3d941778992132c0bb8445194e47243618414888b132c264817706ab049c65285e1191d05de04589e500f2049c66e834f18a6132426689e5024e080403c808b06aa33741a78c7711e6471c614845f08020cc40b8816902ee19e48e486ab236a2b5c26984db095227240c0869b14c250e40699283080e1bcc37a86f10efa1b4c3a48445015a044418c4cdda38e13342648cdd02fa05fc0cf84670d2e0fac63b8c29190a298456b8cb581a611f465a4cdd89b61a2c34686ab08ce516c629435589ea332c26d868b08260d5499c4ccb899a1324265817d02fe47f463f8c8786a2166c1f54c65811601e46324c3385de02e25cac4c709a527962648127011627948c691c700f22fec2648127011627844f284db030208046198b9507f2274a619c4cd09920fe44e44b958b2617345ca4bfb899231646358acb14ae11f40698bfa93c327846198c6893c30fe41fb89e098cb379c1be8dae93cb1abc35583ff13ca0ff464b8caf0bc232c2629c4cd099215fc63b49e593a6278c2f089e498670fec4de4b95866a47cc19e8da7087233f2472c4351b5d1ef61f283e70d2e1ee60c484688f1b080419e41ab827e4932045c1ab08d601e409384c90996022c65287bd14e6178465391c90d562b9c0698c57052a0aec61d85ff834246921e3c4cd09961e321a1c6ab1865022e04583430bfe0f1c6cf83d11b950f1e1e283c71b551d6e6e783c51b5d0d0e1a181ab01160804093875b080e4524472475b824e1ee404584cb172a0e443ad4b9587ca164c3c7c9d107f632423adc079024e0e5c3ad8db71b5d0d0e0d584cb06861e3c25f879f18a6049c2f08b9498a7132c6328bc787f227725cac1270996319c1fc87b0868706ac1a1808b172a2f1c8d54b95835613342658ccb189915fe26684c90afd06ae0d5848504020cf45ca4c33897e4efc8a74b958116049c472840787a210a41e28441080d239604588e39b3e0f246d9464198a6178462a41ab890a022c2358079040213342648cdd099e30cc6258c5911c623945ca8305067a06ac1f2845b06b21902619c46b19ba133c619808b19e2321c1008485067a0c141fc81ab09920f94196845b06b2274c40986418d3618f631e86410a09321e03c84cd190d30ce66e8079186633c426084bf08d61a0c0b483f9135a24f44ec895705764c520d5c07904021a4c34c859328a206ac6fc4cf187f2275a66ec07908d612148e78b95011613341fb83f9138a337426c817f13aa339e2c983e8972b2e5462e4cdd8d5e27525cac68302d219e45298b9518312fee62b82bd05762cb2045c08b00f22fec6f68cdd040248825fdcbfb07a20f5469e8db297f708045fd808b19c351bc6d54cdd87a236ba335c6390cd533462658c57057a0aec5994ccb899613344e3c3f9138d32d615d8c56990f29743828b4898af1a0c0b481750cf234ba619c46b0d0613240b48679193229ac6198b9585764c4a3e5cdbf06d236ba382c06d0e090d0e26584c9239e30ec2358079024e329464784c909961a0c0ba86790bc2329c8e48a7315ce034c15d91890c4d022e1a18079024e022c5ca846b099627446498b550f9629a25cac4a908d6132c25f84c10f621f142f08b6514f21f2e0338705857a1c123e2c17102d205d42658aeb14ee2d8c069814b00ce48ca3dcc4cd099612fc3c6cc7519021784641475b86ce0e441cc839719d636bc6ed80310a2e1d6a045c3430992132c0458ca307f6276a045c34309961324093878d0f7a32942f08ca71222133463f832f0402022c1a887b3a36a47fa045c4cb0992133463f908101160f0c2bd91fe8f1b0d0c26484cb0f1a0d0c09384bf09961e7c3d883f918ce178463247b193be17844ee479f98ae0fe44e8478f8992132c3c6cc6107f2276a3c5c08d07851c16341816902ea19e48c545d78d2e0f7423443ff98b231b42f08c6a86870ffc1a19096880b11741ef818c87ff0d0c03c8127092a126424d83ff0a2e1c141db848509a2133c26084051bb61e2c03c8ddb19860cbc10087710bae45840c683df07c211a4a32879e8baf049c28b8079005600ec3ad84e3870233aa202c32f0402049c202877109c6175c015803b0f1a51442c9869a8f1b145c6608cb507021d6a2ebc77109c645840758469018214c42eb4405824e145c199832f040210143c68441006a0cec1fc806f28a2164c34d881309c510163aa876f080a371468244058ebe1c443aa876f088210143978d2a8f1b0f4c688478b9a1a00d43ad83811a9e33aa2ebc5d70a091dc6009802501d51d9e007939e8e0b0d0c8d344e38a5e182c28243ff893201e41008485099e0cf46d78cbf25de159a1a1c079040213cc1a18495076a0ffc1e98485067a3d146d743ff80f2080409384cd099637e46ef8bfb1b66145c21484050ee21d8c1ff875b000200c41a48cef1b860e8c97843ff86d20e046e1930719dd0d0e1a1807907fe37e21a1c4f304020d0c8a484e28aff32142f08c8689c7168c03c8201090a158c0d5434386860ffe2428f44868715e42bd80790402049c2648cc3090a133c2d9869b192e115c1a0cddb067a10a46d741ab87a636ba03cc1270a8201e42d483d3068206ac1a183ff197e0f246cf84e308b615fc2bd8579099e1a6a2bfc45d197e469c84b83df093613440c644e39b3e02242408da309c6469c84b83dd0996) (ReplayFast.packedGroup 6 0xd5403c84c909b2101433285b31b66191c2d492ab05aa29ec6578aef17d232c42229392878f01e41e391cb1b5d0f1e04583eb00f20e041e391cb1bb61276675842b084634346f6803b09a210148bf815701d50f1e8e58cc286ab0f1c1aa445f87ee32ba222c445057a0aa458c4445852a468c51a82a714210f1e27d909686ab01e42e485cb09da022c23585d90d0619fc264816902ea19e41f483e70b260d3c9ba844506aa31a42d48a5718d60f1c31193950fae2ea43df889d18da12dc32c43c7852a0aa48d18bdc86ab0d541e38ad686ab01e42769375088a0e341bf8354888b13b419e875a878f13b419e43559b664b44677408b80f2022c1aa8697078e17249908464878f1a5c9b4859700f24ce41a7835b07ba0f1c2909169002650fa1e3c3c7040246ba1aac08b00f213241f5834f06b20d54207c51d0b662782139c2731b4e0e246d7435589920d544f043c78992004c47380750afd068e6d98de9086e107468891f31bbd022e04583e907d60d3c1e3833d024e022c1f483eb069e0f1c03c83d307d20fac1a7833d06b20cbc65f876d035a068c0d78d5d1a8e34846b885710a2a103c6d1845f093a1a6a207ccbf28c2132426583290b8602ec206916f09ce14a42fe85f7288636ba1e3c0790a4214742d98127078e369c6d783890b524cf21e3c0790a420f4c093cdb31bd210742178ddf092a37c2045c1270116080424a84d286af0f4c2d48dae811701e409385c90d2e4da42cb859b01161412139c37f06fa379a100c0790a4205de56b8dd3078a36ca093c697088a0d02045d18d179901e6093820100f2022c0bb83c704e6136c0bf8357081e30a43a983e907ce23941a789e2881f0d5c045827309b606040bf817d02ee0f1c1008641080f205440984070eda1a5c8d7840f08c91db631e869b07d2182c1da85048c830d5c045827309b605fc0bb84d3097e12a48c683c7238e0fec1fc86410eda0eec64f899118bd1db660c899118691906563899115c10eee0b8867918650d5e0bb808b04e6134c25f84a9231a471c26681710cf20d5c6128c7d18662b4a1abc08b04e605dc26984bf095246341e391c700f2049c26683570f561ff41dd8c2f191a2b6c65a8a66877713340b881690cf217846168ad914ca2f8c17782a10f650d5e1dd81270402022c0bb827309a60d5c26d818102fa05ec25f83c7099a0cb43fe83f90c8247f43b8863d094e103c22f876c8ee323e42f088fc8edb163c34d43bb811609cc0bb84d3097e049c26683ba88230e4c19e43bb8ffa0fec5fd4357892a10445ca4273878e05dc04580790402049c266868b0d121abc9b482730f1a238c96b84d502f605f425284a323fa119c1ab8a69172a0eec1c987710ed929a663c89c587f62712471c08b02ee09cc35586af238e01e434284cd02d213045348c2518fa31e4569858311c529a60bb84c1095209cc35586af0116471c09384cd02e219e45fd8a690b0630bc56d80b905c222546024a69899a049c35582730d5e2fec04591c700f229a46178c8d16a61a140b482b90f8d29a626681270d5609cc0bb86af17f6130404591c700f229a25fdcc8b0bc2322256bc3c907a6367a534c685099a05a42f08583185a2b64471c2ef24491ff64e785e113991e3604582730d561abc03c8127099a1e343fe864111ca2794983857e8ffb312c1fb8c7884e70f1c04582010f620cf404583c704e61ec6346868b0ff909ce100808b02ee0f1c3459369080e1abc2b18272880f13d427c835915ad09ce10086af02ee1aac093807901160f1c346840718ca37e41398c5e880f30a41f2834f06b20cf42b188e4878f132c3d883c70d5e32a41fd89dc878f022c0bb812709a612fc1e381770116134c25f84a9231a471c0b886790996101c56e8c95186630c2203c08b09b605fc0bb80790402049c3a98b95080e238a3a9d223067a1d4c3b6839307cd1ec60bb808b0402049c26684cb17f629a42f087b109a6136c25f817f190630a41f447b1824e29a426586af0d561ec2614c753172929a60bb808b099629a4357878e94d3132c8e38c3102e205a433c84d3231a12a425f8add192a29a417782bb24fd2fee0bb808b024e132c34684d3097e0f1c2c9878f0f6317843d88be187f632aa3b6cde708723432208d22308211d4e8bd80430ea61db424a8411882210e42168dd68823341c20f8d04827304e401443bb8822103c24a8505077600a402187530ed92e565ca84350862107c6d584951b452e566d384290876375c24a8de491cb23946f34ad7a35e0f941f583b5031251a428249e593ca369c1b48dba93cb0dc41be8d9c93c7164c9ba48f38a620a942bfc57f1b4e0e04671457f87160df466a44458d260f74961846487ff06141ef84a686ab159c2d9434188c611840c4869707d505de26484cb088a05dc1aa8ca682ef11140bb808b00f2080409383ff19ba15fc1a783590682158c88386af033e2e521ffc445011605dc09388f308ca11840be84db0d5e0ffa4edd25b06290ffe2648c53192e0d3c1fb83fe91e7022c34584d3231a111426347b3a58e1df693e83148043008428246f387f2278a222c08b238e05dc03c8201024e472435584db02fa11148ca8cdd08ca183c379834f067a2fec2b38c648de713342648c2918ee2b5c5308be1190a034c150847d18ad111604582010992132c489891113b6)) (q (ReplayFast.packedGroup 6 0x29ca206c34700ea01e426484cb07ba0c14a3694610bfa0c7c1308a7301a61eca1eec34700ea01e426484cb07ba30ec46c88d7097e0d0c24e83b509b21714282817f0a720faa1eec68309c619e403c85d900ea0d1c1db86230fbe1d440b48318876f1324265846b08fa134c25f8a72868f132c1a380750992329c9018aed09c601e42ec868302d205d433c8a7908fa034c9a9829505760c7c620434780f2138c1db85f70b8a171c03a84cb0bae480c1a384b707ba164c57483fb12b10f7690186830cf2132c34d907b060a0c240c08ab3157e2ab426d9363054611ac3f587d926dd0d1e03c83b70bee17142e485c70b6a46742fd82310992132c1a3869b198232ec05d840d0eee1ccc10c82e919790d1e2eb807909c60edc2fb85c90b8e01d4265859308ba136c8e3817b094e0f741a3840f0a821d6c23e80d319a11d6e53a83fb127d0d1e03c92c5068d1a16151938a88bb11ac2eb8593076e01e427185f70b9217ec03a85d90cfe05c40b4867909961a1422e93870ea60ba49468bf488bb01e42ec845d0ed91a1603c85d90d0a1a0c0b481750cf2132c47288e714ea15042c194570b59175e1db914900ea01e41db85f70b8a171c27d85d70b26111434d45d78992132c65185831b660f1484b8dd2876f13ac1db9203212e08021dbc0790a3a2f5c271807509960edc5768ae90b0637e42a68a90876f22742eb80790a3a2f5c29084e300ea132c4798cab04020d5c1db84950eb523ce03c851d0a4217ec2ec867f02e205a433c84cb11ce080424a849b09321db49c380d30ea61ecc174825f05b62fd23b6c67f02e205a433c84cb149229d417785830eda4d6a473c0790bb21a0c0b481750cf2132c8e3846b11ca29d42c18df90a9a283a472c0d31afe4d4a44ec07909c617ec03a84c90996329c44e8c3b14e64e6c5f388e3857e0c7a44ed38714e5175e2eb80789027175c2fb47fd8b8e17248ae47ef87c617da3e5c6c323c51f1606c807d0f6701e468883d3145e33f23c6c13f0f17191416d476d9bbe10ac6d944e380ea01e42ec867f099205c40b486790996138c8e384d3231a1bce6528a77187e2bac25f83e11959138e26484cb08d6329490184cb15d612e43e289dc893b18e425f869b030213621a3d20300f2176433f817102d219e426591c709a612fc1a38c1b1592295463383e185de1d4a1a3c9e511e609ca152c531054901d6264807502fe0d1c1f084db090a1bcc635440f874a4be41d543e38a3a16ca1f0c07502fe01e426d8485258a0f8403a817f09b611ac242834707c6103c24e836900f6336224ec07b19a9103e1c083751b390f8e03c85d90d0613240b481750cf2295c4de849d2652019c5a043e180ea05fc26d84d9090a0d1c0c5807909920f8c22d94610d36199420785f686b71db42718dae868f01d40c5817f00f20f84a3084db2406121426c84bf08d617dc283851d0b66080403c85fb04624b1405183df092a0d6c3ad8357068e31ba3adc75b01251dc618c862196e618821f0c69700ea06241f1846900f217241f08185229e08042fb476d86fe0e3466a4641a35e175e290808a88bb28bc03c435589e2140c2fb408b8c82338203ac075011611ac03c9203090a4b141aa845d02ee175c1f5845b0bff19042ff45d7876e0cbc03c85fb04624b142c983dd078e4ebc320876d0bee141c27883471be212542eb875b22c10d1e03c85d90d0605a40ba867907a60d5c6ce8daf1a422b3452c834701a64d4c3b582bd25991db61ee8593065e01e42ec868302d205d433c85030b9207f42eb91610eb60d5c5668a5917be034c15493528eb7377c6d9842b007e34423a9c4bb175a48a222ec35500f201d40458485258a480c23585d90d0605a40ba8679097e51b41a184d902f603b422a83eb28ce0f1c3a983fb159a296422e8c1e8ea7254c49c89a908bb034ca3a435580f201d40458485258a0d5422e84bf09b205ec076845507d6519c3a9445d811601e424292c508ba19061e8947688bb022c03a835500f21214962845d0c820fac2c98753878e31bc1fd89c08c83116c1ee907a88bb022c03a920306aa01e424292c508ba0fac22d85ff888a1a6c24c8ce088bb01e4962867f02e205a433c83c7159e296c6398c0101a60ba42c993af18de0d5c3f74445997e0f4c662435580f21214962817680eb1014045807909920d5403a83e907ce165c2c9832d069e1174222845f88be31aa22ec52122d2004c282444588d61324222820107ee246c2824445899231a42228a5680eb022c242832f06aa022c235807909924b1403a841908aa00941f58593235e14741ad8c6914ae31ac222c49d08b901d603c8355258a022c23585d90d0613240b481750cf201d46358a57088a0f7424e935308ba034c6348acb0aff16cc8e484e78a3a17da24ec295057617fc60e445d899231ac03c85d90d0619fc0b481750cf24d4c31180d30fae2b2c3df819f239213642fb8c6d095214741ab8658888b0fac2cb9096880b166c1ac83ea80eb0f1c1f5835900e90f1e03c859307ba4ebc1adc7cb06fe0dcc6ce4075811601e41f583c7061201d48e58daf1bb60e0424e407581160fac22d83090d3615ec1ad837f071a368c66a80750f1610121e3c3eb06b6022c1e3837f071a368c66a844500eb13446d58075084e00ec67e444581160fac22d837f197e1a6c2bd854108ba) (ReplayFast.packedGroup 6 0x9cc09385f70bf612a4096834118964e7463d82ef057610321a0c3e10ea64a345f8412d98fa323461782bb025909ce0b3807906aa01d426781270bee13d427d85010b8a0c14106820922f9080603c84cb0cf205d40b48171099a19fc34185d900ea059c0bb89c7189905de235848519062b5463a8a5f190223941f08c2682cf01e4517816700ea46f40bb4167824e0a8c0d191c700ea01e433f84cd02e205a433c84cb040209cc613816715a90a8e26092d682cf320c63a85d902cd09ce03c85c50b92171c27d807508ca060c8d384a684030eec0d1c6ab097e134a0b3c3e114bd03b625f80ec827b136c26a86670bed04e609e8138825b034c23e9352824f080427591a700eb04b403a80790d56049c2678812824f059c0d180750d621aac357812d00f2132c2fb85210a3a080404584c104e632546558357024d09ce03c808b092a176433f817102d219e426583c7024e160c1e98ae9187a368c6d382ef08424d6a0b3c1a300ea1aac357812d00f21ec42fb92c502ce09cc62e8c6f18e6160c093820084e701e409680750d56068c2fb86af0f624b1435882730116059c03c851d0bb219fc0b486790952130410083b718be306456382ef081909ce03c812d00ea1aac0d185f70f621ac4357816700f214749628201011612548ca83b717b60a8c60c41a380ea1aac09680790bee14840d184cf0115068e03a86b1034609cc26484cb02ce103c35887b114ae0aec60e41a384e6132c03a86af0992068c65186b11876101c03c83ff0a3a37e42a68b5e834701d435784c903460d0463484850f610d060d180750d561abc139812d00f217dc03c85d90d0613240b481750cf2148428e816706b611ac030932914f5068e03a86b10d5609cc09680790bb21a0c264816902ea19e40d1846b090a188c2fb87df0a4214743a8834114963074994806106b50d060b486790631068e03a86b104e604b403c84c90f620d0460e83ff0a42101c0d18c58880f01e42ec868302d219e42d4877087ff01d4355812d077717dc03c434180ea1aac096834100f109ce13984c909963292139c12d00ea01e426486ab04e61ec4635834182ce17da139c07509921abc657848507ee31aa096c0750d1a1a2c03c85d90992172c2e483bb0d5e1aac358827308d604b41a0834f08be09cc03c85d900ea172c1dd86ab0d6211ac09684c907fe0a548d1840705760a8c51a440794960aa45ea43ff80ea1aac03c82730bb2172c1dd86b108d604b4357868b0d1a17241a0834f09920ffc62183f7183904b634184c902d219e42658ca718763294222845d025909ce03a86b1077609cc20344458992132c17782e315ce4544606440d8cba49649db4407899613246528c3b14e6117426584c9080e11f4647440780f20ffe2ec868302d219e46cd427380ea1aac35783bb00f2172427684f50d1a1a2c1a0834f08ca46542b1817d09aa12a41ff92c504e50ffe03c85d90d0619fc264867918b231ac6348c6d17ba295c154847d0c46379c3eb85a927850eee03a86890d1a01e42e483bb094605ec0c283eb09aa022c1c892c4877701d426783bb00ea01e433384a90b921a340b8867909961abc35884c107fe0f942068407187a30cc574440780f2132c1fd8583080e2742206cbe113bd0ffe03a80790cce1abc35883bb0b921a3434483ff07d2130403c85c90bb219fc264817102d205d433c84cb078e1bcc203840d14ea30f45748cab08fa0bbc15d9244881b01e42e485d90b521034222847d07a6369a222c4cb14f21db44fc440d8b9213b490f84111a1a379c2108dda880f049c6f48ddf243e108468843c7899632546488c3115ba160c1778d98877701d403c86670952172427684f50d1a1a24345867f02d20d041a783ff07d24b1426786af0d6213042b18273076e316c5638c5f18320d5c3c943b780f24b14139812707a60d5c99e8da686831ee41f5416780f2148428e827280eb0d0403a84cb0f1e01e42c984cb00ea0d042648c8f02ce12fc1db85c70b921714a308187094e28bc2ff43b78b261fba1a0c34107f20edc242807902ce0d0403a84c918b212fc96283fb18b6164c1e343b789b605f40bf9227076e46348e38167095201d42648ac718b2306425f83bb18bd0ede1fc834182ce01d403c84c9076e136c0be817f0302274c20385210a3a0804139849513760d3c1a043b780ea13242358485076e29ac62c8c9907ba2d5a1dbc48500ea0edc4dd43dd8aa21c121dbc079090a4b140b384bf00ea0fdc1db89d5078f0f8c2fb844528c10ede03c92c5078e05da0b3c16709a6121403c8347a58a022a0b3c0750992132c647807502ce132c4e8416789b205ec9288075030205fc03c84cb07f62404648879f0b26519c1f19461247e0fa203ac0790992132c03a84e3068e47240b38ae728da2afc4ac89f907f60aec574859307c60f720b3c07509c60d1c1db80790bb21034349816709b2473c0bd847324a2128c2e491e3004a1902239c683099205a40ba8679099611749bf8a7282cf10341a391c900ea132426584bf122624440b387c5177910361a384e300ea1324265840d052a11cc25f831f081d11ce03a84d309b205fc1f584870722022a22ec4c90996103e61d82bb14e510361a38079081a148420784bf0115103e1a380790a3a148423984e300ea1a0c264816902ea19e42658bbd272a))) (q (q (ReplayFast.packedGroup 6 0x248c2fb832b065e049c89090f9079a450a093c32d066207f4319881b0bc21a7428084ef124617dc27e832b098e058456791fb099e0b8c173880f23060afc4468127111d032e2f0869d09fa1f543f280cb26c60a5418f880e824f12dc318832b065e0cc4201812721da44543ca83cd0fca1962319c923065a0cc431981fd1232222442d881b121e193c3dc89210fce100c3cc8787257220ea3dcc92311122a3442d464f895229cc53446339112248c42d890f151a29a4491888910b62a34490881b05fe243c31988af0c9e23fc0cf87b909fa48d43cc8787122e24644438927269e0fbc476488785fe1a8c577464f89921ee427e832d065e0cc453d8ab5110e249c5ca86a30f4e1e2448b87bd123118ce19783310c5618cc3278920972b16342c588ff156a249a5b9c7450fcd2d7e2428918969b12f425c890e9113050c453487386560cbc60a485f90e622240de885e96832ad447783f31029228640d832d0662228258cc3fb10292bd6196832f0b0e16241f2884c95df16243d44923a392229a48bc403269122863028607114120be19683310c0a181c41748fb88820584793481b922e2ad447d83f31035245e49183fb10350fb6196832f06621a4434983ec8f730cb419886050f71244e15882bd112523c610d8262914f008c00a8092913f0cb4198889f03fa23c23dcc6070f71211e19683310c0a181c423482f922607f445344fd95ea20bc27e490385de158a41cc5c315dd20be417883890630bbc94e927d255d13f6481850109de13f427b8831122d2436861841d215d20be23b846f105d20c623e883090732434238883895eb11ac9b4868b065a0cc4990846291570a54455414d832a04940a64aef81760b3c10c872323b12bb609982d6915746944554ae984aa094c7a0428d84360a3414586910b692b9e80e81d91f812b6e0f381e11eb92b660cc937895af0cac197833121be10a48864ad59d123a5c1e68eaa95a714ac9e74acf86560cc479890f515973d04215912895931a4433447b9915e07f448c43ed8f720fb2407c8dd101e083a468c46b2869203e55a880f11a12afe85883db21692ad6196832f14c11d4e3a9873295670a040e94aad82f6469246ec20911b9211e42381fd10a52aa6351854d0fe9127e1978331093d203e1f9880e91bb082c46e4a9181b2179c9ad4a8d898229ca46eca7b11a223741fa880e94f7167c196832f01520fb253cc18302fa058a53ad12b08563d0a539c13524a129a625b84ab124129862c983e494bf0fec48548a1914207f4481412f825e03940b14a5d8bc211f49c24a578c0a0aec95c8def0c4529567878f9904b2434a523ca4704aa1cca523ca471d9e08fc75d4a47847a095c7bc4a3584360b2a519c2e325911e4e772879294230ad4581491b8a36246a4b4c3fb07e225a24fdcb3916520b8c5b849f9a68a27ec06c8a2893eb098416549e597ee279455a82ef182527961708af493c70f4ca0849e181ca09a235ac60901f61ad492549df8f3e03348ca49c79f463edc2158ec69383093421b87c49323172420c43b981460ee24acd40728163ea42848fa6923700dc6f94911a61644ea480d21512023c0421a8f10920310dc21c90ae91f3184c16344938d5a124a47acf1f08623c62479c8f31e7e10d47a648f3886e110489f48e784c201f2472d16b04e5236640b83f311e922761e983c921c1204e78d843921f91ff68ce82628fdf023c3b3440988ba291a0fcc421081106c616781b103f10ee61dc83e88f8b146c69147b388ee03ec35a84508dc3164c9d840058dc200123cfc61326951e4e1ee8faa8f1f12549d147758a521dd23bbc57b09320f0a3b8c5cd08311db62e4875b892a10623a9c24304aa096477147338e66090412990448e673c4411d8eea8e0b08c49af46f3a19a1104854468583ce4caa341c529174919fe96687d08cf328bc13446418b9e08ba2ffc2032359175e18080f90dd916d60c182da8ac71a8409284b50171138e30682910526087c16544cd8c7e4dc224ec46b238d11ce25491ce88bf1a7c9e6445d841a24f41fd8a6c888b125c20944119dfa10ac83b440fa8025052205d357161d101e08c83ff83322aa210bc0bb042d0f860cc945887bb3b9482582411e3d0f1e28d850f20e90eee15c931a876f29fc15b8c4486b713cc275856486af13e42788564868f1eac98b932686170c2c35785950d350d0610e828a8647147c20842738a52155a100c2011e7e43cc215912684033cdc21b842121d5070e00b947e82ef14646c393f8816f02dc21685bb081505d628781e70d7a49b41914171838645320b3c19f220d04b609a819f0982058a093c4ad0fcd01e69c4811680eb133403c80750992059c2658c7f090a313c2358c8514c20f745a6408b8a620d7203cc12700ea01e404591c9240604d43fe8689094a17dc27591a68117049c0b38079025a1aac31c84d902f6128c04585c90a4245ec962801102d312148f1412d824e059c03a80790bb21a0c33f84cd02e205a40ba8679099605dc1a3412780f2132c33c817502d205c4266867f0d06176403a8167098212fc0bb846b024e2b144fa8ad907ba2a32093c167098212fc1008079099a1a0c03a846b04e6049c8ce812d14ba299c5328a4527161a1414a91a3146504b603c84bf099619e40ba816902e2133433f86830bb201d40b384c102ee) (ReplayFast.packedGroup 6 0x1ca18ac01b035a004c1ab85ec85a30fc41fd881082a702a42cf944e82272f340a9811309522c32089c66110ee054c402811310f2066c58684c510f6221435082e30c62207c44182bb0bc210320a9c15305a2472441f42d182a6160443b864f022621e444086a7035e065418a82e104d20994067829505a10c56438862302a6160443b811310f221c4175819511021a9c3bf82d1862a1d3c37b92130952054c32784b310fe1aac33541538c9e044c43c88850c6620fc177815310e2198c3a787470dee1cf4399887f065e21dc168878b019e09142c64733822621e409284b51062207a0a9c885022621e4319883f05de065432781af0e66054c3a786f704d2033c3c58877065e21fc25a814c8f17044c43c84bd24251cce32781af052a0992319c64f035e1ccc14a86330eff044c43c82ad103d1cce442866110ee18c4089887905c622043538583103e21ec0cc87d30e921efc25b865e8cc7044c43c92af103d19860d78aec8c9f22042ec888310f6207c089887903320aec23e93f510b917b603990028227201440f85ed0226006c0d684f90026083442e807300ce400c8cf8e808bdb217440f88830bda21dc0d7801b00260834402807311020d5c033854d1ca60b3c72d4113835e176408982390c6709944384113852a193c2ec81af0cc221c413482bf019e21d440f80f9110621742f68877003613c427c8013100a01cc03381130dc61cd497492b5059e38740ed86331ca5044e0cb8067022519863278255047e201442e81af0036004c40f807300ce387a327c85d003613c40d684f9002601cc8018633841a1592311c0d1103d17b60d78aed107e0b5c16c881f035a060c348829310ea16044428883273621ea2c6c1af0e663e6a2c3d0071f360764740432f827e0cba2c0c1af241515fe33186730cc11406348868b155a0b6a08bc60701f21b9c39b87d9022e4ba431180cf256d001e2de80070bd913f60cb922b015913de0b084ef8112491a265c43d0856422a24fc6af0afd1126294850f03b615621b8cf310fe6234456543398d422f3c18943319d260df4198433783c23d6a198c38b06e23a0a197c1af0f150cb60ca819310190cae19582ed05d62b92195cbbb05de2a82190c3fb03ab0fc449d41ab833246e492a412780da385203cc17d2349009e0c182d6804713240698078803b100c00ac44f02d6463a005c00b1036140401384ef06560054196832f066200740938ab5124617dc01181ab151a232c45b85e123be0f140ea842b01d63cba011c01d024e140427789230bee008c3578ab510360cbc19884c7231a0c8419b844906724452224c32f066210a447d433786560cbc19890dd21c6178447f892107de100c5af88ec8643248c00e81270a0213bc2fb8ab510360cac1e283c9066e178487f40238046005419043eda392024a19cc42b02c23cba19bc921076223fa190cb0d012509d631d91fe83ab0cbc19883c52229049e4538331065e002c09388c50356007440d850109de0cac0ea8915239217dc49385e1226a0f4c87641d5824e09d40ea88f684eb229c0938331065e002c46281ab123a007427e850109de0ec4190891504ea2e4c56b85f722350c86453801d024e0cc4197800b118a06ac48e84ab10361404277832b221e437426285f7124e0f4c2f0912484eb12141f788e883ab0cb419783310f79049e09381d500460054262809283ab007440d850109de0cac19785f703aa17842c19125078a43fa0eac12700160cb41978331119606ac26383f111fe0f9434992a8824f007440d850109de07542fb8321024e0cb4198801d064209d400588cb2732100c48c81fd0a02009c19788a702664aa416b86910d120fb4115846911fe05f41d888ab2502420a190cb4d096e193c42d41d583aa008c00a92770125075624f801d00162304255827503aa19ba13ac32b065e0cc488790e7079a44b20eac5d906560cbc00e800b093e2304255881b0d4613f41968331080622f40ea860706421604439927308d23ebc07a88290552188c3ee87d50dd21cd413a80db01aa00bc08c4321865e447c196832f06620ec43de88b683ab0cb419888bd03fa2262093c5e1276500765a08b191215002e40d82ff111218cc34e800b10a2228454689070962049c2c1890b156a23bc3d4858d0039049e319800b1112228440d869d024e0cac85682e3101e20541068a5e824f214454689070962132431882ff078a490c3ca87450fca1e9c51988dd101e21f42c5820d1215032e1e490a2803b082c43e400b9036248c31980cb114e2a3416680270a0208bc25b85e109de17dc00e8321065613dc196832f0662132c093844911ba07542c39121225e43e488490552072408c2e180bb066e0ce429585770015161e00e84f703aa009c195833125c247ec76982e710bd132e25b85e10d3a18c4195832d065e0cc43028607105e228c095879923be1ef444f4449859a009c280822f096e178434e863109fa0cbc093880f0d62460c14a936f0fba1f5c3bf87bf0cb209a4067816108920f348904127896e1a7427e830d26c61fac3ec882526dd032e3dc8127065a0cc40fe8633096e206c34e863111120bfc54688530996032c3d18587065a0cbc1f28af5109a215c2c6820b10811ee6093881b11122a344234799878a48bc3ca87e507a61962093c633096e206c2f0850109de)) (q (ReplayFast.packedGroup 6 0x6c62de85110ca615c42f787c922e61cac0d8460b912a08ba080c60b0202118a2adc0f901f6156a322c05b256104fe09f864526f9197e09f8645257e105c16d464f9f3609147b8464b814e00a231ec091011e1112319c5c9265a479a305c4610f56182c115462b8a32093c0f2867f1a35188e6a1834a8abb18e4334455b8e2a2b4a26ec55d09ba156a0a3c02d028d14d629a94528bf31894223877b0fad17b623e840314ad002e005863c8273002c09c4131801604c22ebc00b249d038e00580e28b33002c9e0458f801646ba2c6c00b0b31158e005916c8a0b002c2c744ff801619c2264c00b2369123e005915e888b002c8b04029801600a220dc00b0a0910362e8849708350ee605a85bd1b490ec67b693fb1c39061e0c3869a86af1a8451941bf837e38ea18ac6a506290d562e884448683143c6f0433981fe0d02197c5970771028600581fb02260282196c2e915ed0c5615d8d648623064491442e7855a4c7a160c1e726e507063509362837f078c7fb411f83ce1ada077c0670159036e10682c880272f348e4801281031aac93440258e9a0c62010c3d12159004e010808101de06fc009886310de219408f880303360f249564013837e008404083af01de044c0fd820f0026247c40e83b107f2036c47e88eb1162164c1f286af231a0e5c5eb4013822607ec077820f0a060ebc01284f10026036c1e282c105c6236c40683b107f2233c466859307ca10341a7882b22f6235420c81c111ad0b061e283af0a0600942788013117e202c1d883f9116a22cc2c983e5081a0d3c413917b083222e445d81c180ce100c74340db835a0f241e28f99200a036c85681db25b2433a0dfc0ef022607ec0df820e81b7036c73f41bfa5ba2f3204ec3cf1d15008604080ef022607ec04e81bf10c6212c107840d25ba002c28184f109fe13e401082c0837f070400580ef1162044c0fd850309e213fc27c820f037e103408f82c189e206b4009917b05820b9c0ec8e9d1d090b9e7d983d31f3d0b0680b83d32011070616081c110c2212400580ef022607ec28184f109fe06b427c820f081a4b740108fff1f1e076473a42c1801603bc08981fb0a0613c427f84f90026216410792dd22f6008485183d321710706077811303f6083c5e6800b081a18c4350850309e213fc0d684f925ba00847ff8f8f1cea07644328803289a12c43a78745248506fe96e8020823f21bc171886081b706b4949409d82862f32040c0ef035e0cbc16c82d705ce18ac344811f02f604cc04088e110de22b448f8859053e065404e80db037e124206dc79d0ea20c643528928813b044c040886f05ce22b40de80ef11c20a7c0d782d70266216408f809d05d60f2406d41bf8952136204ec195035a0c44802874f0dee0f3c0a74081835e0b5c09982e701de044c1608315067206f404e884b053e0cb40d782d7026603bc42582ed10860cbc0df84c7035e06b47f38fdb1ebe3fd406d85710102194c0e0902304c23b5a196c2ed02260cbc0de8357065e0b3428181af004a06b480b8f591fae3f9428a85710006106480a41bf86aa215204ec11301de06bc16b813305820c541738339037a0bc404e80db865e0b340d784f1035a3d8c7f48fdf06ae405c2bb808123b207048b98edb0e0e488c0df9010813b0cbc07782ef11b612d417882e7035e0b5c09983390ca6036c196809c81b70cbc1668503035e00940d68f4f1fa63f8428a8a2f1faa00dc06d84191fb1027619781ad013a3d945178f5706ae0f347ac43578016140c27884ff09f2008204ec00b0ae20cbc1668503035e13c427f81ad09f2145404e8feb145e3f8c0df870722e647640108fe4813b0cbc07788db099206bc16b811f05b218ac16681130006123c3ce86f90296070404e85d71055000e2e1800301b50ce644d82ef10890c5643182ef10790b060778113062a0b040de8338862b06bc16b813305ce0cbc44d88a50ac62112160c1ad05ce03bc19c831504620a641608fec867306bc16b8133065e218c432856310790c56077832f035e0b6431582d7026606b408f84f1062a212c42188550d420a7c189874f0e921d143df83550672197c91785d9079a09a49118ffc86ab12b44274315865e0c5425d84b512090c560d69001065e06bc16b8133098d0b9e0d781ad05b20b5c348933681df03bc40e820d07f62492077c2e7041a03bc18a42e7841a0b9a077c20d01de0b9e40183fb10d103be2c6820d06ae03bc471835502260c0c0d682e7102e1ffc40c88090b161a7c2a681bd0c0e4ad48138d530e750b9e0898303035a02640338835106e208c2c5869f0a9a06f43039193204e354c394864b0d0d03be2c6850309e217e41738067104206bc012801301dd0b9e0d7880705ce0bc44058aed1001163600d801300e6083408981af035a0d5c2f6858d102e20642a68e311c8e396c0de823b1012238c40345ed822606bc0d68835106e15347188e471cb606f411d882311c620822c6c20d06ae006c0098073063e140c0d7802509e206b42c682c70bf21e7c077889111261a7c2a687f51115163610688e30b1a0d54722458d822606bc0d686610b1a0fec45481bd1c720b3c71b458d822606b446188c7112e15349c6458183ba3d72262cff9213a076c7c442d1833620b20a9c79f090d044e089820b02a60b4446c40ef81de291a206c01b0026) (ReplayFast.packedGroup 6 0x2ace1fd8b5887771ddc34d43b7a84a0eec1db4ab18efe139a556d0f11e7a110489e477f89ea1dfa548c2ef17dd2a365588ae505c62af2543c58f07d529ee444942c865b064406984bb06590b6e10d82db14e71a4444f4a69941a11dc5aa4a5f802247ba51acd3f23291f963f2825304763b9a3f2d04304823c322f6c1910fc908fe35285ec836308fc0d8401d895a0072519c69d1469210e0cc8a328c7f10e4421460b8b96182a111c63f044522e62e988b8854b0e6c1524a5d892a13ac1e1801f09da106252dc013083523160dd88c494af14ec34d40238322008a521c2a7261128d61548a5c83530bc4548407f835201fa519c46f28b102c618080b094430c1468e4a17a2964c5a4ffc15f02b217ba4f7c2bd1369268e12982551dfd23d6055818c90df0f4c1e29086885f10bc43748419346210447a49a3a1de43d421f8f16929b268c777842120dd24764a6891c90ef004c43b486f886a21ba4edc9db078a0f4488b49dba1e60f5487749a3883a10dc77a40258e3a0092398c2b71445020e0418731042d214e213885321d925361e883d520ed24a615d8a88924f2d6c59882bb141924961588b04924730e41788abc8baf4dec2eb4921856a30da156c2af055a29ba3acc7590b09247e83483d320b5247684c83d320e52466064818c920f0adc28089068447088c16c49179232245a483c2b7120e290248ccb2105de0b84595491795322a1c544491584420b5a488c1950d42276a487c06f10f5242e1708c0290ef141443b4851a40221449088800818f031c3b8490785c221f2482c5050d352136426869a811b02341df48ff909e08ba47ec5d5235917262e4826891f7158420d48f787923a12477c195063123b6a30928491d718e434d48e9a88e19b2073c0e501ce00a2470d42715b62b9a46ece79071a431246dc8db03c607747aa48db9c46075c71e48d991b2236c7cb81e31cf9236e0f281e91c4523668338f7b03ce398246bc441085a4292189c6a5062523561ba8f9c91a338fc0eb8e24919f471473148cd9f06424c0f38e6891974b948d048c783c6075c72148c5808a47b2461c79f262e07f2460c4f309f6185484448899112290c15c8a5a917f39cc82d810d1e01128609c84a0917b3e5473d81e7219122ee20b837091730b54064822e916f0b7409b880f05b122d68bf80ea91671a949ed43e196e2285c59d8b5d16ca0aec1f048b1802e0d92457d4610bed229e48988a705560acc52748a7914e224a307c60f0a7d22b67f78f7d03b641d2455c1df03ca3d5a454c1d7204d229e15e82b914412296183818c91471aa42d98693196d1c4e34786990b650ece0f085290e260eca450c68b1345227e1488a350525226e8bf936a913308c42fd4897891e0b22448d4191c51223e27484f50bed2236a02901091170af415b8ac291130af415b8c20910f004c01448858612106c30885cf2701220e5008a07055e2852440cfc103d238b243fc52f0c2921f628089fe90f751842e7826890f3184414948778afa106a43ac6a30c4d21ce28b851b27ba3f42438c37108b921be4208f4690d314c4a34484f860e1a6c844884e90cb1a44432436fa0ee39bc1b7907c90cb15f430848638b9a478a430d34513f229b242fc64506c521762ea81cc90b7333c1154859a3da074a42bc2810d35158e8bf8562820340f4080485590aa3e9421f8faa90ab10f42208fca90a710f4400485190021104900484f8c7e106a426d2710c1e106a425d2b31221212606391e2908f211c21e843f20f1211e83984412135211621d8ef89087110421f90ee908310dc21c843321f120fe29a83608c231844306841a907b04e4252483b8af61a6a41bc47d26dd20d647990f2906338b47e083871f4518762e986468c3320c430c90d10c36431230cc6190c3a431a418d06b20ce185c831482f80261aa40718668905714ec559482983a604c4247818c904f0614412c17f02c5208e4118e25071a3e9a411c37f070238c2410c15f02b20632364c6c9028d207e7a982ca903b41ac12c8eec9037138c164425184a23e6a40cc819103624c406c892a9037034c06b894c903324f44c480d112ad0a8661682a117c5205e2b382cb059214bca1445198a3200cc5cd48158a2a14647a64445888a118a408c259218d203e2e7822a901b50f418c413b8276202e09b8028901322549d1464f8ea6193c75f4115860203e408a4079843601e2403d29b245a463a402c0a1040d175602c805503190bde0c291bb22ae165c1f540cd819a175417b450b8a16458a401c2452121200640088031e7210ec78a48038846109478f48019e663d1a3ffc54d057a18923f9c2592889128e1e083bf0af6128a3f6c51503651f9e34e93608fcb034c23e93d08efb0654170877d24251ee601c80728f53479c2fb479d8a561c0a3ccc1e51a991e2e2048a7105c628f22e1c70922d635b210cc5c304311dfe27685648ef700bc0ec8d688e8f16ec6aa473ba40e0a4a399d2390416481a394c20d0ad11c5627a85fc8df34c743da46b7883a1a1e1c2891a8cff14c41b242b18cfe0ac41558a428cff28241568b2c80070b3c0014005806a0012338c44d0f75198e3318ad08cd70c1c355863b0a69198e9da8ab88a032de44f782e313e100763f687450fd61e1c00e4079857e14046a5828f0d1201e2330cf7704b23ba22f7c0392059))))) (q (q (q (ReplayFast.packedGroup 6 0x11ee15d8a89166611ec59a410d97b622fc086884787a63c3a3f6ca07142a27b44598a0485170834357886f123a2f3448f80890eee01bc977828b1e8a472c1e18d1917c2480c44a840f13fd0a2e5e6806f10de022448e877723ae1abc97781dd09a2247c2d7846b041a1584242828b11da2f843f6860d1a522de420783e116b64d5c42947ed8d5e23b443f8847116e17341e1840f240627fa145cbcd123a21bc0ee846b0026168c118826b121e17642fb841b1a5219242b68b7910a60a2c3f683d31ef9214e5ad896b16624f1c5aa48478d5e004c27984fb1e8a4d3c5cd4657a3c6103a32ac6572142195484c48459c261104756461f908e3bbc4228efe82bb004c354815c851b1f6c14688828a7f095c52044118d2214fa14dc7d50c3d0a6614d829910a50d1e72483d3238a2342145c411211907760ee828b068d07760ee81b888db41d473181e71ef907760ee820b163a14e4236486984164c5a0eec28b0b460eb40ee8347875a083410587db14f60d1c23688c683bb07747e38e1b177914e614583ac83bb07748498e69212a3fcc838852927ca0e1c2ab86f91f0514be048808f0bad0cae9d3809285171abc8c68e0117b20a2a148cb55141a11dc5ad428b841a082c195828b262e0e9c1988a7a8517083419584cd04161f6c1a386af09b605f4145829111751336493944108120af461b4291841a0cac44187db0d5e136c0be828b04360a44297936704160d1c19c91e30462463400985a30a3a139c20d86490ada1334100853910d2271c3f6c51525ca1fb2434ca0f08fa11c45b145398a720f4c8e28e0d08423a1a266c92711b614e460482b915b50cae105832b0a662c7498b83a708da2f52195c6af09b606040bd918d09a616bc106832b03462f8c9d68869082609ac28e866525de13340dc891f129a2de45348c0897c70cac35784d309b606042d788ed17c321bc044877723fd21a6135832b0d5e136c0be8869034605fca219227237a21ba195c6af09b606040be918d09a616bc1068bdd17c209ac1958371117617341aa828b10fe475a195c1b906562b6a5f0c6af09a6463426385af09b606045ee817d02f608345f0849510dd2f8620784650d22247c16e89fe97bb51842734bdb9cfe0f4c73949ef97b60adc4f74bdb926e0ae44a24bd5836a159a5e9d0c7214e10a485e47598eb2024a266c013099a213c1468614979f09946b9826a85370a6c42940e581ca13fa3acc0890af9144e289875906752f365e681611239119e3d58466979b13bc437408b950e0f0202bc05701152ade517826a9483194c5e9487da5ca4532437c86f20da41da280c50110fa29441708a4094232adc5084b4d80322d325decb3f141211f45a24bb188ee2b720f4d46b03d10cae195891e941f249c507846f14292eb6357923a9753246c82d4ba5871e3a0a5cdc41b10fe15e25cac00b0ee12e4e1f580a724712cae5958eef087241e25bcce4907a6233a2c0d2ef083514e62c093ee86bf147c90341e9a64e0d741af8539052107769f581dd03d2390a466c59f16f1231e4638ea906fe3a22463c38d070243c20eec1df03ba3aa20f4c1e903ba4072440c8cd110207944634b798152081a5b2c92d12e20aec4b24b5f8d3614d430a4b4d802e05042ea4b41801a5212595c435086e3bfa50bc0c5045d17c698b83a688cf4c6423345eb83b23fb226fc5f109be17aa501ca172431231e0f18ea885370a6c50a829d14050a6e15a829a8f8f19f43e34581918e160229dd4211f15118e8ca915b08c2118c29d9318963b0d1c0e69317039e0414a3445818b0238b240ec81d1ef52c16062822c9227225484b429992260acc14c4aff922e279458e854d142328445fc82e918912a369dc880b05ad248e1958923174116662cc8309059110be21788408b33166403d49ff960a2a346a88c3892230bbc488459993fe1664165825d0592070c00980391bba01cc44b931109c61a2c34888a115fe19b42734b21a4f60f4c7e14b1d922e27942a68ab68b3327fc00981c314be083c165825d059200e46ee88970b312c6621390a4960b302c5464a6b947a15ac5354ae793a224f423b89d693ff2b9c0e18039012627fc5864aff8072070c4ff809295ef16cc5eb93a895eb4ffc9fb4ae794be070c1078ae7074600e46ee80a1040e1a348c6809295cf070c573803d073e024c4ff92d6938b0fc44e24aef883e10e47624ae78592148c6ee820f14be070c0098039091e0284271858d040d1666050926682bb16642d94157807605740ab902c95b72b6c573846f08ee1022573ca4f08e230da56dcc3f149211f46184ad788fa283a568cfb71d8e10b47e24acf8ec2337a370c6e10b652b2e7d58fa3083e3e82561c435083e4292327ca470c9d287e75f84371f19284655b8ac29233087c9e5489f8b3e4ec22dac21b0b6a227a253c139094d229635187f490cb1a5c4324853912622944498aff05522802428c4c7239d0316062891890032144400843f10a5229615e8a1e877b15e41de475ba5e613ec3ad40c9819203144528228930f15e41e14299853228da14dc91305362c72475ca53174e0344563483b8d5a23aa2bcc579107504660688118924b125420a47318e620fec1f889868e63263c1f98bb08df7143c37d42b1924a0ac43988b9c9107229c4418a11156b0aec9c14a1194222ce250fc2a7143d) (q (ReplayFast.packedGroup 6 0x2aa252c17b09490dae1c2836b1d2931b614081ce8ceb078433a486590ca0a4a635c0130d560d1a56fc4b119362b7a335c66b17c1300e6018f8c90b713a4276885a97c30d842428364909338c40878eca88b31164424436986d22192565c77f2509207640e8be11595319e7c783c91f31319631d8c618d5619a240ec81d15950d8e29a836295730e141c18e3094231e7c95e836491eb23d455c82eb1421317e0f281e31d1931762078ed303ae2bd262cced9203210ac8074bfba8964fcc5fd4661a64a43ea120c79307a6198482c8fd104823d32439c87323852c6621e8b1880430f540104c57a0e6132c77c471589d21c5242bc20510ad2ae69dd8ab884474604111409d9d3a0272629ce4f23b23a12626d0fb071a3a3a625c1d7201d023624d808c988738941c78fa6800715c400142238446106a61fc96f0b0625ca427c84f065d17c692085f09877038ca234c378b6215e20b9c173015910463348411068d1d8e47b8e8e8db71d8c36d4c33879a224204ece8f013a3a12552c3d7079a3ca2080c7ab0201215642a8ec088a3328453884511929203e0cc819b12790c1e183880e866f3eec19b8e2a9547473c165447b91262aac5518aa515421a749ac860508f530be90d89f0948b4fa4522495d884e41ba148c95d052130b62ca940287cf0e441f34c29883a3b12613c69d0cb1308e34e83b89017066c8ed80ac83e70b5c0f9880a94af073c29b91d514ad30863f787728cff19fc1d34c1b9c163c340f38ebe8a031404033894e980b431c85e842d1e111ff63fe826a97a30ea498b810c9087010ca07483b849633ec11c42a197a20a82217c46b085d166e15d884286b3166c1ac4829860a20ea40bc1ad1051045e15481168c47147440b4517864a188a1dcc477265d091612283b8800708ec00140078a2e001a425c295109529be53789fe97a30aec5e8435386a630124d1d15520f1207621a941c81bb037416247ed8fda2bd40f38ea68c1b1aac2ae44ff89ea18349c042518376011427f424b903a2b5c12582511d7d092e12582491d9d207640e89a31f16095c75e4ba99ef649ec82d4ae997523dea56bc24d048e093c78849a7876e0fec0ee481190222ba49b28ec692bb25745b18471142925762378ad6929f4f4c4a789a705c2257246ecc1b11b92fbe1f283e70d1a2fba60ec3f3169d2bbe5778fbf08423b3a60dc389071639f260ccf0b1f2a09648664c1386a2166c1f248119e1220447c94c0d87d20f9c2cd8362814f452c98b80a6939b27341fd83f3191127364f383f11399302e21084392185183e3078662910b22144da48c7887e231a4e5c3f707de0fe44e54c0581460faa601cf0104b242ba513ca271125300630380f926510c1e183822697f7316c2a68c5c94e705fc26d42d9843629cc16c4b4d969a46b25fccf01021e39ca5fad0db0f76404a5f7c17f09b127164e289d507e631e245fc8bf13ed2b0e237893e904b0fac17b8824921b2b0c4864b998592225c14943bb899e0eea018c031006a380a548c08f012200a2072c1bb008a0392078c27919b502fe01f914701e202fc16b48f597322e741708a9e814f0f9c1f280a7280509fe2ea827f11e9231e21d8f0087873c4421e90ae86fb22540f983c285ab0df4463418784f609f416a81870319242e5f78bf48cc7198c4858a91059a0ba43314bf7983e31c41778acc97eb09545f8ceb503b2409a5f7c25517d3079c0ed8e4a97cf3e5c7c986171f352f8e0ed8e048c97162c3d340a38146192a557cffd03b239ca508c2df155d183e4ff847914210d661ac860e97c33edc2148fc497ab3dd47a881e11c3d0df61c5837d07123a325e6c20905952ef65d583fb13091fee3cf87fb23292ec612982551e3d2e6e1fd8b6c96f31e7c3fd81fc96cb38fc0ed8e8c96ab1a8c9818874965326b44ab82e113412c760ec8e4e95e3293c54182ef13f9054e0a982c8944f11bc23e8a2694df140423e8a108ba7174c95442d5831a0b545824a69891e0a4a520c9c307f631c2518c3f5185d283e9cb845090733a8c72c8e7b1ca220e474c4a05897212dc54c49979462019c4cb49ef896e12e42558af09217242c611473b8c221cea4d2c207041d25365298b3f00ce26ea426c68b1099249e44a93a305b20b5c2e8932c8de71bcc78548b999ca22e2487cfab1d22076480948e99d1240340ec8fa2909b1a4434b884c9173073c42e88b91189235671a8fcf03c23d923fdd3a3112a1fea468cecb04ae3f3a45fcbb115c50326064822a91774a9c8ad88cc916f0afc2cc480990124b9a2e4d3a30b921062458c54d21d122164d282e112b5214e15c89fc8fdb44cc9078f3508523c6a2c8c6a911d1102e382840b1125032e1e980ca88f700748cb4369876a18421a3c4c90cd10ce619c88d51c490ce61b483811c4d0cbe060925c8517121c26d41e994de10241578a24821b0ce41b3828b021a1abc5eb92a103d20cba19cc10d0d5e16cc2c888a117ae0ce4145820d14f50ce6145810d075a12141d48365001a005c2eb832f841a1f6a187c32f11610a3634e934685170434357886f01122bda0eec9ef16c90436106828b0fb64c9c4418339051a0d1c08687ef26d61dcc586410d83ba121c2af86af0ac21f6c00985af0416221427d84cd110609ac2ec85f7093e038c040866d09521fb4086847b16722a5c594830f27b5) (ReplayFast.packedGroup 6 0xd4e25786148037006c1a943078d2e0c1a2adc0550bfd04de09b8914892b004c0dd80450d5224121f0c29107c11136186890686a700341a9437da3020df202bc53100ad0d1e0098346888b0fec1f98c50884f130432f442587a60f441e2911e872706440c98195126d05c67dc81711d9e109c7df4171884a10fc762411198ee2cec58782eb153101fe70a837f1c1901c66258fa680a31abc37040019e9a23940388051115638640b883931e4a000476e807f1d9d01c62228051115638640b883931e4a01241ce8f4106ce3bfc0888ecf102a01c2222c051115638642228eff03c63b3a222c0511156386476781d900023b721cac02f229a1ebc38383f5159d05c6976805180a205c45d98e1880a33d2c0b88e191d9e00f40288395073e3c947a080131e9a16a41e48f2f01121c2c1ea8f4706da4a9c8bd84e914ba48f479c84451dba11340ed8b60877f0a8c390917a86db0a8c8de417182e21f147a541719e9605c479280411a2a3d3476786f90a7a01741e483d51e5e3d1c044870b02be4c5c101881682e33d2c1bd8ece80a321341b680511c323b3c37c817086db3d340288e190b46082c4348f251d9e0dec7a583d524721e5c7a34051877e3b3c4558f4b092a014476e81db00a63c941b68017001a004c1cf88a11e8218a41484495892a3c941b6803d00e5125601c926b072a21321dfcbb306da1acc792436d9d9e3c7c01b88ab1e96143c2d183bf0df60db21dfcecf11563d2c0f28eff039f08342cc40018002082c49440019e9a24a429981cf04f200041369239003231b40d688ab1c3234542d785b123ae3b3c327802f0a2a4684383872b042e0f4c79c8f1f0a3e2e520bacc3706b505c65ec8f4a80ff0d9c7a6881500920c9401782951a2e344c3d781d90a5622bc8a68171032e156c38380991dc215c40ba807f17810d2611882ca82eb01240178295102a3d341b38071229a1b140cb87070e121d848b5834917b23d2c6b6817525be169c6a0434980923c7c35b8687079a3ce421784711e5e12541a4808907b20efa494c35f109923961e98f1e91574b64426cf1f07a63d32137c41704de00023e2c5a91e990b061c6850f005e078402382c10f8a340a37ccedd03c214a47a686f905f51f1638483fb11c908d611a80008f2f06ec02288df00aa0164410475fa39217ea214c4291346426a214c75f211610a4839475fa2aa1094837471392522a5a34ad2f70e261a540c0868f09b51b266fd86531bed1a5602281bb06120c148c386950592043232acd671bed194632a906b20ca194483441018202105a363c797138d173e87590ff085a3c722e1c8ab1159158e58e8fd48a37004c062822d019204ec93240c98b9e0322230c24b1125117e09d859c886710cc9ae8a84886703449c84385897a117a1b9c6910d16231463643078d1609f4183429d8b7636c2055c84d08c100067bc838520ae0a747f581db0a52000472f86bd20b21c248b582fa80030e1482b800106fe0dcc8258d892099000682c8f79086600cc7758037209600040158013053a3fac1c290570a52076c2878d770b52155c3d687610e5a45dc0fd8d35209a343c1a5904f07b2022438580ab05ee056c2b14433853a3fac1c290570a523de40ed850f20b216a46a243858866412c28f9223070910ce1c283d1078a415427b904e870b3bac1c284331cbe4b648258437230e414a219c3851dd6146c82785c32096147c976917b073a003c00890530866108482a875b20a1170e1e990588a37146c1e2904a8a370a747f580471ef2076477592ed06460d9c1ce904d1a1e414c364876a870b0e1428d8e5f0b860c8c82545c3853a3fac7bc81d90702193c3e2451b870a11261cd86b2870b0a747f5904d00963de477583851cbe07641ba84492096146c38786c7028e34f4829451b8a363de21c2d05925b20e1228dc51b0a2a416228dcf7903fe3baa224c0330a360cec3af871103fd0a762e19057053a082c22490588b873de46ee8e5f03ce00bc14e902b03f6082c10486bd0e0e41648b9857103ea41142d48b3705c60f3a14ec29d20ae170c2d490588b870a7482b8f79262e41341bd8ddd1cbd0dee28781e70d7a0dec2e147178a1e079c1bd804900e10a7614e9239003209a4072936a853b416414e844986be0e161e9904a853b08341658883208107160878437070a00120dbc5290ed61d8438b87110f5a07140db829d089131de63b82f105de2c0a63bca8505da2a2263ac51d0b02139a490c5710ade40d2156d28b212d07a60f48c75055a248263ac89305762e8231ec0130c7931ce1348892904b20948d34ac98d162b22614c6670cca4bbc2b245818cce1994a308580980702448bd4bb1841648e2552c19b015929ce7538af503b23b4a4cdcbb1180522be02381d900e109fe13f885c90fb083416547b18d5216ca1e7c51510f90f2e1e58aa51e320f3c789445988b206320c3ce5d1caa194c72f40c9830e03223d2c4ed09d236b23cbc797086e30a23cbcfa108423b023a3c3290e8d0d3e4cd834e8c2b04948d840c7892e031a1f1c6b1060a51848e783e30b6622bc2fe855f0cca1a6c47186148f0b066423b86050576368223ac0fb08ea508a1a7c485069e1ec453983ea82df1814317840325721e143c387970f4a05bc8c7499b869e1a3434b8485133519fe33f83ac80e300bc03840ab809a))) (q (q (ReplayFast.packedGroup 6 0x2ca320cc3327f9146632082688a0b004c28288fe896b2ae462143619d8e11047e2410586c24e940828924828305040c641778d36002c40a402f805e4f8205bc0330a321c3c36f87070ede09640bb80b7096a4662144c289031925e601f88c7818209449ec48c5a1ca0f348864633a74618ca22dc45b1099163646291ac87ff004c282411383f6044c2c6407580ea0ffa30ac0750c2905be03a816e822b01d408a40b180ea02c2420c07525451e9e03a92ca8d9701d436546fd80ea1bf20bcc07502f11afe03a86be8ddb01d437647a380ea1e9a343c0750f45163e2f985f50b1d16567d783cb04a630522b7ca4f00ce2ce21e1c8c7078510be21788410ade1a1c79d44ff8b2a13fc29b810c9253032432749259042237a20dc51d0e4a106a48ac39124c1241e3908566920b0e0c286833a91fb37646cb415782ae47c2141c28905060432477d1c7231a1abc1074817a556205a347c68f0bf523b61c48c0b1809239692b92a086f3504c05783d303ce1d8a1bbc31f041d0dae5cb837707060daa1bbc8e506f20ddc74648e5974a435a261c397073a130c1d1810c8c9723bc32588e511da2e244bc819b0d4a286457c831900ce1d2c373930f170a0d3c1f98b8091cb23bc32588e5171123be5c38a19171223b44bc88ef17020d3c5c28aa915f123be1fa897891db2df41fc897891cb0ae457c48d79772357c64e46218d4a18840ca468f95961aa434748b58b520dea456c89314022c0c3c28b0889af14cc43c879f02fa121c26b46e581a20e22038c071115902360c2808d232213ec54345c38bde1b9445a947b00e3170c03848b58dca17bca3d88ac8dcb17bc37283d309891b961e9861b8c36075c0f290248c373f340ef8f628307060c3bd45ef8b320c6c0e185ef279205648e7411981a204640c886e4808b011430d451b808a146a457c045142d22ae02288b482eb01140ba40c7808a031a2c0c0450b0109fe022827e913b011463a489b808a30a2055c04501550d8e022836281930114064487b808a226a42bc04510ad218e02288fc909f0114427485f808a295a195c045065521760228b4c877701141dd432f808a0cba42cc04517b920860228820909b01145af483f808a218a40bc0451609055e0228156902b01144c340c5808a03122bcc0450af10ef602283bc8fef011443d47e3808a217a3e5c045107d1f1602288588f3b011442e45d5808a17523c8c045102d191602286448ef7011481645ef808a17ba29ac0450a691dc602287708c8301143204765808a49723adc045274d173602285cc8e4b0114a3040e9808a03a2390c04525dd1bee02291d68d37011434d418d808a063237cc205286511660228458867b0eac19e4687887a1a1a370c651161d1b560e193c88d93064499946c586360b2a35bd2951f32246c85646b38be617d420d46998bb2124a34ac9e507f6253a26ec435086e0002261c593254e2e4a1c4c4c307123c344238f010a3e4882261cf0f07923c121c4c5410712306c78785a91c160e3475f802f108e3c040208a2f0002340c39287091e0645ac26e861709863c221c4c8471e0200f43b288471e0200f469a8f0907123c3c2d488471e0200f475f85151e06149c34a85530c2e459c00046958a4e0c9478788471e021eb476f8d5507920f547828f0b145e004478380008d1f011447646878876000232ac51f22f508ce123823304923aea0b9c0690dd21b540b9929e8c9708345bd459f9872160c61a43ff8606192a19fc59f041d0c269f693f0860b02bc87d42fb88ba0a864f681b381b22802022c1b3008901be1ff9254808b011419f806e83670104037418b8542291453241818a2a1dea022c18b0d3201bc347818109b60e441f5839f073a0d9c34a9149145e288428384eb234e0bec6798305008a06cc6fb8d371b820e541bd430586120c1411882c504950bee6648ce919da335c6638724836701140d986551b7a34cc6c986c9072a0f3a0d9c0450a52142417d87b50e2206cc1e48d2487270e4c9e28c2e80df1a54037465f8cca199c462463f88aa33d2314c6a711dd142e76090211da2461c0ec8e0c828f011c0a386170a15186e2cc831b2059051e1c781468a17478428546158602181c67b448188aa1202285c1e10a151206492801f090117fe6d484de8b4f235c8fd435586aa0dc20cac1951af515be420863f085e10f489c455992ce0fcc59e407f9fba0e3403f4511864a1e721edc3db0ade145a244d31724720ea2241c7270e6a1fda1a1c3090c261f8a14ec52706ee1562109c4c90cd903ae3e687e8802329748bd800f00221d6a070c5152341000e28a8002815f0f2444e9257113a0f5488e8a2f224603ac79580e1028642dc329919b1f62456488880af223207e6096928681d705840208dfc81c30384057911881c322741ea911d145e448c0758041067e466c2638fb1090a122407087cb2221038610980b6815f0f247d88033079222741ea911d145e448c12c84390a22468438786df0f2207e4888925723360a7430d90850686050c07080af098210621a1c36708d61b0c8f191c70896120c08785991d350a7651791230a22468438687cd09be194c85b41f98e1a1f34387803304b216ec0fc829c81d70f2444e8a2f277a1ec48e48a2f224601046e686c3012651e41a186ab0ee22714888842d01d63caa22fc01308bd) (ReplayFast.packedGroup 6 0x14fe2af88fa8a372cac0d64507906a23cc78e843921fd106e2d7841a89e3180445085410c41132e91c94030b65084e2fa8212894f13d427691ad10f1129634e93550cb9055e2528156871f09ac1c744a597660e7c230d1c70b31055e5d9839f007a11848b3826b281e055c96b4461a5b22ecc01e839f1a12459c1c7c61908c108de1c4903b049a08dc7b84147871e051a22ac455072e4b4c00c8cd323c511ee3c386ca87071e94903435f91b617ac730428587061dd43ab890484cf1dbc47541b98bf64d6400041b58d161a4434b92a90ec906b60dc81b5229103a662b84cb12b902f602c9463050a03fc08381ad01d202f423d91850a820d7c3bf865704ce2ee45128989160e2ed44528892835b01645d840e98a3a016439940bd8a66016491c820b233e016429981ad02fa06248c280bd03a60a1401f8a9104ca03a223dc23100b248e4102868f0a66074c14291850471116609691bc865700ac195442d948e31ca1f3c231058d00c601b8030806b00d4019930c87834d1419fc07d0711093e8ea8720844f1a943508cb283f351ec69e8d9506ce23920b8c3f907ee27a2093c551024d05a62529262823f305c1f989a8821304244de89c31206254a084c3f3158a313c4818c5480ef2ee45d18a290b362efa016c0af228100a60208077021251ec2508029239e004c04788968053047c25080410026042403b91671b2a00b40b4875b025e00a402f80a1239e2c341074169802605fc0ce805f152222d4164411f821201dc0209167229200b4274855b023e056c0ce881e823f063495581550b7e09a2084c041229251ec8b3802d00ee09ac0ad84a109da13643458689142d02de11385d3045501de0208093016e0e7c03b40b7821201048b380b68213010469e8d950e161b0c04988df010e021492b914928f6459c1f384e909da0424250811f02fa4daca07833f281e473c242866f05920b6c0b48171049e4f520b8c3e1140a2b7a0b4ce2f122e2afc2ff411f8126021419588ab0272454c26c402d894204240208d95229213ac84b80b7005a047c8bc8aa30471047e5868bef0e6100b605b914909da495c0fc8d951a7a495c25091490a0e13b408484eb212e02dc41383e702e219bc1b38b0d08b205a4758802d023d05c64138a790c9e067c40b40b780fa12843378109094e01048a484eb212e13b492b8d3d1b2a11ac05b81710782121422c84f126b210b48a184bb08f513c655580d314590f0622c825304b20f0452a40b78cde13c4125864f0a36248c60c83d5016d146e18d831d11be024c042851a89e32a845dd8bb71206473c5d044a7a29213b436184188943042425084cf09a2131c0208e012292466c8b38d3d1b2a13ac84b804111464ef463083e50c76024c195808502721cc41188929049512860b08109229213ac84b8507233601048b3925706ce34f46ca81f92392116408f8033005a38cc1e48e2888b300041c48459015e16a41e48ec31c1e0dec79044599e5a3b347a48e171e46095422c411fa12e047c21691251fa2434c75b91452216094c22cc8fd0b8110b605783c90b523ed4881837b1d3d0f061e490ba823f050c84b811f078214fc216825918cd10b629f91990dba1c348d08c66878310b41e08a551cfe3e6486781e71bfd0f0612b91990db21d841e08fb31f9a38cc2e08fac8783095c8cc86dd0e1a1e6a08fc11f07823ef486084a71bb21e6a1e0c0af0b520f0432983c921650f064ec8c9f07e6298463e411f88b2444c7de90c1220a44c475290370aee069412a811f0f360fec1e0445989421eb43db80af124216a422c85270d82154a253d113220a44c42e08ea4894302bc49085a908b20c9429384a11aaa1c0c0d28f6a8943177c2ee89eb19660fcc5308c8c88b30f2488043c18e1245ac38883250a4e154c2ee870082d32ebc1f88bb8821305a42608108827309ac13480c504f608ba084c169229213c48cd804122ce495c69e8e0111be024c38586c3027202141f384d10656116424284a7288e04241e0827b0c9e09a439843c184d6092c398433fa35a074c104940d059505a602081691bfa05a491184ed24ae0cfc24291e8867f4574344920282d3004c92b8041067e04b446f86c3094220f42e88168867f3654044870b05ee209c0b1819d244213ac1e0882521020cfa05bd0d31f32433c73f81e7219602dc1c449e184a60954000424f87aa38ba11ac24f046923fe20b8268916b1b0c10e89e090bf4ddc4d243218642298c1f989428f3b304c5308564816f3e6405b90c08a3f1e7409a885e872322d47778efd072228bc28f8000916b0f4c77e451f8bb2452428f8efb1dda092c13586531776228c2d48bb887230e4447f8a2f00010e4647f83911dea0f5477c801107923bca1c8cebd24ae107c77b839d073e0e4477d8e09116a3bc247fc3d31ddd1c1611885fb0e0a01f400046bf8bce0002340c6bf19fd09de0de87e10d0209da3b7c76f11fe27ca50cc53d00ba1e4250bd2a9179e14bc04880e522ce09aa505c3f30bfd280607d934093cb1994333869a825304a40bc46fda4921bf24e3c6a508fe101a4d1cffb213d261e20b9327207924960ef8f6491ff034c06c8a22883b10748f58e87086e3a823b7c0d301ae2a7a20ece0d1c261074708414783c2051a2ffcb49165e2d44505859b169506ce21989ed03662832059c6530bfe)) (q (ReplayFast.packedGroup 6 0xadc011432f84b60cba09dc13b05b90bee20582fb00010e66193807c837319240dc43418b62106a188c2f10dc90aa603e881907210a761da84c6847f190c1d5412b929a04a6094806d00d624f2094c96b00d2283208cc3f90cc5035628e8495240d03460db851d25d60432064c4970df501ce4f8885313d9013e01c807b0746471c52f81c300e6083c0508093009e208496b408b8efe0d6c04540b186360322011c02314262d6458580d701a2179c32485fb000234244b7819705221a749b68b6108fa02c486383991d0102c60688b5900462c2c2f38a1301ae192417882ed152a2cdc18f85fb00c70c9c000402381a2284c5ac8023152a018c06a8b1b0522178423e860701620aa45b384730c5e129206ac06311c603545938473076e03444718b3712de284c0cb8b590fa61d243df81c10521035601185d31529018e0118a9501a2018c59b82e3164e174c0118a9500c60a4458d80d1166e1a844b78a13032e2d642f0847d0162195c25c8b670bd608fc08c406381a225bc509819716b20a4423e8063164e0bfc06a88e3163603e4154860726de1f74104829d02f103560118a95052204ac5b380b111c62c6a058c0d112de284c0cb8b591466033c096406394262d640118a95052211f406885e10d3a0c34118896f032e21ac43382cd041201e41798afb16361cfc1818099146603e41548607016212e406780d526de018c09687dd0d7204a45b340238046284c5ac80d1166e0d045938311024a22545b3434181a2284c5ac8341166d0e6624285ea81a3034459b8a1316b22dbc8e48a9501a625bc14883b70d4a11f41d082c9080e166c1cc85eb16c250dc60e43a194262d6406883b7052211f40d6839994262d640688b3716de472454a83b7052211f435280d3080e166c2f58119890a2d82068cb6f23922a54011c96f04122bec04c8303063e0a5414880d11616238c58d8a1301f22d6423e939b00462dbc0408b6681a308c4148896f04122bec04c8303063e0a5450980d108e62d6423e808116ce0fcc0928023169e046407d85eb069e2d82068cb0b01a2050c382434182460c4214ec09915f50a160cc8a0f1af502e609292c701721bbc3398795092109be00680170392175a11ac36700f64a820dbc51d11362ac201dc90d17a500de03d8fd1006e17bc850403780762b5c1b3826f21fe00dc8a283a30a0e49ea01dc037228a0e8487f81c307a21dcc8a14037806e17bc85081e504de43fc1b385290a4e40a48859205073200044e0913e806f17bc85081e504de43fc4398367006e00044e083410c0244fc38383f107321d846ee910b19be40a201bc54104de43fc01b85ef21420d9c90290290076442c1cc913f088a0a143cc93e30462261c11a403ba40a40a42f790a103ca09bc87f803710e60d9c02581b70f4200ec384916b07e209ca01dc5ef214209bc87f803b1b0208c48bc823484df17bc8508367073e36241d0913f088a442c8a2869103ca0a743d687b50ec21cb438883410002481481487bb0ce22b4c225826f22691a9e22282908d231454736468f9c06110471a4229979e08a233ac2311075177664d85dc8a27030495244b985523002255c2a90d9110ce2b88512878b2fc446a42fb88660bea065c0cb21720f1485644738972472425c84ab08e61a3c25b89730cea0fe45a34675a5ba2dbc1f0834f0ce91a3e25584b912d64b7455944b18d1e0c7a255c4b116ba12ac5b544b1896e12c45ab468f833a04d419381628ceb0fc45a944b98972281454784bd16b912e633a84b3097202045ab4675951e12ac0408a9286a72cc45038b3516660d4c33d84108cbb181400e46578fb60b240d6430f89e60c3a2eac35b0e7506be12d80c1060e06ba193c16115461fbc01f832702b6058426c868b239e004c0aa80e70baa2e62321c029075115e68e781528a23194c17c44fba042094ca1844ad89f621fc2bc4445a566212c0d6441188e228020c1c17d03050e560d38510818f0fe4222401f8d12031a007c00f003d089e3538226805f00dc017401b8032006a1bac0130821077e1ba8394836f077c0db41af835e213a16cc07905b10b6e03c82da877f01041df416f895a05ba310c1e70ce9186e10d8a8c898b186c26240c78d26031a2c0c51d0b01088e009822283e7004c0f9417182e2290225ac4b5106111ee23d8621088201c223dc9a308f607944924621872218840f281df1d71188676581d71db1108e3108f431e36108c79a4621a1ee10f453a460183ca35641a0448b915e09a223dc8a91f9d0a461488971041a2e6a148c29116da0fec4b84291967221b4357897105222a5c8e48b7108f627ec17681331126190c98283f307f22d445a285930a7e16ca23dc971033647245b886a1062e1d3c3a286af033e480c9318b5b16d212a43178b2507e60fe41e48b51168a122c1a7840316c50a461488b71097a2ce417786a112e251343a786f716b6054450a429196720bf44b8819b12e221b41f983f904162d445a28b5b15fa0d3ca388c3b01322d8c1488a150df603ec3008619097e2da4092847b14011866a33839728e517ae509896f00d22d0a2efc06d128517764f78adf15c90c4646482ef24fa0c422e9c13304360b5a0b2cb2502ca201a00fc01f1009174669e810c8b83246c2bbc1ad086e0e42286c24d048e211a142c50d0509154e0cd81971499) (ReplayFast.packedGroup 6 0x14749e491c90bed02e600985b1011603f426940ad80262a1a015c13d017203a404591c70b3251cc51783a70abe004c06a834101a20c3c049802b0596097436182c90a3a441c0be886910ca1db414988df14220da42b6823113ea063c2d18367052a17642a080ad06a619244748283164104f604591c7002614743bf82cb059209742ea817d0279035606a808b238d03560b5851d25d6022c16582c90be606040db87ab0f3e184c41980d4836f02042094181859205ac04586ab09a6199407482cb036e1bec14080130be614fc2b6851d25d6136c0bd87a907fe168c8ca823113ea19242cc836701720a542ec8bd90eb200ac141822303010a0e10086c7045b1454465422395b6302427888be83031adc1e98bf91ce63e340c08ffc82d7004c05640d18116147406882c881fb14742b3852d1e8a160444740e98a3a2c4404587290ad21abc990862281c7147456587150bfa4a2c281834081a30d0c51a40b980264724056c51d111e35e41a08564811b03a41c84035806a3b02045c08b0ad2022c8e587150a5a13e47a284f5113a14cc046825d0af1023604591cb0a6603f2045c0130a3a0bfc045808d0d5613640bf80ad240e217a056c0e30cd9023604582ff002614741698ab10bee46746bc82c9161a498c2e385c511be05f418584a68117022c17f801307460e7428e81b70abe08b426791c90cca380446f820b0996043416482cb123221da045c3af05fe121400983a3072e0e74235851d0bb2150404584a9099e13440db808d0abe082c431810d01a20a5416482cb044616bc1a081750e4a216424f8283097e0e4c0c68095074202e405686d10d9a1b9c3ec87950c4a0f0408d923702d6324c9488aea878329ac53b8a7d091a27f21d0c39307420f044a240b986a6019c1e7856f14fa28fc4fe82e101710f3e31293790fba102451d8a4b16e629221a9c2910c4a4de43ee8a890f121d141a943c1874227744da895b110a303c07d82fd0df90e8631293790fba26c44cf87450ad5022e2428013072e147404483a123921aac36184d919ea05ec0bf84a32102022a1d0cab11af218648d3432f939a0c841f883fb057626aa143c28704c50bfe24291cf036e16bc1f142d387460e7428e8ab10bee467435784ff0e4908b66bc83408283065c07740bd82820bfc2768c65239202f4361822c817b319427693bd15920b4c8e480bd11be518a17fc4ed18ca4ef456482cb05a714cc8e48209105248e48ee885d0032016418d8bca851f0afc8ee414185a6050413440bd851e220c05e42d398ca16fc27691c90d8608a4116940d02834724700412786ce049c29991cb2392082c8ee81411c0250320a0c367024e14cc8e585af041a1aa410591dd2472040c00c82750eca0b2c564828e824f0d9c0a085af00263d1410681270682160428e8f4500261aa416582c904ba135a093c1270b5e0d9c7a2820d2392050466986a90c9209d42ae866f25da1b0c700909705fe0b4a195ce9d0ec50bfe1b3807b0b461064268815304f60cac0659413065e29cc17f432f87f22ca217fc3350b9e40bc1e742f1881228f417089f685a714641614141824e0d9c03d85d0824f16bc093855506ce4bb41988ac90d524bb40868cd31e8a1aec34d86392392083416482cb028205fc46f909719ce2c020a0c53125da04340a0818503121f8c149846513be0cbc2e4414190f609a409c821d0eb605020b6c2bf0915049e2aa83671e8a004c1a0853125da0cc207ed187258a043204dc0fd0136020424a40fd81362ee40118c9d0566101c07e86ad08362b8464b812513aa064c536886100fa124403382c707820b94603863b092608249458acb0c66192c1818099108203ec64888f903fa1a6c2f785a1024e316a07ec41b15c2026c5dc8c9f05e20f04536409b813605b464880fd193a008c153860706020e8464f869d0462275420d8ae103262424536806708ee1ad43fa8097261e149c2a48c070dc61cd43c18795241a113c1088d630f1a18b464b86870ae648c20b6ca6d004605b461a91c7004627540338c9d01360a9c1d08c9f0d3a106c570819308d612145fd93308137008c5f28a6d02da238c61a409782460bfc15e80670d3a064c30280fb08ee4c3c3fa87b307721a0437185510a8e15242ed809701361cf43d385170aea0b4a1d0cc9d004629b40b682bd186a0e845f280f90602008c0b68c3513aa019c20d8ae1032651b48e38c9708d6271409288bb0d02026432543a1857e0e8224ac41b11ae17ec03e88610001106e20d8407880e30d220dc9d5083608248e48c9f13aa192c8e38df514da11ac6488c9d032e03ec011869d057a0c7c033923707721b8c46b87270e6a0afc13b8be4892301f44308390888b0af40114407804629b40b6c445080e2b844ea8067056e066c8e48c9f0d420c643a5874f0dce1d1408d83f308d631e4248816d0132192c8e48c9f033e0a8c26a914b192e12a41d7922e89230adc4ea840715c2472464f86a100ce202a222c9d501f632441fc89c5069e316a203c2b7080e1b4c3a681951939101e4ea840708370fe462d440793aa066c077864b00ce2a9404d8c79254e0d1415b834f19220a1464e40ef813203ba1d0c3a1080e0c7c61a4407861a083a1d0c3a1041230d21d0d42b180e29b41d089d523922b84536823105c2008c0338e6100f6055c1b38ba88743)))) (q (q (q (ReplayFast.packedGroup 6 0x143c2848f9880df01f41b4404398de032460f86a501b22b34031809b14b229ec99f80d30b361244037839118c603e45ef934d23462ffc9ec8cf905c21df4021905b087641aa064c0d901922b3206ccc6f14b21114637809b00c6296499f91c918e217840d68487063e307c0cc8da101b2181c17182ed17be2ffc9a68baa81b3026c2f08a59062606646d087490cf61efc25b87e680c703646388081024a018c60f412594b231bc06c8c7123922b340408c69024a026c25780d303220a546bd874f0dee052a06cca5901b2307c99f823c81b3026c25b8a5901b20a540cc86a106321d2c3a487bf046e31bc99f811703822f7c2e98bfe847b296406c809b057e31bc4df802317be1a742f0819700ce12e206cc0d9159a026c8e48c7114b22eac2fd832704b103665d580d905d6032460f40d981362eac06c8143067d08de0cc86a10c920c345fb83170e9e1bdc566809b02a312ec0a84233882e10a2109c84304d5055e1fb8022828f3e640a3815728920e220abc0291f26051c9628f9b0872055c711810f0716294a0a3cbd90052055c1d58213145e30840a3421387aa3e520a3cf9b029200a47c981571c460e241c781470fe23d548df8f70834f0c9c27741498292055c0d341d18e1600a41b64149a19e05248678e7d1f2e010405783d500521c2c86490c502c200448b38389217e09c486841a9821e0e220d3d0cf02930f4c855413b802600e409d4141828205245d9418b83160fcc4ca414982821abc1cf918d038617a20a0c20d0d5e01ec0a08149074612142d986f90b86070c2ff8af707e6077443741498d5e463436a41418d5e2f5c261839b022b441c0bf908080e701cc445871281d746dc127870d09ca03aa064c11500c726fc6348b4300c631c48e48acd041205242598b7f14b2472456681410d9e1bc49eb809a80c731bc6348b43137e19240648acd04120c7c52c8b7f052a069c5ef82bf1756178c04d85fb01ae018a0d3c067032e03e40de92b50e721ba499f811a819331bc5a189bf032605240d38bab11c629641048bdf16fe0c0407c81bd256a026406441a7832618bc34e81a9013505260928c69022b045409181d0822b2d0c0d389bf0132026c1098193022a2eac06c81490dea1b4c0a08a58822b26fc0c988e318de29645ef847d01a6019c08a4213810231c417481d1912a2ffa0d3c20916fd040635582130cdd038611b82330722094c11e8f6e81a30f4ca0483d11f9213dc76640c98e6e1b2a02ecaef15a1012e2d38388803f17bc02382d31daa03240f3804b003e01748ee820b01a1017621782810f560d5437d80d0803f456c00f940d063a0b2a00fc53d0ab6074402e882b22b60dc4217869b003e503436240c986723a4470684391d11012e55684dd1025011e0dd804703b20d8406481a7048a012ca178001006643d4283837100f60d9c1cd81010532240421680e108de1c1c3b08bf485330dc4283842f0f1e0f24871404b837607640d3824510e6076c0258f1b039e013a080c23102020f72127c6530459012e2838371087200cc556804b082e0a9482390d50b7a093c38383950ae240c2025c04b08924352025c52b0096112c12787070ec215541a6424f8a0e46dc48042459d123abc48741a790e6076c0ec81a7037617bc2858a73005e3a344878e8f08aa10fc7418e8b0a56012c12285690efe0d9c127844b0531093e20b8d291cae101c742424583b2076c7468e8f0b5e16c42e682451a520caa122c1d903b63a342d785b10b9a1154741804b0a56069c0dd844b08ae1bec24b93a31cae16f412282cd064a474c12786470ace15ec1b383db1d090c9609382998f7639cc3b58711236d091619282450ae2158a064c3610376103c28d861f08f60a641e788cf0b5e16c497e80c886c3011c1b081d90bde0ebc22083d31c2d0ebe1e98eb686c306ec1c88299088204341e9803686731374422404786c20f0419c82d30bde0ebc0f0804710e62bd47d38fab10aa3ea422a801307c60d6c68c89e287c73e742958fa906ce069c2d785b10b9a14fc1f18457082e34a47b98f9f080f16f41ed43e39f5205d44f1433985a617bc1d781e110e62bd40d383c11f4e3eac42a8fa908aa15a47ce8339064a14ac243844b08ae4b5437d8769092e4e8c7b985bd0dfe15c47b443c187820f4c7e843c188820f4c7664361a03e0e42064c83f0ee2115c06442d385a60d847d143af8d1e38920ebc1d71c950a6623d8c5d0ad21dfc1e083af05320f3e23d851b0746233a1d7cc5d07820a641c88441075d0f069938417252e478a14cc26b05310ebe23d851b0a760e8c73843a1807a1dea1bdd317247208fa1b4c26707110d4e13d88208687152c2a782908683472412f85fa80a30e5c242805082630284098818c8433503c03e40bb81760862187c27906360c7445c430b807a361217fc2350752259a17dd09f1ce23e2c1bd907e85a7137476084391f550a4e2fb86670cca0d8a141c1ad0722108421c908e84b3035c35f4187a2ea061a111c02f2341061e96d818709bd06dea0f853a831f0c9c8a341818bbe008a0b5c16b0302000412a8e028303094c12b8e3482d70e242c382591c4504f603e82fa81fb2b0c4a240e987f64f9a05cc01302d602e4045851d26ee0d6c2c084e081ab11c423e89dc81a30e9c2b440b98172022c0158a2f0a72070c2d885af0e4a) (ReplayFast.packedGroup 6 0x1cdc393827682130924084811e84930fe41f789551392273c48189aa823304644a7401f852a007a116c22d17460fec4c1422d930608b41fc8b9c845b260c00d83f3173d08ae466820e830301ac0c0403b807604ac0ae4219828e287a0fec2bb0509077e17b870a839b13042584037806e3ada09cc17d027105ce0cb8172839707640ef4105820a0d720e0c2bb138d06ce1df870a82df1a740b74005888200120d7c583149906361fd89a8831327e41fe8818830b19145f040c79396031a0bbd3230551031e063804282eb0f0c379416d8d4616b202bc057066104ee0e5820e8253051c7c64115a81a4772080c1390319037603e8819037103461f889aa81330c0c04c86ec803751c400d8115041a04042c994790ac2157c06e947302ce1abc883817f19ce05dc26383b501a10406015882e803704540808593003615840a0873302190456a3880870985037635780dd0b2616cc00d806f235214e4080c323022903762c985b317b200fc10685930b6615842af81af00de0b2400d91a90e6602e441783a701ba06241ef827081bb01bc1938ce705921d9c1288281053a51ca068c5610556093c3fb82c280174e8c00586fa810f21f4043808b00de121447f408790fa082c1cb808b073a1abc03785af0fee0aac043918704d2121406882c904fa05d419540d1857e0c6c06840878b5e021c06d40d1855609a42b0855f10fe12b446085050f3a4d440b6408780de16c43fb82ab011609a41ce887304620e5c2b08367057e07f4a06827d02ea1e74a098087015b22341e983c92011021e9f381d9141501be037807f864e3802037c08b007e08640b08b0c80d301a40378f8504923e52037c253049a4192034cf191d9214341c84063811601fa01ac0352392333492b86c3228e12fc355812718ca4ef463087710eca18dc84b8063090e01a403788f50412230c163406980d20cd43c982e880d304a41954063999a495c361914706e2018c3278893144a262423f806915a9018e0378ac7174e0b945fe4035a392333492b88df0d56000c332802b006a0d8c1b591c9238e136c037817b0b3a23d201ac6670cca472446f8363024e28bc045823500861b0c8a38267006a3d241e98f1a806b16a41fd8e171e3a3c8c34280d0802700d4001802b024e472435588df0daa018c043882b0d36004c055c2bf04120732009c6370025021e0158003006a472436a806304ba02042fa8127010e083c4d288cd031246f413882c8810f00ac001803523921b5403186ab0be60afc18d8487047e213433284d880c7472446f8299276208fc2434035a3921b548e488df0d5628bc2f985f5000600ac09384db05aa0eb4269817f00c60a4c05680c68007472436a80870d56237c12e826101ba199409d879f0592471c043826111be1aac06e8665027600d4517802f0be61b0c04084190056097411881270c9212140559003076215c40018063045a208a055c48501ba021c12e826111be1aac332813b0f3e17cc3618081083228bc2fa802b0bb2049c011829101561a8c52d81010b2e279422d823514122a2c58985ed167d04ee0e0810790ae1f1201ac08704ba00ac51785f30d86020420c826101ba049c01a84850cca1aac2fa879f27aa008c055830914b6165c4f2845b07f60bfa01ac46304024f545ac803187f625aa017c031005e00d2080c127020a0402055c6ab024e13cc29a835901561214080c23500c6031e06383f11371037604386ab024e040433684f3239e004e12e8013041d021e06e863b024e482c8e485cb0d8608ac2ce818504f2021c9ef91cd1349021e06e920b2392237c31d813b0d86172c11582790b3a021c03e845f0082225408383070056049c3338991102a4654234866b069e06cc112c37927a906ce01181b300fe0fec4b340dd824e037410780dd23921b0c65c88df04490c060f381d918b1089647c82c70f3e230ca018829132103768e486c31972082406e40f1844a03c2174c3f907ee263a09ac9d915523252009c0130269040600981008263004c09842af80261aca155c0130a7d05de0098176854b004c54842998026163a073c01301cd0a06009887884eb004c53440ab802602aa138c01310c9028e00980a284b3004c30d42518026225a127c0130c21002e009800a848b004c26442438026123a11ec3d32151085e0ae814903ce051a001c5a907a641248748fa7000640ca0ebc8950cc506de01f8218834b42142d49086817b02e405e41879c3602e40c38e7103ae38d20c3d421036d035657380d501fa24f20aece2317b6010432a8bdb1cfe39342b881490a1e06941ea83c91cf639d40088a2f005239dc7408e7911ba0ca42dd841f0c2e18ac730815d20061a0c71e415d9d020524287815d04da09e472a8243030e085a0aece7f07a639cc8ad812f847e495a093c12f041a049a097c0b902b9049e0ae882f02ba04bc5ec91c911be4bec10586a90996049c36184bf04ea12a49de8f45046e1dc484b8c2114e604ac195415d9146472436a823d0416057443e8bd0847b1aa410591c9025e12fca3888df24ae46f497d87b109964b0411a832b282615640f380af27a908de5458291165a22cc59141c18b1a0734332940c82c70aac15782908297148c1ba413585960b248e886b2825f19bc05c8590824b067c09a84c101b24a640b140d982c604bc128852e8193)) (q (ReplayFast.packedGroup 6 0x50451889b6802f1994333853506ca005c00683ec821f199c3328089097e472408786c31322472496288df0516093c00187bd063e21bc29a82af05610a2e606817f0515043e18386670cca043c96291c9011233340578660860f199433392c5021e4724044837f071a333447b8c4c84930d0c011410f8a3a241a083ce310b5238ca044c249063e12fc8e48667237a13dc04488df212e2054279928b020e043a124c4bf00260ab2005c00b04910606005818085d3002c174413b801604ea0c4c00b0311010e005804285ff002c4d342fb80160cba04dc00b0135013e005804e8047002c01142f78016154a113c00b044d0b6e005837685ab002c4304077801601da163c00b06410b0e005859e8557002c34a42a980164eaa063c00b018d0a8600589a4853b002c61f429b80162732149c00b13890a1e0058bbc82e3002c0b841578016055a142c00b15fd0a06005873084ff002c3bf427d80160d6a13bc00b241109d6005920684e7002c2b442598016250a11bc00b154d08d60058c108457002c50d4225801630aa10bc00b14fd084e0058b8a841f002c4d9420d8016263a105c00b158107fe0058a2883bf002c5df41db801631120ebc00b171d074600589e6839f002c4f441af801625f20d2c00b179106760058a9c82eb002c5ba416980162faa0b3c00b1499057e0058c3c82a7002c579414b80162a020a0c00b188d049e0058bec8233002c5c84115801632ca088c00b1789043e005822a8213002c1074107850e074a082c2cd25cd036e005809b07e231f2065c653029103160058382814f47242f44087810e002c291860d0d5619a431b909723921b5441980a70752031a043d1c90daa021c9ea808118c218dc84b805a810f002c9de808700461aac8e480810d861dc406283710061031600593bd0d56052c2918c6b00460314243835912d10316005802306a225a2022c0390daa056402240c385aa49ea043cc21064e239c3374071848a15f452d406f82be031202bc00b035e2942028c00b076d006e9ea8653003323545f483c48017002c0a081cf0017083403880510032002c0438166801701bc03880510056006402b855f0ac2006c36188df010e0b249b5867f04d24654309800a80df0b2c038405797b2014200cc051003234f410680c300a201c400c8f4500de00ac09391a700ae0b2c164826904360464065405780ae014400c806f00e200ac58682c9103e0d4c0a9405780a201c400c806f024e02141068f4519a600ac16582c904d2086c13e86fb00ae191a064c32b015a0764a0940c380a216bca3c807100323d14037802b024e083416582c904d24d0c13e86fb0c3a015e02b92dd0231015e0ae80cb0eee05d4095403b820e081a00cc0570032082c98b80c306610066105820d00a2015c03883730df616c4299931708ce477413c923900320034015812728e6136c8c69455081a05ec16b803a80af083402b40c3a5da014202bc07100a200ac09386af28e6136c8c692ed02f605f47a282c905960b6c2d780c90f3e09a406184f700ae00ee331803a819300ac13e86fb0c3a125c08c803a80a3032402886af28e604242d940c980e2083416580db0192014416a944711420eb409385b5041651cc47784a9021e400c11b40db81b601c202dc641015e079c0ed8e41079a38fa028c0c900a208fc11a94710ab2049c028823f019208d4a3886af0b664e845d6805b09a20424801820d020904263cb8c2c820b01c40648127020a023c0ac827f044904160eb810880b751c4a238b0d239e05a40844021804222f2028c071114203241068869020a1abc02885b3001a005c02d8110820b511c35794710f9614d446f81051619044616482cb09c609d412e852307fd0326064802902cd0326038820d0592495c10588df06f6049c02088df00e20834385820b24ae09b4064811100522384165820d11be0104093825914dd04460888259122d03261b385a302ba052410b81470d7a03241d9870922d6155c29291ad200a0f247ff410f8c1e238448b410d82ba079c0a44071821e0434038820d041623bc4418a2f0425043e014810d821e01c4106810d10d204541d48a7a822b043c08688690469043e038820d041602e45ec810d10d2045453d810f066104562f8810f80de0454441407180e200a40878c2128e5043e038827104160e445ec819d262e386c0d281ad021e28340b38ab705410696020812709422454125826b0dc106760388bd90b4600a41c88271035a0cf4087852105f6092c1358439144901c608688690416049c48e8797247246b4274888f1842168c17d83910ffa01c4205844108d901c601782710b46092c038819d1f163dfc7be8f671ef6194c219419d8b46067483c80eb20b506761c0927a80e341dc7c4836f24f500f601e82710282013a01ec271007a01ec6ee907520ee16a41b38f7d078e3fbc03882730f6a1c440ff886f123a13dc1c8403d807a09c46c481a503be353c0a081d107424a9c0ce820e834b0f2496c81a50282008c1858ff11f02076c842403d84e251ec138803d25b20c2c26291670d4d09c61388e631cde0f541e48e6b1cca28bc008870b09ee39c473381430722057432991591c4109c61e98e6e84cf079c807424f8b2e15f2124c2e907ee0fe42f289e682df1a74302841102de00748cb87830b4a0a6a08fc6d10d9a) (ReplayFast.packedGroup 6 0x3ee44181250fb5015e02b82bd035903d6193812c80af10245288057096e44da076c46b054503a623e822481c329444db8aa91881037600888a70596178c850921d2139031e01183fb12c902c618e80b0815b064c0c8801680f31a744b5939b065a258403c8962814b2a3c57189f712ae026c5548adc8147099411c8010813b09341c4408984c60384008408784d20042040caf513c2012a03bc5e109710166125826b0021005e02c80170006251c42880591282005c4958903126d016600b8003128e016406e893c80b30164497825900ee471c4718945125a11ac49984830faa020203bc077112a24d203bc003128e005c495893711921d243df82ef070a096202cc0590006251a02cc017125609642c184bd0412005c1c98937125a24ac12c894503ba15343e38910802f01dc00180590bf624f40088947128a178c00b82590d3e160c25b8659228613044a083f112760d3c49f80fd0cb901de12c83f71271005e00189470c6224d43178941039a005c49e405984b2000c4a3858300b209644718209128a24cc496892f0a9a162c24187c102d901963df8c2680b324f412c83f700b224e41a782c680b309642c1893f002e24d4318805904b21a7c4a285e10cb61fac3ec81dd00ed005e02c82590b0612dc44a894107e2005c49d83f7080624e41a7893e80b324dc171893505da016412c809100ca028c0ea4065826e004202cc25905da00441718935009224bc2c5819f02660bf434f92ab01ea0244047863d048624fc21389330c122504a2f862f07e2100c3d1893b0f1228ac2294049833e04cc16b82dd04421a4c00e92ab040e0164152401d814a0a9200bc2590d3e059449b401580060192008c049045a000c00b81a501364d648e784a9238e11ac44986b105d20a04021834f03be00443029203022218bc201801d184e00541e98779088502161a7817080cb17ec09e4049802e01940248003034a08dc17780850e9e1bdc0a8809a810b000c0d28049046e0bbc350944d010901de302846f26dd01260248065802e07fa024c08705022ad40448003044e224c1a783d902860d9c042819b061a01dc18c874b0fb201245da935908fa1ffc456404983360c643a587d90f0e1b9c23b80fb261e51743c281fd257206ac02480650a860d2c36d91988113021c1408893069e000c5168bc30b362eea043c01705d2010a042c0170419020630382a70a9a21d2031c03900f5004603e801080bb00f4138403584e200f403d401791260fec00b898b0006264c2c1803513124d64237938e806b000c4c9858308d6262449884b726b2070c0b784cf131a480c06e401787f60ba4140834f130900563c187950029004616a81b90349002e2a882488007002c5178003006a002c35584db02fe05f400b91c900fa13840d191c715924ef4008846500b9004604d93a30022193c1f483f1175d017604d83fb013900d69de800300161aac26d817f002e472403e84e1034600d49d1801107d2193c1404035802e000c8e4807d238e00d48ca8297058a0a0a01ac003002e472403e805d006a289c4f088ec806b000c00b800b0d56136c0bf91c900fa204414081b307d1002e8e480170006471c270800b00fa018c01a817701020fec04d40819106146a031d1c90d56005c00191c70346002c361807d00c6141c1b882d3274610541e983dd069e0a02031c1e90cd218dc84b80e88017000c2708085018e02e41d640038052002c00b91c900fa0204001860d0d86021c0318800810f4e8c20a8241090a0a1a031d1c9002e020403e80030c1a1aac03190972826022418f93bd006a012c04389e1072e0f94140408991060b2c207406389e613ac1a340038006022c0058017239201f4040808500c6022419588df12b2504c076831f041200d424480ad06021ebc087c3fb004503b600b8089110603a6165886e80c7005c8e4807d0d5613640bd817f01da0ab49ef859507d20a02001c08b0016021400b91c90d86264431f8cf528da12fc11f800305622472005c081010a005c8e4807d001607e40c480630001020604083f7013502764c489d712ae26b449e831513a1020604d846b002e472404083fb131226ec4e989d712ae121425986a300fa206449e89d105ce0e240c882b5135a0b946a08699134102168e486d4802f027404086ab2392005c6328ac90cd24ef431a810f01d200a446f86c3229217a46108bd9238e1064274808528f209ac09c859908ca0d94097418b84120b22087c6ab0cd218dc040909681d31aac00b8669013a47243618c21282621cc118826904d6485c13c88b7015a0324195802302ae03a200bc09d01021aac8e485f30bea022412286c30026106418f886f002e136c610817f021e0a641f4410f85360a4c163818b05f60aec23e8201232a09dc4624017802e031e08780c6802f022c33286ab00720ea42428535002e093c52d42458bea452204ec0810d56138426c817f0cde19b493985f5011609141838039190e0ef48a4842507520274182883328260b0405643078bea19b41228487080a031a112c09b184a0fd44d641c38bf64d648a1405383b60fec4da403d80c200f401c83330f72014c02783a4811b479421181e50119060e18f82fe812708941f9820e80730e7c01c85ef123a00e48e782fe807300e40c1803903861ee4049804d10410abe0fd81088517))) (q (q (ReplayFast.packedGroup 6 0xc4c08583008a16b43e187d928ba37d44bd404580062604351867d0b1225dc1a791cf12f612a4a2e864b0fae178403240378212000c06f804500220acc03b85e3006e06bc11581970772084c6fa800b008500de022801100ee178c00185fb0b0600da03bc00300ed0116001804500ef04644c08a1d15520fd45c68085170501160748109063e0afc0228077052a000c06f864b0bc211f408e80d301c101de001854d045604640ce80cb02e90116084831f057e000c06f80450a9a06bc115811902ea192c0cb847d00ed011600180df01c60114074c22b07f6005a071c49d0211037e351869d02310116084831f057e000c022898101be2dda022c109063e0af432585e1023a189406787df0e3e07bc0dd804517b202e402340458d6207340d080e3008a1362071c00300324f546bc9097015d038654d894b01bf065c99d40dd80fa016206dcecb1db2076470a40d9835e019c11540d1821e257a065d39b0c95024e049827f017205840aa815b2576028c345868901b24aa4114409381c6024a064c58302e1031e00781088037006c80140bd8a9a47da03ec07d064e47242fd8092816f002c4b340a180960b6a04bc2a5016e06d41374093807e45e4051400b80060d9c13980970016024c0358343052202f401080a1002e07744b9847f03324de42f0812a8143028400540bd81261a8c035800304120c7c0a488e3052a028400b897312c2257c23f86070b1618543268b5481430ff4049400b86ce01ec05080bd04e63acc04b800b018e000c064858313d50326050809700160ff4063c29103a2085c0cb8209063e238c0eb829502d203e408f80ee817b002c06340a180160a4404b836700f6000c01080a1056e09c416480bd068605c40ae82ef05c6054c2e98234817b0d9c03d800b0522008405082b704e20b2404b81990006089c139880d0376032c05e80c881970adc0cc83190e961b9c23a8bc6817b3acc3cf825d02ba194c75a40a1802e0ff410b400b86ce01ec139800b01423ad405e82711d6638c4068810900420b240fd80db0196005c00180dc81b709b4352827108fe07040cc872f1af61c1c3a5872d0e561b9c3ec88030236189c72d80f70c0609e40e38e4681a3002c1b3827300f602f41388eb301423ad404b8003057e0574329820901be034406d8197039e25cc079898081bf005c06ec3fd0295036e005847f01a203e499d811b0cee1a8c3718119039e1c9c3f081bd0045034609383fd1339028605080bd852a060a050c5d90016025c118836700f609cc138826104ba3acc7188e151cb6145401980b523421c3c36f80bd01423aa205ec47908fe037a050c36704e601ec04b815d08d602841fc80168143002c31287df0ea21f741b3807b1c2a028405e8ad9004102f67188e15006608c4759851523421c343a0830d05e60b3c72940a18dd20d9c03d8271015a034c0ca811b02e6008407c82bf1331025e1b3807b000609cc0088097017a002c050815d04aa38c205ec097000602f4064c11507fa27aa05ec36700f6057405e80c786860fe40e840bd86ce000c03d82731d66194c050c5fb1d69025e035815680db2784468406b80d601b400b40938302008a02bcc5f08d9012e00182090096015c04984850d8633d49b588df1af2223c045802900720ea48e0889f17c2081ca3c914b12260bfc00182ab123e0e244158b19077608f48654093890a008404585d9005200e4001809b014a1334314874b0e921e1c3df83a9068a11441778583097a15fa02bc091011e067c001804b111e022c1048029090a00e41d491c114320a84466868d030a056426c404b8096082401484850006024c04d808f01220bfc02b832702c2017432891f907c204d45384093809608242428029011e024417f8057064e058411980a280970824014848500720d9c00186c326d6016440f82cb059223341349343082e024c0258a73122d024e04d89ff0d6e160c06d40578072016440f82cb0592094440d8269043a0284443880500be044c1cb852280a70b2c072881e80a303fc08182a4807702f413a4021804200ec1fb818c8077008402183f9041d008600180c7004200ec1a7805100a60384624405395b60fec4da89b1002e26bc4d685e102dd0146107814103b60bdc04d85e100a100ee04b8092803f007c02c40218006015c010803b069e014a054c04f06460322029c0c700a603448ca840101520b1c15e80e90516089406980dc81d3254410583f51575037625b85e10bf2111c2a68781041e1b5c375806709f9034632b80a981d20b1a04bc3fb01a100ee02b8021000600ea028c0c7041e01440b3814102be019c611403b80a6031c56d803b0cae15340708583227609fc27380dd227e04fc2f08bf3135a234c55e8409012e30c201dc393013601440b3820b02820a340af40218212015c01c84850006031c36188df00524dac44a8021099e134401d82c301f60ea444f80f5229602a446694791176126c14483ba81f709fc04591e300b2207c539403b8052042401c803b04fa022c1cb8059254e207c8d380c880770ea49ea889f0406280c8ad849b093249e401d8088804300e4361936b0052121400180c701f60aac01040fb821209fc045839723c64a9c400822481eb0d9490c84f3234e016a076c81f04d5015e02980ed0982000c06380f500ae03ec26080291239) (ReplayFast.packedGroup 6 0x1760198011001a237c055805d005601d202ec023006200cc4ac80110002018403b826104461c3c3ae870722e6004c005800d010249ec6bc82ab0f1a244c493806900ba1072040c061001a008c04082cd2302244c62981e70609020601182850a023a3203bc011001a01d67008268806300cc0088031001a0c9c33c4041a8360422018c0410022003446f8a2f006209a2019c00104620e640068753006600ac0f387e480e30a3c084404583c60112037c02303ca079c138406b807e03946fe40698006131a02ec9db25ea0f2a026c02302ba091c1384045847640fa019c00d00460574129823b1c0d003600685cb00660112006c033001a144c0068bd9006600444f080610001011693a800c806700345ec8023005200cc022825d0a4200041048e1b262e0cf2022c00d17b200cc026800100c2096c18680290462008c104830f0032015c9ea801b11c210e4397870d0f9a1d0426f82f90c2e050c38580ae8067011412e825b021207ec010800d005208c45ec800100c2207c011801900ae4f5447083b1087200cc39785710e0e1c3c8b986df25fe07d40048dd0808b003402685211806003402685210b9604240118bd90002386c10280290e160114038853d06790116006800117b2008c026852104be386c014806100420114478915b06790136011800d17b2000470d8041118e0162022c50100d5007e1138318802b06a40ae400d802a004402280b904fe0034062804d00b2024c05f8674801b000400a800d00222f34011835f04aa061a00ac045002a01bc0118273003e46fc1d3401f8462011405c801504b60004037801f001649ec03a802310e6088c38687cd0e0e45cc00681fb00ba243c03487e909ca16ec03b92e7059a07d42b1407780463a1c0ec900a80eb011405c80150462096c000806f003e003410e821f043609ec13c82bf001649ec001805d004609f400f89ff012200740cf81010262455c054805e802b01bc02280b9002a09aa037c00d009609cc022406b82ba113413840618046043202bc02300e90116022800100ae062c00640578046011413c8049a7aa0f4c03c4045801a012402280c1012e451a024c0230462015c12f8061000201240618023110215dc21b81e503c63852030c05704be08c4006802300c2000402481bf0406456c9478809004606fc024927b011a1e5c0e9865f00d601bc152406b898e1b0c3054061801a008c00081bf039208741528023001a2364005821b04120284001866280af09ac011800112f206fa006c2db00ae01ac0068061017235ac008802313c2266c1c484410b0e0002030c2db00ee020416d805700d60034008802300c2094c03a800080ef0b6c02b806b001a0044011807700ae0b6c035800d00c101ae02b82db00d603040c740818682520a03cc07903b2099a03cc02316c901de485800080d70b6c084830f00ae0044011806b017227844cd800b0712246c3f9858680d70b6c084830f00ae0044011800b00c2094c035891b00eb036c0f38be280d713ec00040618046400c000400d8022033413c885b25d602040609179001a03c202bc2db04ba21cc12d823100460424005830d057e0c3c11180010e1a1d0402b8061028601d4035927a80eb008c487805d0a2201a202bc2db0462097412d800b02120c3415f830f0002015c13f802310e6088c38687410f9a0c6c01780370606007c93d88e9121e017403487e901d6194c2dc85b70b760bd417c84df059a02b409186a325ce22bc03a88711e2a0254085817880d3008c034406185b6097412d8109057e0c3c000802300c201ae4048a7280c30b6c118825d04b6002c084830d057e0c3c000805704e60e5c13f802310e6088c386874124f6026c487805d00c20b3417a865321b23a3c0e5901080c3042415f806080d33a3c0ec901080c31b0c117405d80462aba02bc02310e6088c38687410f9a00bc80193d50036006417a82cd25ce1fb493d80eb09be4fe4458404d81160372022c02300220114138839104a6416c0a4838711b22ba42e080d7085610f438b906100d2417c240905c8093008c02b4045848e0272018cdfd0fde039a011c0010046018403d805d00721182011c2950f723774026831f052a008408482a105720adc14f869704de28da00ac093036d00060118031008a012400088e3019601ac0018077002a043c18f829500460a44351894912c20734303896d106e4cd48cb4015802a008a03bc023052202dc018802280d7032c0008049010a01ac0018045015a01e404c8b5d00ee0a4204cc5d911c60a442f0847d01a62c7c25586e30e6a4ba41088c2104d101e6471831f052a12a414880d100f237d406c4079852201e418f88e3052a008c58a91c70c0e03e4351846b0096045c9e89165006e1fac3ef857f028a026206cc0230d4617b40698d41162d034601186a3163e17b45ae40cb8046000c00a8583004502de2f0801587f625ca000c049002a000c20580850ebe004402280231842000406b8030810b473c024407780460fec2c1807880d7008c1fd80b680930424087800312e60114010829105760664011882d0e921efc035829d08e60d5c3fc896300920042035c02112e625249c3896a80cb0afc0084045821e005a01bc0d1008a00dc1fd81d6808b25fc01bc037008a0fec06c4045821200dc06c86a30a9a01ac00b8975057a)) (q (ReplayFast.packedGroup 6 0x9cc003400380060c7c008800317b20bfc01983d3007d000e008804f00fe004413e8bd9000604b484b800c80070044009839700120014015864f002a0f9c02a800102d62f6414a800f08ba0294033800306222762009c009000a0044015864f002a2f6402b881107ce00040b5845d0092019c06a400980222f64002827f04fa002400681cd212d00260088bd9000a00ac04380650d8608bc489800c800b16640048327000900261a4801104fe0abc002802b052a2f642a0804100260b24136879f002e00dc0008021019e47a402680a5013618a43a5874f0e361bdc01c8009004e0094014802d07ae053404140138022008414a8541037600ec1c98001003e50ec01740058022004c01582af000a0e5c02983490592021c0228051003a017c152400586920044015801317b2015c010800110e6472414a854106ce014c16480170136203c416874b0e9e1c6c01c80050f16019c4ec82e31341004e1a482af006e00445ec802b10e6008414a854106ce015c1c980010592011c40f809b105a1d2c3a7871b00720014004cb2900ce0bc2002c025004e0f5c37b83890012161c0128013000a04840a74013871247d401240118022004c18f4011800e004400c91c91132016200cc011000e006c008800700020084157801911b20b7c1388033007a0bac17680310a1215c40fa91730f6e16142a6895b00ce27f2008c023002100561188014802f005c0084037809600da02cc23101b9007600e8036801b0034a094057801a0b4a02ac23116f10136006881c809308c43fd4047a6860042022c21d0021010612d8010807f00347be403d801a3e1a01cc00d03e100ce0068f88806300347b3402f801a07b2016c00d1f2100a60068f70804f00347cc4025801a04a2011c00700460bfc01e402385fe001c0118001001a3e2401483d308d9008e0068007000208c470d88810046050c17f80e5012209c47c38f890722016428481c522ce3df2011c00111b2008401180730fb60adc15c82e115e250ac51f4023801a3e241d6800d0e160f247c0401b807a00660b18020800f004c03d80068027004c0038039238d001e00382310036008c3af80188047001c118807d00260054011864e801f00340074019846201f400c80008037006c6ad80068037006c00382310002008c00cc00d200601b40b5801903c2095c75c4023800617ea00dc007046201f400980150c9e082438a88df235900561878203040a02c2009c349000d003e0239300800f0034008800700c6004c0058001057e11ac00a8043041200dc00793d5020e16a42d591f71486265a007c00b0086082401b858b00020afc14a81bb22b602ac29b800f00aa1c641f58727013e1f844dc4015801a004400380630026000415f80290752456c016401380020054009800b00864f5400180c8802f086c01382d8802b004c04081bb00420a5490d800b001e0aa401240138212012c003400f801a010c0f580bd03d9001e00380008013003400a8f92800f471c2cc800d00220024130825b000e23849ea900307622f5400c81b1086230847174007801200441938007168202aa003c009002200fc193826104b6002c164804104da07cc00380030045001e0068be702523e4c7cd8f71086a001a004c00d0022006c15f831d06360824004825d001e004c00b8aed0a3e00b69fe83d327a9005e00680090022006c12e800f12b212d400b88df0d8602ac9fe93d507622f54167802d00b64f543b683d71c5d00b600693fd005e12d4363833b0eaa1cac05d83368047003428082851c61006e006801100120974007810903f6256425a8017059209b400d8e331c3e380c70e80b5059e15c40fa87230429006e12e801300360244047800d0212067c01193fd282e23341e684591121008e16481090406010409d879080370034280878d06fa01a47d74017801a04a47c9821907123dc400a901a801f28bc004c00f00120572007c00d001e0b4c1d6812a801f00340088147001e0026006801104d238cc7188e2d1c0638d470e86170872194c2b880b309be15143e487cf0fa245cc3a386df0e8638ac00481fb02120c3415f810505e900262b8803703ee07d48b8820900123744010400f84d2003c0fd8109061e0afc470801b0032000c011800d1ec221240de8a38801f00340a38295006e08240108031001e1c743a6802d001a3f347e78fc10ca621240a582d1002d00c69de80a701da031a007c295006e0824007802d81da238400d80190047188430b8a82801f00340a381ed004606ec9de800f014d008e0068fcd03da3f3c7e081bb0ca62124466814b07e2299a006c023005a003401880b9047100c60008023005a0034037804d008a0522011c023005a003405c80a2804700040088031005a008c0358e1a806300b40068088805b00c4019801100020034016802900f2008c024402d806200cc008802d04e6012c038402d80660044006802d064e024457682690026022c0478074805b000403080330022003401188df00ee02ac00982ab0f1a460448989270bba01a441c81e7005900c6018803300220004006800b00ba015c03cc02b00fe09a202bc02327aa01e4470927b086e016c0d3805680bb00cc008800d00ba0c9c576826900260214045c20906360c7415f851e810b0174040c08f012201d608480410592080c09d819f0f21) (ReplayFast.packedGroup 0 0x400180050016001c18f8888800f010c1398001006a02f401e40058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27984 : (runProg 6 (evenMask 217) (s27984,get4 s27984 0) p27984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h72 h76 h82 h84 h86 h88 h94 h104 h106 h112 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3978 u72 72),(R Z7349 u94 94),(R u1 Z3 1)⟩,⟨(R Z1154 u24 24),(R (R Z4923 u76 76) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,(R Z5670 u124 124),Z2083,Z2083⟩,⟨Z3018,(R Z6711 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z213 1),Z4358,Z7662,(R u1 Z213 1)⟩,⟨Z1376,(R Z5055 u76 76),Z1376,Z1376⟩,⟨(R Z2263 u48 48),(R Z5826 u124 124),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u63 Z3241 63),(R Z6838 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4650 u106 106),Z7770,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5223 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,(R Z7118 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z745 79),(R Z4812 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1831 40),(R Z5481 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u38 Z2765 38),(R Z6486 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3715,(R Z7230 u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4066 u76 76),Z7392,(R u65 Z29 65)⟩,⟨Z1267,(R Z4968 u76 76),Z1267,Z1267⟩,⟨Z2140,(R Z5715 u124 124),Z2140,Z2140⟩,⟨Z3093,(R Z6752 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z340 79),(R Z4444 u106 106),(R Z7687 u118 118),(R u79 Z340 79)⟩,⟨Z1400,(R Z5108 u106 106),Z1400,Z1400⟩,⟨(R Z2343 u111 111),(R (R Z5852 u106 106) u124 124),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3268 63),Z6869,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4708,Z7814,(R u15 Z619 15)⟩,⟨Z1659,(R Z5247 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R Z6195 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,Z7137,Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4842 u72 72) u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1860,(R Z5535 u106 106),Z1860,Z1860⟩,⟨Z2855,Z6546,Z2855,Z2855⟩,⟨Z3763,(R Z7251 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4132,Z7577,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1296,(R Z5001 u76 76),Z1296,Z1296⟩,⟨Z2156,Z5742,Z2156,Z2156⟩,⟨(R u127 Z3164 127),Z6771,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R (R Z7721 u94 94) u118 118),(R u65 Z440 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5145,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u112 Z2378 112),Z5931,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,(R Z7043 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z669,(R (R Z4746 u72 72) u76 76),(R Z7849 u118 118),Z669⟩,⟨(R Z1762 u106 106),(R Z5272 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2647,Z6246,Z2647,Z2647⟩,⟨Z3602,Z7166,Z3602,Z3602⟩⟩,⟨⟨Z935,(R (R Z4866 u72 72) u124 124),Z935,Z935⟩,⟨(R Z1920 u102 102),(R Z5575 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6594 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3826,(R Z7284 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z141,(R Z4206 u84 84),(R Z7637 u94 94),Z141⟩,⟨Z1330,(R Z5031 u76 76),Z1330,Z1330⟩,⟨(R Z2236 u111 111),Z5774,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3202,(R Z6818 u94 94),Z3202,Z3202⟩⟩,⟨⟨Z484,Z4550,Z7745,Z484⟩,⟨Z1503,(R Z5175 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z6007,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,(R Z7081 u85 85),Z3420,Z3420⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4771 u72 72) u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1814,(R Z5300 u84 84),Z1814,Z1814⟩,⟨Z2685,(R Z6319 u85 85),Z2685,Z2685⟩,⟨Z3642,(R Z7185 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z980,(R Z4895 u72 72),Z980,Z980⟩,⟨Z2019,Z5627,Z2019,Z2019⟩,⟨Z2977,Z6670,Z2977,Z2977⟩,⟨Z3866,(R Z7306 u85 85),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3998 u72 72),Z7354,(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4927 u76 76) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2107,(R (R Z5691 u106 106) u124 124),Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z6736,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4372,Z7673,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1387,(R Z5062 u84 84),Z1387,Z1387⟩,⟨Z2295,(R Z5835 u124 124),Z2295,Z2295⟩,⟨(R u127 Z3248 127),Z6843,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4661 u106 106),Z7793,(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5229 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),Z6154,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R Z7123 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4819 u72 72) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1835 40),(R (R Z5492 u106 106) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u63 Z2814 63),(R Z6495 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,(R (R Z7236 u82 82) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4076 u76 76),(R Z7397 u118 118),(R u65 Z34 65)⟩,⟨Z1283,(R Z4976 u76 76),Z1283,Z1283⟩,⟨Z2144,Z5727,Z2144,Z2144⟩,⟨Z3097,(R Z6756 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z346 79),Z4458,(R Z7693 u94 94),(R u79 Z346 79)⟩,⟨Z1404,(R Z5113 u124 124),Z1404,Z1404⟩,⟨Z2348,(R Z5860 u124 124),Z2348,Z2348⟩,⟨(R u127 Z3292 127),Z6875,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4730 u124 124),Z7836,(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5256 u84 84) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6210 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,Z7148,Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4849 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1867 u104 104),Z5546,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u40 Z2871 40),Z6554,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3773,(R (R Z7255 u82 82) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,Z7594,(R u1 Z92 1)⟩,⟨Z1300,(R Z5006 u76 76),Z1300,Z1300⟩,⟨Z2162,(R Z5752 u124 124),Z2162,Z2162⟩,⟨Z3177,(R Z6777 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),Z4510,(R Z7727 u94 94),(R u65 Z449 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5151,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,(R Z7049 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4751 u72 72) u84 84),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1787,(R (R Z5285 u84 84) u106 106),Z1787,Z1787⟩,⟨Z2662,Z6262,Z2662,Z2662⟩,⟨Z3615,(R Z7170 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z960,(R Z4878 u72 72),Z960,Z960⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5585,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u113 Z2946 113),Z6611,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3842,(R (R Z7288 u82 82) u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z159,(R Z4242 u84 84),(R (R Z7641 u94 94) u118 118),Z159⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5036 u76 76) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2241 u111 111),Z5780,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6824,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z506 u76 76),Z4580,Z7756,(R Z506 u76 76)⟩,⟨Z1510,Z5180,Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6018,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R Z7105 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4776 u72 72) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1819 40),(R (R Z5305 u84 84) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6342 u85 85) u118 118),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3649,(R (R Z7192 u82 82) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z990,(R Z4902 u72 72),Z990,Z990⟩,⟨(R (R Z2027 u104 104) u111 111),Z5644,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2987,(R Z6683 u118 118),Z2987,Z2987⟩,⟨Z3875,(R Z7330 u118 118),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u72 72),(R Z7360 u118 118),(R u65 Z21 65)⟩,⟨Z1235,(R (R Z4932 u76 76) u84 84),Z1235,Z1235⟩,⟨Z2122,(R Z5705 u124 124),Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6742,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z4410,Z7678,(R u86 (R u70 Z290 70) 86)⟩,⟨Z1392,(R Z5067 u84 84),Z1392,Z1392⟩,⟨Z2319,(R Z5840 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z6847,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z585,Z4674,Z7805,Z585⟩,⟨(R Z1627 u24 24),(R Z5236 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2546 49),(R Z6163 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R Z7127 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4824 u72 72) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1846,Z5507,Z1846,Z1846⟩,⟨(R u127 Z2837 127),(R Z6519 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3730,(R (R Z7242 u82 82) u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4098 u76 76),(R Z7448 u85 85),(R u1 Z39 1)⟩,⟨Z1288,(R Z4981 u76 76),Z1288,Z1288⟩,⟨Z2148,(R Z5732 u106 106),Z2148,Z2148⟩,⟨(R u63 Z3128 63),(R Z6761 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4470,(R Z7701 u94 94),(R u1 Z408 1)⟩,⟨Z1408,(R Z5131 u106 106),Z1408,Z1408⟩,⟨(R u38 Z2356 38),Z5867,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6880,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4737 u72 72) u76 76),(R Z7840 u118 118),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5261 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6219 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3560,Z7158,Z3560,Z3560⟩⟩,⟨⟨(R Z885 u22 22),(R Z4854 u72 72),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u38 Z1873 38),Z5563,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u88 Z2903 88),(R Z6562 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3797,(R Z7269 u82 82),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4164 u106 106),Z7622,(R u65 Z117 65)⟩,⟨Z1304,(R Z5011 u76 76),Z1304,Z1304⟩,⟨Z2214,Z5765,Z2214,Z2214⟩,⟨Z3194,(R Z6789 u85 85),Z3194,Z3194⟩⟩,⟨⟨Z471,Z4524,(R Z7731 u94 94),Z471⟩,⟨Z1470,Z5156,Z1470,Z1470⟩,⟨(R u112 Z2493 112),(R Z5987 u94 94),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3394,Z7058,Z3394,Z3394⟩⟩,⟨⟨(R Z696 u6 6),(R Z4757 u72 72),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1797,(R (R Z5290 u84 84) u124 124),Z1797,Z1797⟩,⟨Z2667,Z6282,Z2667,Z2667⟩,⟨Z3619,(R Z7175 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4883 u72 72) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5600,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u113 Z2955 113),(R Z6622 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3849,(R (R Z7292 u82 82) u118 118),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z165,Z4314,Z7647,Z165⟩,⟨Z1355,(R (R Z5041 u76 76) u106 106),Z1355,Z1355⟩,⟨Z2246,Z5787,Z2246,Z2246⟩,⟨(R (R Z3229 u94 94) u118 118),Z6828,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R Z510 u106 106),Z4628,Z7760,(R Z510 u106 106)⟩,⟨Z1519,Z5186,Z1519,Z1519⟩,⟨(R u113 Z2529 113),Z6027,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,Z7109,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4782 u72 72) u84 84) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1823 40),(R (R Z5312 u84 84) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2707 49),Z6411,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3699,(R (R Z7216 u82 82) u94 94),Z3699,Z3699⟩⟩,⟨⟨(R Z996 u24 24),(R Z4910 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5655,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2991,(R Z6695 u118 118),Z2991,Z2991⟩,⟨Z3880,Z7335,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4042 u72 72) u124 124),Z7385,(R u65 Z25 65)⟩,⟨Z1260,(R (R Z4959 u76 76) u106 106),Z1260,Z1260⟩,⟨(R Z2134 u106 106),(R Z5710 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3086,Z6747,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),Z4424,(R Z7683 u118 118),(R u15 Z308 15)⟩,⟨Z1396,(R Z5072 u84 84),Z1396,Z1396⟩,⟨Z2329,(R (R Z5845 u106 106) u124 124),Z2329,Z2329⟩,⟨(R u127 Z3261 127),Z6859,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z589,Z4692,Z7809,Z589⟩,⟨(R Z1631 u24 24),(R Z5242 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),(R Z6170 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3508,Z7133,Z3508,Z3508⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4831 u72 72) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1853,Z5522,Z1853,Z1853⟩,⟨(R u127 Z2847 127),(R (R Z6527 u94 94) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3737,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4116 u76 76) u124 124),(R Z7485 u85 85),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1292,(R Z4990 u76 76),Z1292,Z1292⟩,⟨Z2152,(R Z5737 u106 106),Z2152,Z2152⟩,⟨(R u127 Z3153 127),Z6766,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4486 u106 106),(R (R Z7710 u94 94) u118 118),(R u1 Z423 1)⟩,⟨Z1412,Z5138,Z1412,Z1412⟩,⟨(R u38 Z2366 38),(R Z5895 u85 85),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3321,(R Z7037 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4741 u72 72) u76 76),Z7845,(R u79 Z657 79)⟩,⟨(R u38 Z1730 38),(R (R Z5266 u84 84) u124 124),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2634 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,Z7162,Z3578,Z3578⟩⟩,⟨⟨(R Z889 u22 22),(R Z4860 u72 72),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1913,(R Z5569 u106 106),Z1913,Z1913⟩,⟨(R u49 Z2917 49),Z6571,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3811,(R Z7279 u82 82),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4186,(R Z7632 u118 118),(R u65 Z128 65)⟩,⟨Z1308,(R Z5018 u76 76),Z1308,Z1308⟩,⟨Z2219,(R Z5769 u106 106),Z2219,Z2219⟩,⟨Z3198,Z6814,Z3198,Z3198⟩⟩,⟨⟨Z478,Z4532,(R Z7739 u118 118),Z478⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5170 u124 124),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z5995,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3412,Z7065,Z3412,Z3412⟩⟩,⟨⟨(R u70 Z706 70),(R Z4762 u72 72),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1808,(R (R Z5295 u84 84) u106 106),Z1808,Z1808⟩,⟨Z2671,Z6290,Z2671,Z2671⟩,⟨Z3635,(R Z7180 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z973,(R (R Z4888 u72 72) u106 106),Z973,Z973⟩,⟨Z1977,Z5607,Z1977,Z1977⟩,⟨Z2965,Z6658,Z2965,Z2965⟩,⟨Z3860,(R Z7301 u85 85),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4326,Z7651,(R (R Z191 u76 76) u84 84)⟩,⟨Z1369,(R Z5046 u76 76),Z1369,Z1369⟩,⟨Z2256,(R Z5820 u106 106),Z2256,Z2256⟩,⟨(R u63 Z3235 63),(R Z6834 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4642 u124 124),Z7765,(R u15 Z518 15)⟩,⟨(R Z1526 u22 22),(R (R Z5215 u84 84) u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2533 113),Z6118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,Z7114,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4806 u72 72) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1827,(R Z5447 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2738 113),(R Z6450 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3707,(R Z7226 u82 82),Z3707,Z3707⟩⟩,⟨⟨(R Z1048 u22 22),(R Z4915 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5661 u124 124),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R Z3013 u124 124),(R Z6703 u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z3884,(R Z7341 u118 118),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3982 u72 72) u84 84),(R Z7350 u94 94),(R u1 Z4 1)⟩,⟨(R u88 Z1161 88),(R (R Z4924 u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2084,Z5671,Z2084,Z2084⟩,⟨(R u63 Z3023 63),(R Z6731 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z218 u6 6),(R Z4362 u124 124),Z7663,(R Z218 u6 6)⟩,⟨Z1377,(R (R Z5056 u76 76) u124 124),Z1377,Z1377⟩,⟨(R Z2264 u48 48),Z5827,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u63 Z3242 63),Z6839,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4652 u106 106),Z7775,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5224 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z6146,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z7119 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),(R Z4815 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1832,Z5487,Z1832,Z1832⟩,⟨(R u38 Z2767 38),(R Z6487 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3716,(R Z7233 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4070 u76 76),Z7394,(R u65 Z30 65)⟩,⟨Z1268,(R Z4969 u76 76),Z1268,Z1268⟩,⟨Z2141,Z5716,Z2141,Z2141⟩,⟨Z3094,(R (R Z6753 u82 82) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z341 79),Z4448,(R Z7689 u94 94),(R u79 Z341 79)⟩,⟨Z1401,Z5109,Z1401,Z1401⟩,⟨(R Z2344 u111 111),Z5854,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3269 63),Z6870,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4724 u124 124),Z7816,(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5248 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6198 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3521,(R Z7143 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z4844 u72 72),Z811,Z811⟩,⟨Z1864,Z5539,Z1864,Z1864⟩,⟨Z2859,Z6547,Z2859,Z2859⟩,⟨Z3765,(R Z7252 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R Z7585 u94 94),(R u65 Z70 65)⟩,⟨Z1297,(R Z5002 u76 76),Z1297,Z1297⟩,⟨Z2157,Z5744,Z2157,Z2157⟩,⟨(R u127 Z3165 127),Z6774,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4502,(R Z7722 u94 94),(R u65 Z441 65)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5146 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2384,Z5943,Z2384,Z2384⟩,⟨Z3328,(R Z7045 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z671,(R (R Z4748 u72 72) u76 76),(R Z7851 u118 118),Z671⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5274 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2652,(R Z6250 u94 94),Z2652,Z2652⟩,⟨Z3604,Z7167,Z3604,Z3604⟩⟩,⟨⟨Z940,(R Z4867 u72 72),Z940,Z940⟩,⟨(R Z1922 u102 102),Z5576,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6595 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3828,(R (R Z7285 u82 82) u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z146,(R Z4210 u84 84),(R Z7638 u94 94),Z146⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5033 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2237 u111 111),Z5776,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3203,Z6819,Z3203,Z3203⟩⟩,⟨⟨Z485,(R Z4562 u106 106),Z7747,Z485⟩,⟨Z1504,(R (R Z5176 u106 106) u124 124),Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z6011,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3432,(R Z7096 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4772 u72 72) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1815,(R (R Z5301 u84 84) u124 124),Z1815,Z1815⟩,⟨(R Z2694 u124 124),(R Z6326 u85 85),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3644,(R (R Z7186 u82 82) u118 118),Z3644,Z3644⟩⟩,⟨⟨Z984,(R (R Z4896 u72 72) u124 124),Z984,Z984⟩,⟨Z2022,(R Z5630 u124 124),Z2022,Z2022⟩,⟨Z2978,Z6671,Z2978,Z2978⟩,⟨Z3868,Z7322,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u72 72),Z7356,(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4929 u76 76) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2108,(R Z5692 u106 106),Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z6737 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4398,Z7674,(R u65 Z233 65)⟩,⟨Z1388,(R Z5063 u84 84),Z1388,Z1388⟩,⟨Z2316,Z5836,Z2316,Z2316⟩,⟨(R u127 Z3249 127),Z6844,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z569,(R Z4664 u106 106),(R Z7796 u118 118),Z569⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5232 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),Z6155,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,(R Z7124 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z754 79),(R Z4820 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1836 40),Z5496,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2815 63),(R Z6503 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3725,(R Z7237 u82 82),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z35,(R Z4078 u76 76),(R Z7422 u85 85),Z35⟩,⟨Z1285,(R (R Z4977 u76 76) u124 124),Z1285,Z1285⟩,⟨Z2145,Z5729,Z2145,Z2145⟩,⟨Z3124,(R Z6758 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z349 u72 72),(R Z4464 u124 124),(R Z7694 u94 94),(R Z349 u72 72)⟩,⟨Z1405,Z5114,Z1405,Z1405⟩,⟨(R u38 Z2353 38),Z5861,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6876 u118 118),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4733 u72 72) u76 76),Z7837,(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6211 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,Z7149,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4851 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1869 u104 104),Z5548,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u40 Z2873 40),Z6555,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3774,(R Z7256 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,Z7596,(R u1 Z104 1)⟩,⟨Z1301,(R Z5007 u76 76),Z1301,Z1301⟩,⟨Z2189,(R Z5761 u106 106),Z2189,Z2189⟩,⟨Z3184,Z6778,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z450 65),Z4512,(R (R Z7728 u94 94) u118 118),(R u65 Z450 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5152,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3366,(R Z7050 u82 82),Z3366,Z3366⟩⟩,⟨⟨(R Z693 u6 6),(R Z4753 u72 72),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1788,(R Z5286 u84 84),Z1788,Z1788⟩,⟨Z2664,Z6270,Z2664,Z2664⟩,⟨Z3616,Z7171,Z3616,Z3616⟩⟩,⟨⟨Z961,(R Z4880 u72 72),Z961,Z961⟩,⟨(R u38 Z1929 38),(R Z5586 u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2947 113),Z6615,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3843,(R Z7289 u82 82),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z160,(R Z4243 u84 84),(R Z7642 u94 94),Z160⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5037 u76 76) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2242,(R Z5781 u124 124),Z2242,Z2242⟩,⟨(R Z3226 u94 94),Z6825,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4586,(R Z7757 u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨Z1512,(R Z5181 u124 124),Z1512,Z1512⟩,⟨(R u113 Z2526 113),Z6019,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3439,Z7106,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1820,(R Z5306 u84 84),Z1820,Z1820⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6346 u85 85),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3651,(R (R Z7196 u82 82) u85 85),Z3651,Z3651⟩⟩,⟨⟨(R Z991 u24 24),(R (R Z4903 u72 72) u124 124),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5650 u124 124),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2988,Z6687,Z2988,Z2988⟩,⟨Z3876,Z7331,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4022 u72 72) u106 106),Z7361,(R u65 Z22 65)⟩,⟨Z1248,(R (R Z4934 u76 76) u84 84),Z1248,Z1248⟩,⟨(R Z2130 u106 106),Z5706,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z6743,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R Z4414 u124 124),Z7679,(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1393,(R Z5068 u84 84),Z1393,Z1393⟩,⟨Z2321,(R (R Z5841 u106 106) u124 124),Z2321,Z2321⟩,⟨(R u127 Z3254 127),Z6851,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z586,Z4676,(R Z7806 u118 118),Z586⟩,⟨(R Z1628 u24 24),(R Z5237 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),Z6165,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,Z7129,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),(R Z4825 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1847,Z5509,Z1847,Z1847⟩,⟨(R u127 Z2840 127),(R Z6522 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3732,(R (R Z7243 u82 82) u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4100 u76 76),(R Z7450 u85 85),(R u1 Z43 1)⟩,⟨Z1289,(R Z4983 u76 76),Z1289,Z1289⟩,⟨Z2149,(R Z5733 u106 106),Z2149,Z2149⟩,⟨(R u63 Z3140 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4474,(R Z7706 u94 94),(R u1 Z411 1)⟩,⟨Z1409,Z5132,Z1409,Z1409⟩,⟨(R u38 Z2357 38),(R Z5872 u124 124),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3317,(R Z6881 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4738 u72 72) u76 76),Z7841,(R u79 Z647 79)⟩,⟨Z1712,(R Z5262 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R Z6222 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3561,Z7159,Z3561,Z3561⟩⟩,⟨⟨(R Z886 u22 22),(R Z4856 u72 72),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u38 Z1881 38),(R Z5564 u124 124),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6563 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3799,(R (R Z7270 u82 82) u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4168,Z7626,(R u65 Z118 65)⟩,⟨Z1305,(R (R Z5014 u76 76) u106 106),Z1305,Z1305⟩,⟨Z2215,(R Z5766 u124 124),Z2215,Z2215⟩,⟨Z3195,(R Z6790 u85 85),Z3195,Z3195⟩⟩,⟨⟨Z472,(R Z4525 u106 106),(R (R Z7732 u94 94) u118 118),Z472⟩,⟨Z1471,(R Z5165 u106 106),Z1471,Z1471⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z5990,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3395,Z7062,Z3395,Z3395⟩⟩,⟨⟨(R Z697 u6 6),(R Z4758 u72 72),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1798,(R Z5291 u84 84),Z1798,Z1798⟩,⟨Z2668,Z6283,Z2668,Z2668⟩,⟨Z3620,(R Z7176 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4884 u72 72) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5601 u106 106),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u113 Z2956 113),(R Z6623 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3854,(R Z7294 u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4316,Z7648,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1356,(R Z5042 u76 76),Z1356,Z1356⟩,⟨Z2250,(R Z5788 u124 124),Z2250,Z2250⟩,⟨(R u63 Z3232 63),(R Z6829 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4630,(R Z7761 u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1521 u22 22),(R Z5190 u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2530 113),(R Z6102 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,Z7110,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4783 u72 72) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1824 40),Z5419,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2712 49),(R Z6442 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3703,(R Z7217 u82 82),Z3703,Z3703⟩⟩,⟨⟨(R Z1044 u22 22),(R Z4911 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5656 u106 106),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2998,Z6698,Z2998,Z2998⟩,⟨Z3881,Z7338,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4044 u72 72) u124 124),Z7387,(R u65 Z26 65)⟩,⟨Z1262,(R Z4963 u76 76),Z1262,Z1262⟩,⟨Z2135,Z5711,Z2135,Z2135⟩,⟨Z3087,(R Z6748 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),Z4426,Z7684,(R u15 Z309 15)⟩,⟨Z1397,Z5089,Z1397,Z1397⟩,⟨Z2330,(R Z5846 u106 106),Z2330,Z2330⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6860,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z590,Z4698,Z7811,Z590⟩,⟨(R u88 Z1649 88),(R Z5244 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2551 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3510,Z7134,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4836 u72 72) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1854,(R Z5525 u106 106),Z1854,Z1854⟩,⟨(R u127 Z2849 127),Z6534,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3739,(R (R Z7247 u82 82) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4120 u76 76),(R Z7567 u94 94),(R u65 Z63 65)⟩,⟨Z1293,(R Z4991 u76 76),Z1293,Z1293⟩,⟨Z2153,Z5738,Z2153,Z2153⟩,⟨(R u127 Z3154 127),Z6767,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4490,(R Z7711 u94 94),(R u1 Z426 1)⟩,⟨Z1413,Z5140,Z1413,Z1413⟩,⟨Z2367,Z5903,Z2367,Z2367⟩,⟨Z3322,(R Z7040 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4743 u72 72) u76 76),(R Z7846 u118 118),(R u79 Z658 79)⟩,⟨Z1736,(R Z5267 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2635 113),(R Z6231 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,Z7163,Z3579,Z3579⟩⟩,⟨⟨Z917,(R (R Z4861 u72 72) u106 106),Z917,Z917⟩,⟨Z1917,(R Z5571 u106 106),Z1917,Z1917⟩,⟨(R u49 Z2920 49),Z6583,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3813,(R Z7280 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4188,(R Z7633 u94 94),(R u65 Z129 65)⟩,⟨Z1317,(R (R Z5019 u76 76) u124 124),Z1317,Z1317⟩,⟨Z2223,(R Z5771 u106 106),Z2223,Z2223⟩,⟨Z3199,Z6815,Z3199,Z3199⟩⟩,⟨⟨Z480,Z4534,Z7740,Z480⟩,⟨(R Z1496 u94 94),Z5171,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z5998,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3413,(R Z7066 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4766 u72 72) u124 124),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1809,(R (R (R Z5296 u84 84) u106 106) u124 124),Z1809,Z1809⟩,⟨Z2672,(R Z6310 u85 85),Z2672,Z2672⟩,⟨Z3637,(R Z7182 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z974,(R Z4889 u72 72),Z974,Z974⟩,⟨(R u40 Z1978 40),(R Z5610 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2966,Z6663,Z2966,Z2966⟩,⟨Z3861,(R Z7303 u85 85),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4342 u106 106),Z7655,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1370,(R Z5048 u76 76),Z1370,Z1370⟩,⟨Z2257,(R (R Z5821 u106 106) u124 124),Z2257,Z2257⟩,⟨(R u63 Z3237 63),(R Z6835 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4644 u124 124),(R Z7766 u118 118),(R u15 Z519 15)⟩,⟨Z1553,(R Z5219 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z7115,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R Z4807 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1828,(R Z5457 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2743 113),Z6454,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3708,(R (R Z7227 u82 82) u94 94),Z3708,Z3708⟩⟩,⟨⟨Z1129,(R Z4918 u76 76),Z1129,Z1129⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5662,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6706,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨Z3885,Z7342,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3990 u72 72),(R (R Z7351 u94 94) u118 118),(R u1 Z5 1)⟩,⟨(R u88 Z1162 88),(R (R Z4925 u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2104,Z5686,Z2104,Z2104⟩,⟨(R u63 Z3024 63),Z6732,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4366,Z7664,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1381,(R Z5059 u84 84),Z1381,Z1381⟩,⟨(R u112 Z2273 112),(R Z5830 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3244 63),Z6840,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4654 u106 106),(R Z7785 u118 118),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5225 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z6147,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z7120 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),(R Z4816 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1833,(R Z5488 u106 106),Z1833,Z1833⟩,⟨(R Z2775 u22 22),Z6490,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3718,(R Z7234 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4072 u76 76),(R Z7395 u118 118),(R u65 Z31 65)⟩,⟨Z1274,(R (R Z4972 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2142,(R Z5725 u106 106),Z2142,Z2142⟩,⟨Z3095,(R Z6754 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z343 79),Z4450,(R Z7691 u94 94),(R u79 Z343 79)⟩,⟨Z1402,Z5110,Z1402,Z1402⟩,⟨(R Z2345 u111 111),(R Z5855 u124 124),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3271 63),(R Z6872 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4726,(R Z7817 u118 118),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5251 u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R Z6202 u82 82),Z2594,Z2594⟩,⟨Z3522,Z7144,Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4847 u72 72) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1865 u104 104),(R Z5540 u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2860,Z6550,Z2860,Z2860⟩,⟨Z3767,(R Z7253 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z88,Z4138,(R Z7587 u94 94),Z88⟩,⟨Z1298,(R Z5004 u76 76),Z1298,Z1298⟩,⟨Z2158,(R Z5750 u124 124),Z2158,Z2158⟩,⟨(R u127 Z3166 127),Z6775,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4504,(R Z7724 u94 94),(R u65 Z446 65)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5149,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u112 Z2390 112),(R Z5947 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3352,(R Z7047 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z677,(R (R (R Z4749 u72 72) u76 76) u124 124),(R Z7852 u118 118),Z677⟩,⟨Z1765,(R (R Z5275 u84 84) u124 124),Z1765,Z1765⟩,⟨Z2654,Z6254,Z2654,Z2654⟩,⟨Z3613,(R Z7168 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z941,(R (R Z4876 u72 72) u106 106),Z941,Z941⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5578,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2940 113),Z6599,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,(R Z7286 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z152,(R Z4234 u84 84),(R Z7639 u94 94),Z152⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5034 u76 76) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2238 u111 111),(R Z5777 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3209,Z6821,Z3209,Z3209⟩⟩,⟨⟨Z491,(R Z4564 u106 106),Z7754,Z491⟩,⟨Z1506,(R Z5177 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z6014,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,Z7097,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4773 u72 72) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R Z5302 u84 84),Z1817,Z1817⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6334 u85 85),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3645,(R Z7187 u82 82),Z3645,Z3645⟩⟩,⟨⟨Z985,(R Z4897 u72 72),Z985,Z985⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5635 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2981,Z6675,Z2981,Z2981⟩,⟨Z3873,Z7324,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4006 u72 72),Z7357,(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2109,Z5693,Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z6738,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4400,(R Z7676 u118 118),(R u65 Z238 65)⟩,⟨Z1389,(R Z5065 u84 84),Z1389,Z1389⟩,⟨Z2317,(R Z5837 u124 124),Z2317,Z2317⟩,⟨(R u127 Z3250 127),Z6845,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R (R Z4668 u106 106) u124 124),Z7803,Z579⟩,⟨Z1606,(R (R Z5233 u84 84) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2544 49),Z6159,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7125 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4821 u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u40 Z1837 40),Z5498,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2826 63),(R Z6511 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3726,(R (R Z7238 u82 82) u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4080 u76 76),(R Z7429 u85 85),(R u1 Z37 1)⟩,⟨Z1286,(R Z4978 u76 76),Z1286,Z1286⟩,⟨Z2146,(R Z5730 u124 124),Z2146,Z2146⟩,⟨(R u63 Z3126 63),(R Z6759 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4466,(R (R Z7695 u94 94) u118 118),(R (R Z374 u6 6) u24 24)⟩,⟨Z1406,Z5121,Z1406,Z1406⟩,⟨Z2354,(R Z5862 u124 124),Z2354,Z2354⟩,⟨(R u127 Z3294 127),Z6877,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z643,(R (R (R Z4734 u72 72) u76 76) u84 84),(R Z7838 u118 118),Z643⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5258 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6215 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3557,(R Z7150 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4852 u72 72) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1870 u104 104),(R Z5549 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2881 u24 24),Z6558,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3793,(R (R Z7263 u82 82) u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4160,Z7604,(R u65 Z115 65)⟩,⟨Z1302,(R Z5009 u76 76),Z1302,Z1302⟩,⟨Z2191,Z5762,Z2191,Z2191⟩,⟨Z3186,(R (R Z6782 u85 85) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z452 65),Z4514,(R Z7729 u94 94),(R u65 Z452 65)⟩,⟨Z1447,Z5154,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5966,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R (R Z7051 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z694,(R Z4754 u72 72),Z694,Z694⟩,⟨Z1789,(R Z5287 u84 84),Z1789,Z1789⟩,⟨Z2665,Z6274,Z2665,Z2665⟩,⟨Z3617,(R Z7172 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4881 u72 72) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1930 38),Z5587,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),Z6618,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3847,(R (R Z7290 u82 82) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4246 u84 84) u124 124),Z7644,Z161⟩,⟨Z1341,(R (R Z5039 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2244,Z5782,Z2244,Z2244⟩,⟨(R (R Z3227 u94 94) u118 118),Z6826,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4588,Z7758,(R (R Z508 u76 76) u106 106)⟩,⟨Z1513,Z5182,Z1513,Z1513⟩,⟨(R u113 Z2527 113),(R Z6022 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3446,(R Z7107 u94 94),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4779 u72 72) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R (R Z5310 u84 84) u124 124),Z1821,Z1821⟩,⟨Z2700,Z6402,Z2700,Z2700⟩,⟨Z3691,(R (R Z7199 u82 82) u85 85),Z3691,Z3691⟩⟩,⟨⟨(R Z992 u24 24),(R (R Z4904 u76 76) u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2029 u111 111),Z5651,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2989,Z6691,Z2989,Z2989⟩,⟨Z3878,(R Z7332 u94 94),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4024 u72 72) u106 106),Z7371,(R u65 Z23 65)⟩,⟨Z1256,(R (R (R Z4935 u76 76) u84 84) u124 124),Z1256,Z1256⟩,⟨(R Z2131 u106 106),(R Z5707 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3068 u124 124),Z6745,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z300,(R Z4416 u124 124),(R Z7680 u118 118),Z300⟩,⟨Z1394,(R Z5070 u84 84),Z1394,Z1394⟩,⟨Z2326,(R Z5842 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3256 127),Z6853,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z587,Z4684,Z7807,Z587⟩,⟨Z1629,(R (R Z5240 u84 84) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2548 49),Z6166,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,Z7131,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z761 15),(R Z4827 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1848,Z5510,Z1848,Z1848⟩,⟨(R u127 Z2841 127),(R Z6523 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3733,(R (R Z7244 u82 82) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4110 u76 76),(R Z7462 u85 85),(R u1 Z44 1)⟩,⟨Z1290,(R Z4986 u76 76),Z1290,Z1290⟩,⟨Z2150,(R Z5735 u106 106),Z2150,Z2150⟩,⟨(R u127 Z3151 127),(R Z6763 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4482,(R Z7708 u94 94),(R u1 Z414 1)⟩,⟨Z1410,Z5135,Z1410,Z1410⟩,⟨Z2358,Z5875,Z2358,Z2358⟩,⟨Z3318,Z6882,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4739 u72 72) u76 76),(R Z7842 u118 118),(R u79 Z648 79)⟩,⟨(R u38 Z1723 38),(R Z5263 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2632 113),(R Z6223 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,Z7160,Z3572,Z3572⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4857 u72 72) u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1911,(R Z5566 u106 106),Z1911,Z1911⟩,⟨Z2912,Z6566,Z2912,Z2912⟩,⟨Z3800,(R Z7271 u82 82),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4170,Z7629,(R u65 Z126 65)⟩,⟨Z1306,(R Z5015 u76 76),Z1306,Z1306⟩,⟨Z2217,Z5767,Z2217,Z2217⟩,⟨Z3196,(R Z6807 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z474,(R Z4526 u106 106),Z7736,Z474⟩,⟨Z1492,Z5166,Z1492,Z1492⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z5991,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3397,Z7063,Z3397,Z3397⟩⟩,⟨⟨(R u70 Z702 70),(R Z4760 u72 72),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1799,(R (R Z5292 u84 84) u106 106),Z1799,Z1799⟩,⟨Z2669,(R Z6286 u118 118),Z2669,Z2669⟩,⟨Z3632,(R (R Z7177 u82 82) u94 94),Z3632,Z3632⟩⟩,⟨⟨Z969,(R (R Z4886 u72 72) u106 106),Z969,Z969⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5603,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u113 Z2958 113),Z6627,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3858,(R Z7297 u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4318,Z7649,(R (R Z189 u72 72) u76 76)⟩,⟨Z1364,(R Z5044 u76 76),Z1364,Z1364⟩,⟨Z2251,(R Z5817 u106 106),Z2251,Z2251⟩,⟨(R u63 Z3233 63),(R Z6831 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,Z4638,Z7762,Z512⟩,⟨(R Z1522 u22 22),Z5191,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2531 113),Z6106,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,Z7112,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z737 15),(R Z4803 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1825 40),Z5440,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2713 49),(R Z6443 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3704,(R Z7224 u82 82),Z3704,Z3704⟩⟩,⟨⟨(R Z1045 u22 22),(R Z4913 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 Z2040 40),Z5657,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3009,Z6699,Z3009,Z3009⟩,⟨Z3882,Z7339,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4046 u72 72),Z7389,(R u65 Z27 65)⟩,⟨Z1264,(R Z4965 u76 76),Z1264,Z1264⟩,⟨Z2138,Z5712,Z2138,Z2138⟩,⟨Z3091,(R (R Z6749 u82 82) u85 85),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z314 15),Z4428,(R Z7685 u118 118),(R u15 Z314 15)⟩,⟨Z1398,Z5099,Z1398,Z1398⟩,⟨Z2338,(R (R Z5850 u106 106) u124 124),Z2338,Z2338⟩,⟨(R u63 Z3265 63),(R Z6861 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z591,Z4700,Z7812,Z591⟩,⟨(R u88 Z1650 88),(R (R Z5245 u84 84) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2569 113),(R Z6186 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3512,(R Z7135 u118 118),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z787 79),(R Z4837 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1858,Z5532,Z1858,Z1858⟩,⟨(R u127 Z2850 127),Z6535,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3741,(R Z7248 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4122 u84 84),Z7573,(R u65 Z65 65)⟩,⟨Z1294,(R (R Z4995 u76 76) u106 106),Z1294,Z1294⟩,⟨Z2154,Z5740,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R Z6768 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4492,(R Z7718 u94 94),(R u65 Z434 65)⟩,⟨Z1414,(R Z5141 u106 106),Z1414,Z1414⟩,⟨(R u38 Z2368 38),(R Z5911 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3324,(R Z7041 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4744 u72 72) u76 76) u106 106),Z7847,(R u79 Z659 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5269 u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),(R Z6234 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,Z7164,Z3589,Z3589⟩⟩,⟨⟨Z922,(R Z4863 u72 72),Z922,Z922⟩,⟨(R Z1918 u102 102),Z5572,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),Z6590,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3814,(R (R Z7281 u82 82) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4194 u84 84),(R Z7634 u94 94),(R u65 Z130 65)⟩,⟨Z1318,(R (R Z5029 u76 76) u106 106),Z1318,Z1318⟩,⟨Z2224,(R (R Z5772 u106 106) u124 124),Z2224,Z2224⟩,⟨Z3200,(R Z6816 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z482,Z4544,Z7742,Z482⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5172 u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2509 49),Z5999,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,Z7067,Z3417,Z3417⟩⟩,⟨⟨Z710,(R Z4767 u72 72),Z710,Z710⟩,⟨Z1812,(R (R Z5297 u84 84) u106 106),Z1812,Z1812⟩,⟨Z2673,(R Z6311 u85 85),Z2673,Z2673⟩,⟨Z3639,(R Z7183 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z978,(R (R Z4892 u72 72) u124 124),Z978,Z978⟩,⟨Z2015,Z5612,Z2015,Z2015⟩,⟨Z2968,(R Z6666 u118 118),Z2968,Z2968⟩,⟨Z3863,(R Z7304 u85 85),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4344 u106 106),(R Z7658 u118 118),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1371,(R (R Z5049 u76 76) u124 124),Z1371,Z1371⟩,⟨Z2258,(R Z5822 u106 106),Z2258,Z2258⟩,⟨(R u63 Z3238 63),(R Z6836 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4646,Z7767,(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5220 u84 84) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R Z7116 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z743 79),(R Z4810 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1829 40),(R Z5466 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6455,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3710,(R Z7228 u82 82),Z3710,Z3710⟩⟩,⟨⟨Z1141,(R (R Z4919 u76 76) u124 124),Z1141,Z1141⟩,⟨(R u40 Z2049 40),(R Z5665 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z3015 u106 106) u124 124),Z6707,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z3886,(R Z7343 u94 94),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3994 u72 72),(R Z7352 u94 94),(R u1 Z6 1)⟩,⟨(R Z1181 u85 85),(R (R Z4926 u76 76) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2105,(R Z5690 u106 106),Z2105,Z2105⟩,⟨(R u63 Z3025 63),Z6735,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4368,(R Z7665 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1382,(R Z5061 u84 84),Z1382,Z1382⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5831,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3247 63),Z6842,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4656 u106 106),Z7788,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5228 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6151,Z2541,Z2541⟩,⟨Z3488,(R Z7122 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z749 79),(R Z4818 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1834,(R Z5491 u106 106),Z1834,Z1834⟩,⟨Z2806,(R Z6494 u94 94),Z2806,Z2806⟩,⟨Z3719,(R Z7235 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4074 u76 76),Z7396,(R u65 Z32 65)⟩,⟨Z1282,(R Z4973 u76 76),Z1282,Z1282⟩,⟨Z2143,Z5726,Z2143,Z2143⟩,⟨Z3096,(R Z6755 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z344 79),Z4452,(R Z7692 u94 94),(R u79 Z344 79)⟩,⟨Z1403,Z5112,Z1403,Z1403⟩,⟨(R Z2347 u111 111),Z5856,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3273 63),Z6873,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4728,(R Z7835 u118 118),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6203 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,Z7146,Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1866 u104 104),(R Z5544 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2870,Z6551,Z2870,Z2870⟩,⟨Z3771,(R Z7254 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,Z7592,(R u1 Z91 1)⟩,⟨Z1299,(R (R Z5005 u76 76) u106 106),Z1299,Z1299⟩,⟨Z2159,Z5751,Z2159,Z2159⟩,⟨Z3175,Z6776,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),(R Z4506 u124 124),(R Z7726 u94 94),(R u65 Z447 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5150 u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5958,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3357,(R Z7048 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z683,(R (R Z4750 u72 72) u76 76),Z683,Z683⟩,⟨Z1786,(R Z5276 u84 84),Z1786,Z1786⟩,⟨Z2656,Z6255,Z2656,Z2656⟩,⟨Z3614,Z7169,Z3614,Z3614⟩⟩,⟨⟨Z943,(R Z4877 u72 72),Z943,Z943⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5584 u124 124),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u113 Z2943 113),Z6607,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3832,(R Z7287 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z158,(R Z4241 u84 84),(R Z7640 u94 94),Z158⟩,⟨(R Z1338 u82 82),(R Z5035 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2240 u111 111),Z5778,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3215,Z6823,Z3215,Z3215⟩⟩,⟨⟨Z502,Z4570,Z7755,Z502⟩,⟨Z1507,Z5178,Z1507,Z1507⟩,⟨(R u49 Z2524 49),Z6015,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7104,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4774 u72 72) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,(R Z5304 u84 84),Z1818,Z1818⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6338 u85 85),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3647,(R (R Z7190 u82 82) u85 85),Z3647,Z3647⟩⟩,⟨⟨Z986,(R (R Z4901 u72 72) u124 124),Z986,Z986⟩,⟨(R (R Z2025 u104 104) u111 111),Z5638,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2984,Z6679,Z2984,Z2984⟩,⟨Z3874,Z7328,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4008 u72 72),Z7359,(R u65 Z20 65)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R Z4931 u76 76) u84 84),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2121,(R Z5700 u124 124),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6740,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z4404,Z7677,(R u86 (R u70 Z281 70) 86)⟩,⟨Z1390,(R (R Z5066 u84 84) u106 106),Z1390,Z1390⟩,⟨Z2318,(R Z5838 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R Z6846 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z580,(R Z4672 u106 106),Z7804,Z580⟩,⟨Z1619,(R Z5234 u84 84),Z1619,Z1619⟩,⟨(R u49 Z2545 49),(R Z6162 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R (R Z7126 u94 94) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z758,(R Z4823 u72 72),Z758,Z758⟩,⟨Z1838,(R Z5506 u124 124),Z1838,Z1838⟩,⟨(R u127 Z2834 127),(R Z6515 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3729,(R (R Z7240 u82 82) u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4096 u76 76) u106 106),(R Z7445 u85 85),(R u1 Z38 1)⟩,⟨Z1287,(R Z4980 u76 76),Z1287,Z1287⟩,⟨Z2147,Z5731,Z2147,Z2147⟩,⟨(R u63 Z3127 63),(R Z6760 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,Z4468,(R Z7696 u94 94),Z406⟩,⟨Z1407,Z5128,Z1407,Z1407⟩,⟨Z2355,(R Z5866 u124 124),Z2355,Z2355⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6878,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4736 u72 72) u76 76),Z7839,(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6218 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3559,Z7151,Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4853 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R Z5559 u106 106),Z1871,Z1871⟩,⟨(R u88 Z2892 88),Z6559,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3794,(R Z7268 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4162 u106 106),Z7611,(R u65 Z116 65)⟩,⟨Z1303,(R (R Z5010 u76 76) u124 124),Z1303,Z1303⟩,⟨Z2212,Z5763,Z2212,Z2212⟩,⟨Z3192,(R Z6783 u85 85),Z3192,Z3192⟩⟩,⟨⟨Z459,Z4522,(R (R Z7730 u94 94) u118 118),Z459⟩,⟨Z1452,(R Z5155 u124 124),Z1452,Z1452⟩,⟨(R u112 Z2492 112),(R Z5970 u85 85),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3393,(R Z7052 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R Z695 u6 6),(R Z4756 u72 72),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1796,(R Z5289 u84 84),Z1796,Z1796⟩,⟨Z2666,Z6278,Z2666,Z2666⟩,⟨Z3618,(R (R Z7173 u82 82) u85 85),Z3618,Z3618⟩⟩,⟨⟨(R Z965 u84 84),(R Z4882 u72 72),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1932 38),(R Z5591 u106 106),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2953 113),Z6619,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3848,(R Z7291 u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z164,(R Z4250 u84 84),Z7646,Z164⟩,⟨Z1343,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1343,Z1343⟩,⟨Z2245,(R Z5786 u124 124),Z2245,Z2245⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6827 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4624 u106 106),Z7759,(R (R Z509 u76 76) u106 106)⟩,⟨Z1516,Z5184,Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R Z6023 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,Z7108,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4781 u72 72) u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1822,(R Z5311 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3697,(R Z7215 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R Z995 u24 24),(R Z4909 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5653,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨Z2990,(R Z6694 u118 118),Z2990,Z2990⟩,⟨Z3879,Z7333,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4038 u72 72),(R Z7375 u118 118),(R u65 Z24 65)⟩,⟨Z1259,(R (R Z4936 u76 76) u84 84),Z1259,Z1259⟩,⟨(R Z2133 u106 106),Z5709,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3085,(R Z6746 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z305 15),Z4422,Z7681,(R u15 Z305 15)⟩,⟨Z1395,(R (R Z5071 u84 84) u124 124),Z1395,Z1395⟩,⟨Z2327,(R Z5844 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3257 127),Z6858,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z588,(R Z4688 u124 124),Z7808,Z588⟩,⟨(R Z1630 u24 24),(R Z5241 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z6167,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7132,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z763 15),(R Z4828 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1852,(R Z5519 u124 124),Z1852,Z1852⟩,⟨(R u127 Z2846 127),(R (R Z6526 u94 94) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,(R (R Z7245 u82 82) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4114 u76 76) u124 124),(R (R Z7477 u85 85) u118 118),(R u1 Z45 1)⟩,⟨Z1291,(R (R Z4989 u76 76) u124 124),Z1291,Z1291⟩,⟨Z2151,(R (R Z5736 u106 106) u124 124),Z2151,Z2151⟩,⟨(R u127 Z3152 127),(R Z6764 u85 85),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4484,(R Z7709 u94 94),(R u1 Z415 1)⟩,⟨Z1411,(R Z5136 u124 124),Z1411,Z1411⟩,⟨(R u38 Z2365 38),Z5883,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3320,(R Z6883 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4740 u72 72) u76 76),(R Z7844 u118 118),(R u79 Z656 79)⟩,⟨(R u38 Z1729 38),(R Z5265 u84 84),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2633 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7161 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z888,(R Z4858 u72 72),Z888,Z888⟩,⟨Z1912,(R Z5567 u106 106),Z1912,Z1912⟩,⟨(R u49 Z2914 49),Z6567,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3810,(R Z7278 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4180,Z7631,(R u65 Z127 65)⟩,⟨Z1307,(R Z5016 u76 76),Z1307,Z1307⟩,⟨Z2218,(R Z5768 u106 106),Z2218,Z2218⟩,⟨Z3197,Z6808,Z3197,Z3197⟩⟩,⟨⟨Z475,Z4530,Z7738,Z475⟩,⟨(R (R Z1494 u85 85) u94 94),Z5167,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z5994,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3399,Z7064,Z3399,Z3399⟩⟩,⟨⟨Z704,(R (R Z4761 u72 72) u106 106),Z704,Z704⟩,⟨Z1800,(R (R Z5293 u84 84) u106 106),Z1800,Z1800⟩,⟨Z2670,(R Z6287 u118 118),Z2670,Z2670⟩,⟨Z3633,(R Z7178 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z972,(R (R (R Z4887 u72 72) u106 106) u124 124),Z972,Z972⟩,⟨(R u38 Z1941 38),(R Z5606 u124 124),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2961,Z6655,Z2961,Z2961⟩,⟨Z3859,(R Z7299 u85 85),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4322,(R Z7650 u118 118),(R (R Z190 u72 72) u84 84)⟩,⟨Z1366,(R (R Z5045 u76 76) u124 124),Z1366,Z1366⟩,⟨Z2252,(R Z5818 u106 106),Z2252,Z2252⟩,⟨(R u63 Z3234 63),(R Z6833 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4640,Z7763,(R u15 Z517 15)⟩,⟨(R Z1525 u22 22),(R Z5192 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2532 113),(R Z6110 u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z7113,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z739 15),(R Z4805 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1826,Z5442,Z1826,Z1826⟩,⟨(R u49 Z2719 49),Z6446,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,(R (R Z7225 u82 82) u118 118),Z3706,Z3706⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z4914 u76 76) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5660,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6702 u118 118),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3883,Z7340,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4062 u76 76),Z7391,(R u65 Z28 65)⟩,⟨Z1265,(R Z4966 u76 76),Z1265,Z1265⟩,⟨Z2139,Z5714,Z2139,Z2139⟩,⟨Z3092,(R Z6751 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z320 15),Z4440,Z7686,(R u15 Z320 15)⟩,⟨Z1399,Z5105,Z1399,Z1399⟩,⟨(R Z2342 u111 111),(R Z5851 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3266 63),Z6862,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z4706,(R Z7813 u118 118),Z618⟩,⟨(R Z1655 u94 94),(R Z5246 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2570 113),(R Z6194 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3515,Z7136,Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4838 u72 72),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1859,Z5534,Z1859,Z1859⟩,⟨(R u127 Z2852 127),Z6539,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3756,(R Z7249 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4130,Z7575,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1295,(R (R Z5000 u76 76) u124 124),Z1295,Z1295⟩,⟨Z2155,(R Z5741 u124 124),Z2155,Z2155⟩,⟨(R u127 Z3163 127),Z6769,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4494,(R Z7720 u94 94),(R u65 Z437 65)⟩,⟨Z1421,Z5142,Z1421,Z1421⟩,⟨(R u112 Z2377 112),Z5915,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3325,(R (R Z7042 u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4745 u72 72) u76 76),(R Z7848 u118 118),(R u79 Z660 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5270 u84 84) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2645,Z6242,Z2645,Z2645⟩,⟨Z3601,(R Z7165 u118 118),Z3601,Z3601⟩⟩,⟨⟨Z934,(R Z4865 u72 72),Z934,Z934⟩,⟨(R Z1919 u102 102),Z5574,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2927 49),Z6591,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3823,(R Z7282 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z139,(R Z4200 u84 84),(R Z7635 u94 94),Z139⟩,⟨Z1324,(R Z5030 u76 76),Z1324,Z1324⟩,⟨Z2229,(R Z5773 u106 106),Z2229,Z2229⟩,⟨Z3201,Z6817,Z3201,Z3201⟩⟩,⟨⟨Z483,(R Z4548 u124 124),Z7743,Z483⟩,⟨Z1501,(R Z5173 u106 106),Z1501,Z1501⟩,⟨(R u49 Z2511 49),Z6006,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,(R (R Z7071 u85 85) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4769 u72 72) u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1813,(R Z5298 u84 84),Z1813,Z1813⟩,⟨Z2679,(R Z6318 u85 85),Z2679,Z2679⟩,⟨Z3641,(R Z7184 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z979,(R Z4893 u72 72),Z979,Z979⟩,⟨Z2016,Z5614,Z2016,Z2016⟩,⟨Z2971,(R Z6667 u118 118),Z2971,Z2971⟩,⟨Z3864,(R (R Z7305 u85 85) u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4350,Z7659,(R u1 Z211 1)⟩,⟨Z1375,(R (R Z5054 u76 76) u124 124),Z1375,Z1375⟩,⟨Z2262,Z5823,Z2262,Z2262⟩,⟨(R u63 Z3239 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4648,(R Z7768 u118 118),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5222 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6138,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,Z7117,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4811 u72 72) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1830 40),Z5470,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u38 Z2756 38),Z6482,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3713,(R Z7229 u82 82),Z3713,Z3713⟩⟩,⟨⟨Z1142,(R Z4920 u76 76),Z1142,Z1142⟩,⟨(R (R u40 Z2055 40) u48 48),Z5669,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6710 u118 118),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨(R (R Z3974 u72 72) u76 76),(R Z7345 u94 94),(R (R Z3974 u72 72) u76 76),(R (R Z3974 u72 72) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27984 ok27984)
